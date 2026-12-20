use super::*;
use naktam_core::term::Fields;
use naktam_syntax::File;

pub(super) struct Rows {
    pub operations: File,
    pub library: File,
    pub maps: File,
}

// Resolve the operations, predicates and policy together. Check the record
// definitions before installing the map interface that depends on them.
fn row_files() -> anyhow::Result<Rows> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut operations = naktam_syntax::parse(include_str!("rows.nk"))?;
    let mut library = naktam_syntax::parse(include_str!("schema.nk"))?;
    library
        .items
        .extend(naktam_syntax::parse(include_str!("row-policy.nk"))?.items);
    let mut maps = naktam_syntax::parse(include_str!("maps.nk"))?;
    let mut names = declarations(&operations, Some("#row"));
    names.extend(declarations(&library, Some("#row")));
    names.extend(declarations(&maps, Some("#map")));
    for name in ["HasField", "Missing", "extend"] {
        names.remove(name);
    }
    let mut resolver = Resolver::new(0, names, BTreeMap::new());
    for file in [&mut operations, &mut library, &mut maps] {
        resolver.items(file)?;
    }
    Ok(Rows {
        operations,
        library,
        maps,
    })
}
pub(super) static ROWS: LazyLock<Rows> = LazyLock::new(|| row_files().expect("record interfaces"));

impl Checker {
    pub(super) fn record_expr(
        &mut self,
        is_type: bool,
        fields: &naktam_core::Fields,
        expected: Option<&Term>,
    ) -> Result<Judgment> {
        let mut values = Fields::new();
        let mut types = Fields::new();
        let schema = match expected.map(Term::named) {
            Some(("Record", [s])) => Some(s),
            _ => None,
        };
        for (k, x) in fields {
            if is_type {
                let t = self.form(x)?;
                if self.large(&t) {
                    return Err(self.error(x, "record fields must have small types"));
                }
                types.insert(k.clone(), t);
            } else {
                let t = schema
                    .and_then(|r| self.infer_field(r, k))
                    .map(|(ty, _)| ty);
                let (v, t) = self.judge(x, t.as_ref())?;
                if self.large(&t) {
                    return Err(self.error(x, "record fields must have small types"));
                }
                types.insert(k.clone(), t);
                values.insert(k.clone(), v);
            }
        }
        let ty = call("Record", [Row(types)]);
        Ok(if is_type {
            (ty, c("Type"))
        } else {
            (Record(values), ty)
        })
    }
    // Projection uses the same observation as the checked predicates. A
    // neutral selection needs an equation from the cited local slot.
    pub(super) fn field_type(
        &self,
        row: &Term,
        k: &str,
        abstract_field: impl FnOnce(&Term) -> Option<Term>,
    ) -> Option<Term> {
        match self.nf(&call("#row.select", [row.clone(), Text(k.into())])) {
            Row(mut fs) => fs.remove(k),
            selection => abstract_field(&selection),
        }
    }
    pub(super) fn field_at(&self, slot: usize, selection: &Term, k: &str) -> Option<Term> {
        let b = self.locals.get(slot).filter(|b| b.evidence)?;
        let fact = self.nf(&b.ty);
        let ("=", [carrier, lhs, Row(fs)]) = fact.named() else {
            return None;
        };
        if carrier != &c("Schema") || fs.len() != 1 || !self.defeq(lhs, selection) {
            return None;
        }
        fs.get(k).cloned()
    }
    fn infer_field(&self, row: &Term, k: &str) -> Option<(Term, Option<usize>)> {
        let mut slot = None;
        let ty = self.field_type(row, k, |selection| {
            (0..self.locals.len()).find_map(|i| {
                let ty = self.field_at(i, selection, k)?;
                slot = Some(i);
                Some(ty)
            })
        })?;
        Some((ty, slot))
    }
    pub(super) fn project(&mut self, e: &Expr, r: &Expr, k: &str) -> Result<Judgment> {
        let (v, t) = self.judge(r, None)?;
        let ty = self.nf(&t);
        let mut guards = vec![];
        let field = match ty.named() {
            ("Drv", []) if k == "out" => return Ok((call("#nix.output", [v]), c("Text"))),
            ("Record", [s]) => {
                let (field, slot) = self
                    .infer_field(s, k)
                    .ok_or_else(|| self.error(e, format!("missing field `{k}` in {ty}")))?;
                if let Some(i) = slot {
                    let id = self.id();
                    self.certificates.insert(id, proof::Proof::Local(i));
                    guards.push(id);
                }
                field
            }
            ("KnownMap", _) => {
                return self.operation(e, "#map.get", [(Text(k.into()), c("Text")), (v, t)]);
            }
            _ => return Err(self.error(e, format!("cannot project `{k}` from {ty}"))),
        };
        Ok((Proj(Box::new(v), k.into()).guarded(guards), field))
    }
    pub(super) fn package_op(&mut self, e: &Expr, n: &str, args: &[&Expr]) -> Result<Judgment> {
        let err = |msg: &str| Diagnostic::new(e.span.clone(), msg);
        Ok(match (n, args) {
            ("insert", [key, x, r]) => {
                let key = self.check(key, &c("Text"))?;
                let (v, a) = self.judge(x, None)?;
                if self.large(&a) {
                    return Err(self.error(x, "record fields must have small types"));
                }
                let record = self.judge(r, None)?;
                if self.nf(&record.1).named().0 != "Record" {
                    return Err(err("insert expects a record"));
                }
                let patch = Record(Fields::from([("value".into(), v)]));
                let ty = call("Record", [Row(Fields::from([("value".into(), a)]))]);
                let (value, result) =
                    self.operation(e, "#row.insert", [(key, c("Text")), (patch, ty), record])?;
                (value, self.nf(&result))
            }
            ("merge" | "overlay" | "override", [x, y]) => {
                let (l, left_type) = self.judge(x, None)?;
                let lt = self.nf(&left_type);
                // An override is a partial record, but each supplied field has
                // a known type (including indices and empty list elements).
                if let ("override", ("Record", [Row(left)]), E::Record(false, fields)) =
                    (n, lt.named(), &y.kind)
                {
                    let mut subset = Fields::new();
                    for (key, _) in fields {
                        let ty = left.get(key).ok_or_else(|| {
                            self.error(
                                y,
                                format!("override must preserve field `{key}` and its type"),
                            )
                        })?;
                        subset.insert(key.clone(), ty.clone());
                    }
                    // The kernel needs the same expected types to replay lambdas.
                    let ty = call("Record", [Row(subset)]);
                    let r = self.check(y, &ty)?;
                    return self.operation(y, "#row.override", [(l, left_type), (r, ty)]);
                }
                let (r, right_type) = self.judge(y, None)?;
                let rt = self.nf(&right_type);
                let ("Record", [Row(right)]) = rt.named() else {
                    return Err(err("expected a concrete override record"));
                };
                let op = match (n, lt.named()) {
                    ("override", ("KnownMap", _)) => "#map.replace",
                    ("merge", ("Record", [Row(_)])) => "#row.merge",
                    ("overlay", ("Record", [Row(_)])) => "#row.overlay",
                    ("override", ("Record", [Row(_)])) => "#row.override",
                    _ => return Err(err("expected a concrete record or package collection")),
                };
                let (value, result) = self
                    .operation(y, op, [(l, left_type), (r, right_type)])
                    .map_err(|d| {
                        // Attribute a failed policy to a concrete field for diagnostics.
                        if let ("Record", [Row(left)]) = lt.named() {
                            for (k, v) in right {
                                if n == "merge" && left.contains_key(k) {
                                    return self.error(y, format!("duplicate field `{k}`"));
                                }
                                if n == "override" && !left.get(k).is_some_and(|a| self.defeq(a, v))
                                {
                                    return self.error(
                                        y,
                                        format!("override must preserve field `{k}` and its type"),
                                    );
                                }
                            }
                        }
                        d
                    })?;
                (value, self.nf(&result))
            }
            ("drv" | "package", [x]) => return self.derivation(x),
            _ => return Err(self.error(e, format!("invalid arguments to `{n}`"))),
        })
    }
}
