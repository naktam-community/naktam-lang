use super::*;
use naktam_core::term::Fields;
use naktam_syntax::File;

pub(super) struct Rows {
    pub operations: File,
    pub library: File,
    pub maps: File,
    pub reads: Program,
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
    let mut policy = naktam_syntax::parse(include_str!("map-policy.nk"))?;
    let mut reads = naktam_syntax::parse(include_str!("map-reads.nk"))?;
    let mut names = declarations(&operations, Some("#row"));
    names.extend(declarations(&library, Some("#row")));
    names.extend(declarations(&maps, Some("#map")));
    names.extend(declarations(&policy, Some("#map")));
    names.extend(declarations(&reads, Some("#map")));
    for name in ["HasField", "Missing", "extend"] {
        names.remove(name);
    }
    let mut resolver = Resolver::new(0, names, BTreeMap::new());
    for file in [
        &mut operations,
        &mut library,
        &mut maps,
        &mut policy,
        &mut reads,
    ] {
        resolver.items(file)?;
    }
    library.items.extend(policy.items);
    Ok(Rows {
        operations,
        library,
        maps,
        reads: naktam_elab::elaborate(&reads, vec![])?,
    })
}
pub(super) static ROWS: LazyLock<Rows> = LazyLock::new(|| row_files().expect("record interfaces"));

// Only a proposal: the checked policy requires equality to schemaKeys.
fn schedule(fields: &Fields) -> Judgment {
    (
        List(fields.keys().cloned().map(Text).collect()),
        call("List", [c("Text")]),
    )
}

impl Checker {
    pub(super) fn map_read(
        &mut self,
        e: &Expr,
        adapter: &str,
        map: Judgment,
        key: Term,
    ) -> Result<Judgment> {
        let (term, ty) = self.operation(e, adapter, [map, (key, c("Text"))])?;
        // Specialize the manifest binder, not the map or key. A normal
        // closure would evaluate that inferred index eagerly. Replay checks
        // the specialized body at its substituted type as an ordinary term.
        let (Lam(i, _, body), Pi(Mode::Implicit, j, _, _, result), App(_, args)) =
            (&self.defs[adapter], &self.globals[adapter].ty, term)
        else {
            return Err(self.error(e, "invalid map adapter"));
        };
        let mut args = args.into_iter();
        let keys = self.zonk(
            &args
                .next()
                .ok_or_else(|| self.error(e, "missing map index"))?,
        );
        let specialized = self
            .subst(body, *i, &keys)
            .annotated(self.subst(result, *j, &keys));
        Ok((args.fold(specialized, Term::app), ty))
    }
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
                values.insert(k.clone(), Self::callback(v, &t));
                types.insert(k.clone(), t);
            }
        }
        let ty = call("Record", [Row(types)]);
        Ok(if is_type {
            (ty, c("Type"))
        } else {
            (Record(values), ty)
        })
    }
    // Selecting a local equation only guides elaboration. Replay checks the
    // witness as an ordinary argument of narrow, never by looking up a slot.
    fn infer_field(&self, row: &Term, k: &str) -> Option<(Term, Option<Judgment>)> {
        if let Row(fs) = row {
            return Some((fs.get(k)?.clone(), None));
        }
        let selection = self.nf(&call(
            "#row.select",
            [row.clone(), Text(k.into()), Text(k.into())],
        ));
        if let Row(mut fs) = selection {
            return Some((fs.remove(k)?, None));
        }
        self.locals
            .iter()
            .filter(|b| b.role == Role::Hypothesis)
            .find_map(|b| {
                let fact = self.nf(&b.ty);
                let ("=", [carrier, lhs, Row(fs)]) = fact.named() else {
                    return None;
                };
                if carrier != &c("Schema") || fs.len() != 1 || !self.defeq(lhs, &selection) {
                    return None;
                }
                Some((fs.get(k)?.clone(), Some((b.value.clone(), b.ty.clone()))))
            })
    }
    pub(super) fn project(&mut self, e: &Expr, r: &Expr, k: &str) -> Result<Judgment> {
        let (mut v, mut t) = self.judge(r, None)?;
        // A family member is a small record. Infer the specialization from
        // the selected method; reuse a live type for unused parameters (e.g.
        // the result of bind when selecting pure). No runtime dispatch.
        if matches!(t, Pi(..)) && dictionary::key(&t).is_some() {
            let (params, result) = inductive::peel(t.clone());
            if let ("Record", [Row(fields)]) = self.nf(&result).named()
                && let Some(method) = fields.get(k)
                && let Some((_, first, _, _)) = params.iter().find(|(_, i, _, _)| method.free(*i))
            {
                let shared = self.implicit(&c("Type"));
                t = result;
                for (_, i, _, _) in &params {
                    let arg = if i == first || !method.free(*i) {
                        shared.clone()
                    } else {
                        self.implicit(&c("Type"))
                    };
                    t = self.subst(&t, *i, &arg);
                    v = v.app(arg);
                }
            }
        }
        let ty = self.nf(&t);
        match ty.named() {
            ("Drv", []) if k == "out" => Ok((
                call("#nix.render", [call("output", [v, Text("out".into())])]),
                c("Text"),
            )),
            ("Drv", []) => Err(self.error(
                e,
                format!(
                    "cannot project `{k}` from Drv; select a named output with `output d \"{k}\"`"
                ),
            )),
            ("Store", []) if k == "path" => Ok((call("#nix.render", [v]), c("Text"))),
            ("Record", [s]) => {
                let (field, witness) = self
                    .infer_field(s, k)
                    .ok_or_else(|| self.error(e, format!("missing field `{k}` in {ty}")))?;
                let record = if let Some(h) = witness {
                    self.operation(e, "#row.narrow", [(Text(k.into()), c("Text")), (v, t), h])?
                        .0
                } else if !matches!(s, Row(_)) {
                    let key = (Text(k.into()), c("Text"));
                    self.operation(e, "#row.copy", [key.clone(), key, (v, t)])?
                        .0
                } else {
                    v
                };
                Ok((Proj(Box::new(record), k.into()), field))
            }
            ("KnownMap", _) => self.map_read(e, "#map.get", (v, t), Text(k.into())),
            _ => Err(self.error(e, format!("cannot project `{k}` from {ty}"))),
        }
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
                    let keys = schedule(&subset);
                    let ty = call("Record", [Row(subset)]);
                    let r = self.check(y, &ty)?;
                    return self.operation(y, "#row.override", [(l, left_type), (r, ty), keys]);
                }
                let (r, right_type) = self.judge(y, None)?;
                let rt = self.nf(&right_type);
                let ("Record", [Row(right)]) = rt.named() else {
                    return Err(err("expected a concrete override record"));
                };
                let op = match (n, lt.named()) {
                    ("override", ("KnownMap", _)) => {
                        let (value, ty) =
                            self.operation(y, "#map.replace", [(l, left_type), (r, right_type)])?;
                        return Ok((value, self.nf(&ty)));
                    }
                    ("merge", ("Record", [Row(_)])) => "#row.merge",
                    ("overlay", ("Record", [Row(_)])) => "#row.overlay",
                    ("override", ("Record", [Row(_)])) => "#row.override",
                    _ => return Err(err("expected a concrete record or package collection")),
                };
                let (value, result) = self
                    .operation(y, op, [(l, left_type), (r, right_type), schedule(right)])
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
