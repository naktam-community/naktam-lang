use super::*;
use naktam_core::term::Fields;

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
    // A concrete prefix determines the field directly. Only an abstract tail
    // needs a HasField witness; replay supplies exactly the cited local slot.
    pub(super) fn field_type(
        &self,
        row: &Term,
        k: &str,
        abstract_field: impl FnOnce(&Term) -> Option<Term>,
    ) -> Option<Term> {
        let normalized = self.nf(row);
        let mut row = &normalized;
        while let ("extend", [Text(key), v, rest]) = row.named() {
            if key == k {
                return Some(v.clone());
            }
            row = rest;
        }
        if let Row(fs) = row {
            fs.get(k).cloned()
        } else {
            abstract_field(row)
        }
    }
    pub(super) fn field_at(&self, slot: usize, row: &Term, k: &str) -> Option<Term> {
        let b = self.locals.get(slot).filter(|b| b.evidence)?;
        match self.nf(&b.ty).named() {
            ("HasField", [s, Text(key), t]) if s == row && key == k => Some(t.clone()),
            _ => None,
        }
    }
    fn infer_field(&self, row: &Term, k: &str) -> Option<(Term, Option<usize>)> {
        let mut slot = None;
        let ty = self.field_type(row, k, |tail| {
            (0..self.locals.len()).find_map(|i| {
                let ty = self.field_at(i, tail, k)?;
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
            ("KnownMap", [item, keys]) => {
                guards.push(self.require(
                    &call("Member", [Text(k.into()), keys.clone()]),
                    false,
                    e,
                )?);
                item.clone()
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
                let (record, t) = self.judge(r, None)?;
                let t = self.nf(&t);
                let ("Record", [s]) = t.named() else {
                    return Err(err("insert expects a record"));
                };
                let id = self.require(&call("Missing", [s.clone(), key.clone()]), false, e)?;
                (
                    call(n, [key.clone(), v, record]).guarded(vec![id]),
                    call("Record", [self.nf(&call("extend", [key, a, s.clone()]))]),
                )
            }
            ("merge" | "overlay" | "override", [x, y]) => {
                let (l, lt) = self.judge(x, None)?;
                let lt = self.nf(&lt);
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
                    let r = self.check(y, &ty)?.annotated(ty);
                    return Ok((call(n, [l, r]), lt));
                }
                let (r, rt) = self.judge(y, None)?;
                let rt = self.nf(&rt);
                let ("Record", [Row(right)]) = rt.named() else {
                    return Err(err("expected a concrete override record"));
                };
                let mut guards = vec![];
                let result = match lt.named() {
                    ("KnownMap", [item, keys]) if n == "override" => {
                        for (k, v) in right {
                            guards.push(self.require(
                                &call("Member", [Text(k.clone()), keys.clone()]),
                                false,
                                y,
                            )?);
                            if !self.defeq(v, item) {
                                return Err(self.error(
                                    y,
                                    format!("override must preserve field `{k}` of type {item}"),
                                ));
                            }
                        }
                        lt.clone()
                    }
                    ("Record", [Row(left)]) => {
                        let mut fields = left.clone();
                        for (k, v) in right {
                            if n == "merge" && fields.contains_key(k) {
                                return Err(self.error(y, format!("duplicate field `{k}`")));
                            }
                            if n == "override" && fields.get(k) != Some(v) {
                                return Err(self.error(
                                    y,
                                    format!("override must preserve field `{k}` and its type"),
                                ));
                            }
                            fields.insert(k.clone(), v.clone());
                        }
                        call("Record", [Row(fields)])
                    }
                    _ => return Err(err("expected a concrete record or package collection")),
                };
                (call(n, [l, r]).guarded(guards), result)
            }
            ("drv" | "package", [x]) => return self.derivation(x),
            _ => return Err(self.error(e, format!("invalid arguments to `{n}`"))),
        })
    }
}
