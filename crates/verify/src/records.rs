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
                let t = schema.and_then(|r| self.field_type(r, k));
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
    pub(super) fn field_type(&self, row: &Term, k: &str) -> Option<Term> {
        let row = self.nf(row);
        if let Row(fs) = &row {
            return fs.get(k).cloned();
        }
        if let ("extend", [Text(key), v, rest]) = row.named() {
            return if key == k {
                Some(v.clone())
            } else {
                self.field_type(rest, k)
            };
        }
        self.locals
            .iter()
            .filter(|b| b.evidence)
            .find_map(|b| match self.nf(&b.ty).named() {
                ("HasField", [s, Text(key), t]) if s == &row && key == k => Some(t.clone()),
                _ => None,
            })
    }
    pub(super) fn project(&mut self, e: &Expr, r: &Expr, k: &str) -> Result<Judgment> {
        let (v, t) = self.judge(r, None)?;
        let ty = self.nf(&t);
        let field = match ty.named() {
            ("Drv", []) if k == "out" => c("Text"),
            ("Record", [s]) => self
                .field_type(s, k)
                .ok_or_else(|| self.error(e, format!("missing field `{k}` in {ty}")))?,
            ("Packages", [keys]) | ("KnownMap", [_, keys]) => {
                self.discharge(&[call("Member", [Text(k.into()), keys.clone()])], e)?;
                if let ("KnownMap", [a, _]) = ty.named() {
                    a.clone()
                } else {
                    c("Drv")
                }
            }
            _ => return Err(self.error(e, format!("cannot project `{k}` from {ty}"))),
        };
        Ok((Proj(Box::new(v), k.into()), field))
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
                self.discharge(&[call("Missing", [s.clone(), key.clone()])], e)?;
                (
                    call(n, [key.clone(), v, record]),
                    call("Record", [self.nf(&call("extend", [key, a, s.clone()]))]),
                )
            }
            ("merge" | "overlay" | "override", [x, y]) => {
                let (l, lt) = self.judge(x, None)?;
                let (r, rt) = self.judge(y, None)?;
                let (lt, rt) = (self.nf(&lt), self.nf(&rt));
                let ("Record", [Row(right)]) = rt.named() else {
                    return Err(err("expected a concrete override record"));
                };
                let result = match lt.named() {
                    ("Packages", [keys]) if n == "override" => {
                        for (k, v) in right {
                            self.discharge(&[call("Member", [Text(k.clone()), keys.clone()])], y)?;
                            if v != &c("Drv") {
                                return Err(err("package replacements must be derivations"));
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
                (call(n, [l, r]), result)
            }
            ("drv" | "package", [x]) => {
                let mut spec: Fields = [
                    ("name", c("Text")),
                    ("system", c("Text")),
                    ("builder", c("Text")),
                    ("args", call("List", [c("Text")])),
                ]
                .into_iter()
                .map(|(k, t)| (k.to_owned(), t))
                .collect();
                if let E::Record(false, fields) = &x.kind
                    && fields.iter().any(|(k, _)| k == "env")
                {
                    spec.insert("env".into(), self.meta());
                }
                let (v, t) = if matches!(x.kind, E::Record(false, _)) {
                    self.judge(x, Some(&call("Record", [Row(spec)])))?
                } else {
                    self.judge(x, None)?
                };
                let t = self.nf(&t);
                let ("Record", [Row(fields)]) = t.named() else {
                    return Err(err("expected a derivation specification"));
                };
                for k in ["name", "system", "builder", "args"] {
                    let want = if k == "args" {
                        call("List", [c("Text")])
                    } else {
                        c("Text")
                    };
                    if fields.get(k) != Some(&want) {
                        return Err(self.error(x, format!("drv requires {k} : {want}")));
                    }
                }
                for (k, ty) in fields {
                    if k == "env" {
                        let ("Record", [Row(env)]) = ty.named() else {
                            return Err(err("env must be a record"));
                        };
                        for (key, v) in env {
                            if v != &c("Text")
                                || key.starts_with("__")
                                || matches!(
                                    &**key,
                                    "name"
                                        | "system"
                                        | "builder"
                                        | "args"
                                        | "out"
                                        | "outputs"
                                        | "outputHash"
                                        | "outputHashMode"
                                        | "outputHashAlgo"
                                        | "allowedReferences"
                                        | "disallowedReferences"
                                        | "allowedRequisites"
                                        | "disallowedRequisites"
                                        | "exportReferencesGraph"
                                        | "preferLocalBuild"
                                        | "allowSubstitutes"
                                        | "passAsFile"
                                        | "structuredAttrs"
                                )
                            {
                                return Err(self.error(
                                    x,
                                    format!("invalid or reserved environment variable `{key}`"),
                                ));
                            }
                        }
                    } else if !matches!(&**k, "name" | "system" | "builder" | "args") {
                        return Err(err("unknown derivation attribute"));
                    }
                }
                (call("drv", [v]), c("Drv"))
            }
            _ => return Err(self.error(e, format!("invalid arguments to `{n}`"))),
        })
    }
}
