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
                let mut spec: Fields = spec_fields().into();
                if let E::Record(false, fields) = &x.kind {
                    for (key, _) in fields {
                        match key.as_str() {
                            "env" => {
                                spec.insert(key.clone(), self.meta());
                            }
                            "sha256" => {
                                spec.insert(key.clone(), c("Text"));
                            }
                            _ => {}
                        }
                    }
                }
                let (v, t) = if matches!(x.kind, E::Record(false, _)) {
                    self.judge(x, Some(&call("Record", [Row(spec)])))?
                } else {
                    self.judge(x, None)?
                };
                let t = self.nf(&t);
                validate_spec(&t).map_err(|msg| self.error(x, msg))?;
                (call("drv", [v]), c("Drv"))
            }
            _ => return Err(self.error(e, format!("invalid arguments to `{n}`"))),
        })
    }
}

pub(super) fn spec_fields() -> [(String, Term); 4] {
    [
        ("name".into(), c("Text")),
        ("system".into(), c("Text")),
        ("builder".into(), c("Text")),
        ("args".into(), call("List", [c("Text")])),
    ]
}

// Shared policy for derivation attributes, applied to independently derived types.
pub(super) fn validate_spec(t: &Term) -> std::result::Result<(), String> {
    let ("Record", [Row(fields)]) = t.named() else {
        return Err("expected a derivation specification".to_string());
    };
    for (k, want) in spec_fields() {
        if fields.get(&k) != Some(&want) {
            return Err(format!("drv requires {k} : {want}"));
        }
    }
    for (k, ty) in fields {
        if k == "sha256" {
            if ty != &c("Text") {
                return Err("sha256 must be Text".to_string());
            }
        } else if k == "env" {
            let ("Record", [Row(env)]) = ty.named() else {
                return Err("env must be a record".to_string());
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
                    return Err(format!("invalid or reserved environment variable `{key}`"));
                }
            }
        } else if !matches!(&**k, "name" | "system" | "builder" | "args") {
            return Err("unknown derivation attribute".to_string());
        }
    }
    Ok(())
}
