use super::*;
use naktam_core::term::Fields;
use naktam_syntax::File;

pub(super) const GADT_ROW: &str = "Std.RecordGadt.Row";
pub(super) const GADT_VIEW: &str = "Std.RecordGadt.view";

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
        if self.gadt_records {
            return self.gadt_record_expr(is_type, fields, expected);
        }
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
    fn gadt_record_type(&self, fields: &Fields) -> Term {
        let keys = List(fields.keys().cloned().map(Text).collect());
        let mut payload = c("Std.RecordGadt.End");
        for (key, ty) in fields.iter().rev() {
            payload = call(
                "Std.RecordGadt.Cell",
                [Text(key.clone()), ty.clone(), payload],
            );
        }
        call(GADT_ROW, [keys, payload])
    }

    fn gadt_field_type(&self, row: &Term, key: &str) -> Option<Term> {
        let (family, [_, mut payload]) = row.named() else {
            return None;
        };
        if family != GADT_ROW {
            return None;
        }
        loop {
            let value = self.nf(payload);
            let (ctor, args) = value.named();
            match (ctor, args) {
                ("Std.RecordGadt.Cell", [Text(label), ty, _]) if label == key => {
                    return Some(ty.clone());
                }
                ("Std.RecordGadt.Cell", [_, _, rest]) => payload = rest,
                _ => return None,
            }
        }
    }

    fn gadt_record_expr(
        &mut self,
        is_type: bool,
        source_fields: &naktam_core::Fields,
        expected: Option<&Term>,
    ) -> Result<Judgment> {
        let mut values = Fields::new();
        let mut types = Fields::new();
        let expected = expected.map(|ty| self.nf(ty));
        for (key, expr) in source_fields {
            let field_expected = expected
                .as_ref()
                .and_then(|row| self.gadt_field_type(row, key));
            let (value, ty) = if is_type {
                (Term::Nat(0u8.into()), self.form(expr)?)
            } else {
                self.judge(expr, field_expected.as_ref())?
            };
            if self.large(&ty) {
                return Err(self.error(expr, "record fields must have small types"));
            }
            values.insert(key.clone(), Self::callback(value, &ty));
            types.insert(key.clone(), ty);
        }
        let row_type = self.gadt_record_type(&types);
        if is_type {
            return Ok((row_type, c("Type")));
        }
        let empty_site = Expr::from(E::Record(false, Fields::new()));
        let site = source_fields.values().next().unwrap_or(&empty_site);
        if let Some(want) = expected.as_ref()
            && !self.unify(&row_type, want)
        {
            return Err(self.error(
                site,
                format!(
                    "Type mismatch: expected {}, found {row_type}",
                    self.nf(want)
                ),
            ));
        }
        let labels: Vec<_> = types.keys().cloned().collect();
        let start = self
            .globals
            .get("Std.RecordGadt.start")
            .ok_or_else(|| self.error(site, "Std.RecordGadt is required for record syntax"))?;
        let mut builder = start.value.clone();
        let mut builder_type = start.ty.clone();
        for key in labels.iter().rev() {
            (builder, builder_type) = self.operation(
                source_fields
                    .get(key)
                    .expect("record field type has a value"),
                "Std.RecordGadt.add",
                [
                    (Text(key.clone()), c("Text")),
                    (values[key].clone(), types[key].clone()),
                    (builder, builder_type),
                ],
            )?;
        }
        let (value, result) =
            self.operation(site, "Std.RecordGadt.finish", [(builder, builder_type)])?;
        if !self.unify(&result, &row_type) {
            return Err(self.error(site, format!("record layout does not match {row_type}")));
        }
        Ok((value, self.zonk(&result)))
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
    // A family projection may mention only a subset of the dictionary's
    // type parameters. As for d.pure, reuse the first live type for the
    // unused ones. A pattern binds the method, not one specialization of it.
    fn family_projection(
        &mut self,
        v: &Term,
        t: &Term,
        k: &str,
        abstract_types: bool,
    ) -> Option<Judgment> {
        if !matches!(t, Pi(..)) || dictionary::key(t).is_none() {
            return None;
        }
        let (params, result) = inductive::peel(t.clone());
        let shape = self.nf(&result);
        let ("Record", [Row(fields)]) = shape.named() else {
            return None;
        };
        let method = fields.get(k)?;
        let (_, first, _, _) = params.iter().find(|(_, i, _, _)| method.free(*i))?;
        let mut binders = vec![];
        let mut fresh = |env: &mut Self| {
            if abstract_types {
                let id = env.id();
                let name = format!("t{}", binders.len());
                binders.push((id, name.clone()));
                Local(id, name)
            } else {
                env.implicit(&c("Type"))
            }
        };
        let shared = fresh(self);
        let mut record = v.clone();
        let mut ty = method.clone();
        for (_, i, _, _) in &params {
            let a = if i == first || !method.free(*i) {
                shared.clone()
            } else {
                fresh(self)
            };
            ty = self.subst(&ty, *i, &a);
            record = record.app(a);
        }
        let mut value = Proj(Box::new(record), k.into());
        for (id, name) in binders.into_iter().rev() {
            value = Lam(id, name.clone(), Box::new(value));
            ty = Pi(Mode::Implicit, id, name, Box::new(c("Type")), Box::new(ty));
        }
        if abstract_types {
            value = value.annotated(ty.clone());
        }
        Some((value, ty))
    }

    pub(super) fn bind_fields(
        &mut self,
        v: &Term,
        t: &Term,
        fields: &[(String, Span)],
    ) -> Result<()> {
        for (name, span) in fields {
            let mut site: Expr = E::Var(name.clone()).into();
            site.span = Some(span.clone());
            let (value, field) = self.field_access(&site, v.clone(), t.clone(), name, true)?;
            self.bind(name, field, value, Some(span.clone()), false);
        }
        Ok(())
    }
    pub(super) fn project(&mut self, e: &Expr, r: &Expr, k: &str) -> Result<Judgment> {
        let (v, t) = self.judge(r, None)?;
        self.field_access(e, v, t, k, false)
    }
    fn field_access(
        &mut self,
        e: &Expr,
        v: Term,
        t: Term,
        k: &str,
        pattern: bool,
    ) -> Result<Judgment> {
        if let Some(method) = self.family_projection(&v, &t, k, pattern) {
            return Ok(method);
        }
        let ty = self.nf(&t);
        match ty.named() {
            // Opt in only through a direct import of the checked row reader.
            // Abstract rows need a local Has witness; concrete rows can
            // derive it from Path. Never use an unrelated function named view.
            _ if (ty.named().0 == GADT_ROW || matches!(ty, Local(..)))
                && self.dictionaries.imports(GADT_VIEW)
                && self.globals.contains_key(GADT_VIEW) =>
            {
                let (value, field) =
                    self.operation(e, GADT_VIEW, [(Text(k.into()), c("Text")), (v, ty)])?;
                Ok((value, self.zonk(&field)))
            }
            ("Drv", []) if k == "out" && !pattern => Ok((
                call("#nix.render", [call("output", [v, Text("out".into())])]),
                c("Text"),
            )),
            ("Drv", []) if !pattern => Err(self.error(
                e,
                format!(
                    "cannot project `{k}` from Drv; select a named output with `output d \"{k}\"`"
                ),
            )),
            ("Store", []) if k == "path" && !pattern => Ok((call("#nix.render", [v]), c("Text"))),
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
            _ if pattern => Err(self.error(
                e,
                format!("record pattern requires a record with field `{k}`, found {ty}"),
            )),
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
