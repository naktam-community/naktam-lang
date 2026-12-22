use super::*;
use naktam_core::term::Fields;
use naktam_syntax::File;

pub(super) const GADT_ROW: &str = "#product.Row";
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
        let mut values = Fields::new();
        let mut types = Fields::new();
        // Check in source order, then construct in canonical label order.
        for (k, x) in fields {
            let ty = if is_type {
                self.form(x)?
            } else {
                let want = expected.and_then(|row| match row.named() {
                    ("Record", [s]) => self.infer_field(s, k).map(|(ty, _)| ty),
                    _ => Self::gadt_field_type(row, k).cloned(),
                });
                let (v, ty) = self.judge(x, want.as_ref())?;
                values.insert(k.clone(), Self::callback(v, &ty));
                ty
            };
            if self.large(&ty) {
                return Err(self.error(x, "record fields must have small types"));
            }
            types.insert(k.clone(), ty);
        }
        // Only the original host interfaces still take schema-indexed
        // records. Ordinary source syntax is independent of imports.
        let head = expected.map(|t| t.named().0);
        if head == Some("Record") || (self.host_records && head != Some(GADT_ROW)) {
            let ty = call("Record", [Row(types)]);
            return Ok(if is_type {
                (ty, c("Type"))
            } else {
                (Record(values), ty)
            });
        }
        let ty = self.product_type(types);
        if is_type {
            return Ok((ty, c("Type")));
        }
        Self::pack_product(ty, values)
            .ok_or_else(|| Diagnostic::new(None, "invalid product layout"))
    }

    // A proposition is not a Type. Select a proof cell without resizing it.
    // Replay checks the proposed constructor at the original field type.
    fn proof_field(&self, mut ty: &Term) -> bool {
        while let Pi(_, _, _, _, body) = ty {
            ty = body;
        }
        let (Local(i, _), args) = ty.split() else {
            return self.predicate(ty);
        };
        let Some(binding) = self
            .locals
            .iter()
            .find(|b| matches!(&b.value,Local(j,_) if j==i))
        else {
            return false;
        };
        let mut result = &binding.ty;
        for _ in args {
            let Pi(_, _, _, _, body) = result else {
                return false;
            };
            result = body;
        }
        result == &c("Prop")
    }

    // Both indices come from the same ordered map. Splitting wide rows
    // bounds constructor depth and avoids a copy of a long suffix type at
    // every position. No record-specific rule is needed for conversion.
    pub(super) fn product_type(&self, fields: Fields) -> Term {
        Self::product_type_by(fields, |ty| self.proof_field(ty))
    }

    pub(super) fn product_type_by(fields: Fields, proof: impl Fn(&Term) -> bool) -> Term {
        let keys = List(fields.keys().cloned().map(Text).collect());
        call(
            GADT_ROW,
            [
                keys,
                Self::product_layout(&fields.into_iter().collect::<Vec<_>>(), &proof),
            ],
        )
    }

    fn product_layout(fields: &[(String, Term)], proof: &impl Fn(&Term) -> bool) -> Term {
        const BLOCK: usize = 8;
        if fields.len() > BLOCK {
            let (l, r) = fields.split_at(fields.len() / 2);
            return call(
                "#product.Fork",
                [
                    Self::product_layout(l, proof),
                    Self::product_layout(r, proof),
                ],
            );
        }
        fields
            .iter()
            .rev()
            .fold(c("#product.End"), |rest, (key, ty)| {
                let cell = if proof(ty) {
                    "#product.Fact"
                } else {
                    "#product.Cell"
                };
                call(cell, [Text(key.clone()), ty.clone(), rest])
            })
    }

    // Follow the actual layout rather than re-sorting it: override must
    // preserve even a noncanonical layout constructed by the library.
    pub(super) fn pack_product(ty: Term, mut fields: Fields) -> Option<Judgment> {
        fn pack(layout: &Term, fields: &mut Fields) -> Option<Term> {
            match layout.named() {
                ("#product.End", []) => Some(c("#product.Nil")),
                ("#product.Fork", [l, r]) => Some(call(
                    "#product.Join",
                    [l.clone(), r.clone(), pack(l, fields)?, pack(r, fields)?],
                )),
                (name @ ("#product.Cell" | "#product.Fact"), [Text(key), ty, rest]) => {
                    let ctor = if name == "#product.Cell" {
                        "#product.Cons"
                    } else {
                        "#product.Prove"
                    };
                    Some(call(
                        ctor,
                        [
                            Text(key.clone()),
                            ty.clone(),
                            rest.clone(),
                            fields.remove(key)?,
                            pack(rest, fields)?,
                        ],
                    ))
                }
                _ => None,
            }
        }
        let (GADT_ROW, [keys, layout]) = ty.named() else {
            return None;
        };
        let cells = pack(layout, &mut fields)?;
        let value = call("#product.Wrap", [keys.clone(), layout.clone(), cells]);
        fields.is_empty().then_some((value, ty))
    }

    // Bind the source once before projecting from it. In particular, an
    // object-producing expression must not be duplicated by an adapter.
    fn product_fields(&self, ty: &Term) -> Option<(Id, BTreeMap<String, Judgment>)> {
        let (GADT_ROW, [List(keys), _]) = ty.named() else {
            return None;
        };
        let id = self.id();
        let mut fields = BTreeMap::new();
        for key in keys {
            let Text(k) = key else { return None };
            let field = Self::product_read(Local(id, String::new()), ty, k)?;
            fields.insert(k.clone(), field);
        }
        Some((id, fields))
    }

    fn schema_product(&self, input: Term, fields: &Fields) -> Option<Judgment> {
        let values = fields
            .keys()
            .map(|k| (k.clone(), Proj(Box::new(input.clone()), k.clone())))
            .collect();
        Self::pack_product(self.product_type(fields.clone()), values)
    }

    // A canonical specification passes through unchanged. An explicit
    // builder may have a different field order. Repack it once, converting
    // only fields whose checked domain requires a host record (the env).
    pub(super) fn adapter_product(
        &self,
        value: Term,
        ty: Term,
        expected: &Term,
    ) -> Option<Judgment> {
        if ty == *expected {
            return Some((value, ty));
        }
        let (id, (body, result)) = if let ("Record", [Row(fields)]) = ty.named() {
            let id = self.id();
            (id, self.schema_product(Local(id, String::new()), fields)?)
        } else {
            let (id, fields) = self.product_fields(&ty)?;
            let mut types = Fields::new();
            let mut values = Fields::new();
            for (key, (v, t)) in fields {
                let (v, t) = if Self::gadt_field_type(expected, &key)?.named().0 == "Record" {
                    self.host_record(v, t)
                } else {
                    (v, t)
                };
                types.insert(key.clone(), t);
                values.insert(key, v);
            }
            (id, Self::pack_product(self.product_type(types), values)?)
        };
        Some((Lam(id, String::new(), Box::new(body)).app(value), result))
    }

    // The frozen entry ABI supplies mixed inputs as a schema record. Pack
    // the actual symbolic fields once, keeping the user's checked type as
    // an annotation on the function being adapted. Replay still checks
    // both the annotation and the outer signature against the input set.
    pub(super) fn input_adapter(&self, value: &Term, ty: &Term, inputs: &Term) -> Option<Judgment> {
        let ("Record", [Row(fields)]) = inputs.named() else {
            return None;
        };
        let Pi(Mode::Explicit, i, name, domain, range) = ty else {
            return None;
        };
        if self.nf(domain).named().0 != GADT_ROW {
            return None;
        }
        let index = self.id();
        let input = Local(index, name.clone());
        let (row, _) = self.schema_product(input, fields)?;
        let range = self.subst(range, *i, &row);
        let body = value.clone().annotated(ty.clone()).app(row);
        Some((
            Lam(index, name.clone(), Box::new(body)),
            Pi(
                Mode::Explicit,
                index,
                name.clone(),
                Box::new(inputs.clone()),
                Box::new(range),
            ),
        ))
    }

    pub(super) fn host_record(&self, value: Term, ty: Term) -> Judgment {
        if ty.named().0 != GADT_ROW {
            return (value, ty);
        }
        let Some((id, fields)) = self.product_fields(&ty) else {
            return (value, ty);
        };
        let mut types = Fields::new();
        let mut values = Fields::new();
        for (k, (v, t)) in fields {
            let (v, t) = self.host_record(v, t);
            types.insert(k.clone(), t);
            values.insert(k, v);
        }
        let result = call("Record", [Row(types)]);
        let body = Record(values).annotated(result.clone());
        (Lam(id, String::new(), Box::new(body)).app(value), result)
    }

    fn product_patch(
        &mut self,
        site: &Expr,
        op: &str,
        left: Judgment,
        patch: &Expr,
        key: Option<String>,
    ) -> Result<Judgment> {
        let Some((id, mut entries)) = self.product_fields(&left.1) else {
            return Err(self.error(site, "expected a concrete record"));
        };
        let mut right = None;
        let changes = if let Some(label) = key {
            BTreeMap::from([(label, self.judge(patch, None)?)])
        } else if let E::Record(false, fields) = &patch.kind {
            let mut out = BTreeMap::new();
            for (k, x) in fields {
                let expected = (op == "override")
                    .then(|| entries.get(k).map(|(_, t)| t))
                    .flatten();
                out.insert(k.clone(), self.judge(x, expected)?);
            }
            out
        } else {
            let (v, t) = self.judge(patch, None)?;
            let Some((id, fields)) = self.product_fields(&self.nf(&t)) else {
                return Err(self.error(patch, "expected a concrete override record"));
            };
            right = Some((id, v));
            fields
        };
        let labels = List(changes.keys().cloned().map(Text).collect());
        for (k, (v, t)) in changes {
            if self.large(&t) {
                return Err(self.error(patch, "record fields must have small types"));
            }
            if matches!(op, "merge" | "insert") && entries.contains_key(&k) {
                return Err(self.error(patch, format!("duplicate field `{k}`")));
            }
            if op == "override" && !entries.get(&k).is_some_and(|(_, a)| self.defeq(a, &t)) {
                return Err(self.error(
                    patch,
                    format!("override must preserve field `{k}` and its type"),
                ));
            }
            entries.insert(k, (Self::callback(v, &t), t));
        }
        let (values, types): (Fields, Fields) = entries
            .into_iter()
            .map(|(k, (v, t))| ((k.clone(), v), (k, t)))
            .unzip();
        let ty = if op == "override" {
            left.1.clone()
        } else {
            self.product_type(types)
        };
        let (mut v, t) = Self::pack_product(ty, values)
            .ok_or_else(|| self.error(site, "invalid product layout"))?;
        if let Some((id, input)) = right {
            v = Lam(id, String::new(), Box::new(v)).app(input);
        }
        let input = if matches!(op, "merge" | "insert") {
            self.operation(
                site,
                "#product.disjoint",
                [(labels, call("List", [c("Text")])), left],
            )?
            .0
        } else {
            left.0
        };
        Ok((Lam(id, String::new(), Box::new(v)).app(input), t))
    }

    fn gadt_field_type<'a>(row: &'a Term, key: &str) -> Option<&'a Term> {
        let (GADT_ROW, [_, payload]) = row.named() else {
            return None;
        };
        payload.product_field(key)
    }

    // Project known products with ordinary, fully instantiated eliminators.
    // This also works before a polymorphic method has been specialized.
    pub(super) fn product_read(record: Term, row: &Term, k: &str) -> Option<Judgment> {
        let (GADT_ROW, [keys, payload]) = row.named() else {
            return None;
        };
        let mut value = call("#product.unpack", [keys.clone(), payload.clone(), record]);
        let mut cell = payload;
        loop {
            if let ("#product.Fork", [left, right]) = cell.named() {
                let (op, next) = if left.product_field(k).is_some() {
                    ("#product.leftPart", left)
                } else {
                    ("#product.rightPart", right)
                };
                value = call(op, [left.clone(), right.clone(), value]);
                cell = next;
                continue;
            }
            let (name @ ("#product.Cell" | "#product.Fact"), [Text(label), field, tail]) =
                cell.named()
            else {
                return None;
            };
            let (head, rest) = if name == "#product.Cell" {
                ("#product.first", "#product.rest")
            } else {
                ("#product.proof", "#product.more")
            };
            let args = [Text(label.clone()), field.clone(), tail.clone(), value];
            if label == k {
                return Some((call(head, args), field.clone()));
            }
            value = call(rest, args);
            cell = tail;
        }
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
        let method = match shape.named() {
            ("Record", [Row(fields)]) => fields.get(k)?,
            _ => Self::gadt_field_type(&shape, k)?,
        };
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
        let mut specialized = shape.clone();
        for (_, i, _, _) in &params {
            let a = if i == first || !method.free(*i) {
                shared.clone()
            } else {
                fresh(self)
            };
            ty = self.subst(&ty, *i, &a);
            specialized = self.subst(&specialized, *i, &a);
            record = record.app(a);
        }
        let mut value = if specialized.named().0 == GADT_ROW {
            Self::product_read(record, &specialized, k)?.0
        } else {
            Proj(Box::new(record), k.into())
        };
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
            (GADT_ROW, _) if Self::gadt_field_type(&ty, k).is_some() => {
                Self::product_read(v, &ty, k)
                    .ok_or_else(|| self.error(e, format!("missing field `{k}` in {ty}")))
            }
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
            (GADT_ROW, _) => Err(self.error(e, format!("missing field `{k}` in {ty}"))),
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
                let record = self.judge(r, None)?;
                let shape = self.nf(&record.1);
                if shape.named().0 == GADT_ROW {
                    let Text(label) = self.nf(&key) else {
                        return Err(err("insert expects a known field name"));
                    };
                    return self.product_patch(e, n, (record.0, shape), x, Some(label));
                }
                let (v, a) = self.judge(x, None)?;
                if self.large(&a) {
                    return Err(self.error(x, "record fields must have small types"));
                }
                if shape.named().0 != "Record" {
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
                if lt.named().0 == GADT_ROW {
                    return self.product_patch(e, n, (l, lt), y, None);
                }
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
                let (r, right_type) = self.host_record(r, self.nf(&right_type));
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
