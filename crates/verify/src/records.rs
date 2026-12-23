use super::*;
use naktam_core::term::Fields;
use naktam_syntax::File;

pub(super) const GADT_ROW: &str = "#product.Row";
pub(super) const GADT_VIEW: &str = "Std.RecordGadt.view";

pub(super) struct Rows {
    pub operations: File,
    pub library: File,
    pub policy: Program,
    pub maps: File,
    pub reads: Program,
}

// Keep the remaining schema operations separate from the product-based
// map policy. The latter is checked only after product declarations exist.
fn row_files() -> anyhow::Result<Rows> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut operations = naktam_syntax::parse(include_str!("rows.nk"))?;
    let mut library = naktam_syntax::parse(include_str!("schema.nk"))?;
    let mut maps = naktam_syntax::parse(include_str!("maps.nk"))?;
    let mut policy = naktam_syntax::parse(include_str!("map-policy.nk"))?;
    let mut reads = naktam_syntax::parse(include_str!("map-reads.nk"))?;
    let mut names = declarations(&operations, Some("#row"));
    names.extend(declarations(&library, Some("#row")));
    let mut resolver = Resolver::new(0, names, BTreeMap::new());
    resolver.items(&mut operations)?;
    resolver.items(&mut library)?;

    let mut names = product_bindings();
    names.extend(declarations(&maps, Some("#map")));
    names.extend(declarations(&policy, Some("#map")));
    names.extend(declarations(&reads, Some("#map")));
    let mut resolver = Resolver::new(0, names, BTreeMap::new());
    for file in [&mut maps, &mut policy, &mut reads] {
        resolver.items(file)?;
    }
    Ok(Rows {
        operations,
        library,
        policy: naktam_elab::elaborate(&policy, vec![])?,
        maps,
        reads: naktam_elab::elaborate(&reads, vec![])?,
    })
}
pub(super) static ROWS: LazyLock<Rows> = LazyLock::new(|| row_files().expect("record interfaces"));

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

    fn map_replace(&mut self, map: Judgment, element: &Term, patch: &Expr) -> Result<Judgment> {
        // Read the payload, not just the separate label list. Replay checks
        // the proposed layout against both indices of the original product.
        fn layout(t: &Term) -> Option<Term> {
            match t.named() {
                ("#product.End", []) => Some(c("#map.Empty")),
                ("#product.Cell", [k, _, rest]) => {
                    Some(call("#map.Field", [k.clone(), layout(rest)?]))
                }
                ("#product.Fork", [l, r]) => Some(call("#map.Branch", [layout(l)?, layout(r)?])),
                _ => None,
            }
        }
        // Guide empty lists, callbacks and indexed constructors in a literal.
        let expected = match &patch.kind {
            E::Record(false, fields) => Some(
                self.product_type(
                    fields
                        .iter()
                        .map(|(k, _)| (k.clone(), element.clone()))
                        .collect(),
                ),
            ),
            _ => None,
        };
        let (value, ty) = self.judge(patch, expected.as_ref())?;
        let row = self.nf(&ty);
        let shape = match row.named() {
            (GADT_ROW, [_, payload]) => layout(payload),
            _ => None,
        }
        .ok_or_else(|| self.error(patch, "expected a record of map values with a known layout"))?;
        let Pi(Mode::Implicit, id, _, _, rest) = &self.globals["#map.replace"].ty else {
            return Err(self.error(patch, "invalid map replacement signature"));
        };
        let op = (
            call("#map.replace", [shape.clone()]),
            self.subst(rest, *id, &shape),
        );
        let (v, t) = self.apply_operation(patch, op, [map, (value, ty)])?;
        Ok((v, self.nf(&t)))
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
                    ("Record", [Row(schema)]) => schema.get(k).cloned(),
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
        if self.builtin && (head == Some("Record") || (self.host_records && head != Some(GADT_ROW)))
        {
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
        let (body, result) = Self::pack_product(self.product_type(types), values)?;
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
        let values = fields
            .keys()
            .map(|k| (k.clone(), Proj(Box::new(input.clone()), k.clone())))
            .collect();
        let (row, _) = Self::pack_product(self.product_type(fields.clone()), values)?;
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
        let Some((id, fields)) = self.product_fields(&ty) else {
            return (value, ty);
        };
        let mut types = Fields::new();
        let mut values = Fields::new();
        for (k, (v, t)) in fields {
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
        let method = Self::gadt_field_type(&shape, k)?;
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
        let mut value = Self::product_read(record, &specialized, k)?.0;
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
            // Checked ABI adapters only inspect fixed, concrete layouts.
            ("Record", [Row(fields)]) if self.builtin => {
                let ty = fields
                    .get(k)
                    .ok_or_else(|| self.error(e, format!("missing field `{k}` in {ty}")))?;
                Ok((Proj(Box::new(v), k.into()), ty.clone()))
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
        match (n, args) {
            ("insert", [key, x, r]) => {
                let key = self.check(key, &c("Text"))?;
                let (v, t) = self.judge(r, None)?;
                let Text(label) = self.nf(&key) else {
                    return Err(err("insert expects a known field name"));
                };
                self.product_patch(e, n, (v, self.nf(&t)), x, Some(label))
            }
            ("merge" | "overlay" | "override", [x, y]) => {
                let (l, left_type) = self.judge(x, None)?;
                let lt = self.nf(&left_type);
                if n == "override"
                    && let ("KnownMap", [element, _]) = lt.named()
                {
                    return self.map_replace((l, left_type), element, y);
                }
                self.product_patch(e, n, (l, lt), y, None)
            }
            ("drv" | "package", [x]) => self.derivation(x),
            _ => Err(self.error(e, format!("invalid arguments to `{n}`"))),
        }
    }
}
