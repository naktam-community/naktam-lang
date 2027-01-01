use super::*;
use naktam_core::{product, term::Fields};
use naktam_syntax::{File, PatternField};

pub(super) use naktam_core::product::GADT_ROW;
pub(super) const GADT_VIEW: &str = "Std.RecordGadt.view";

pub(super) struct Maps {
    pub operations: File,
    pub policy: Program,
    pub reads: Program,
}

// The map interface depends on the checked product declarations.
fn map_files() -> anyhow::Result<Maps> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut maps = naktam_syntax::parse(include_str!("maps.nk"))?;
    let mut policy = naktam_syntax::parse(include_str!("map-policy.nk"))?;
    let mut reads = naktam_syntax::parse(include_str!("map-reads.nk"))?;
    let mut names = product_host_bindings();
    names.extend(declarations(&maps, Some("#map")));
    names.extend(declarations(&policy, Some("#map")));
    names.extend(declarations(&reads, Some("#map")));
    let mut resolver = Resolver::new(0, names, BTreeMap::new());
    for file in [&mut maps, &mut policy, &mut reads] {
        resolver.items(file)?;
    }
    Ok(Maps {
        operations: maps,
        policy: naktam_elab::elaborate(&policy, vec![])?,
        reads: naktam_elab::elaborate(&reads, vec![])?,
    })
}
pub(super) static MAPS: LazyLock<Maps> = LazyLock::new(|| map_files().expect("map interfaces"));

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
        let (Lam(i, _, body), Pi(Mode::Implicit, j, _, _, result), App(_, args)) = (
            Bodies::new(self).require(adapter),
            &self.globals[adapter].ty,
            term,
        ) else {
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

    // Specialize the layout binder shared by map patches and environments.
    // Only propose the shape: the checked signature determines the element
    // type and replay verifies both indices of the actual product.
    pub(super) fn layout_operation(&self, name: &str, row: &Term) -> Option<Judgment> {
        fn layout(t: &Term) -> Option<Term> {
            match t.named() {
                ("#product.End", []) => Some(c("#product.Empty")),
                ("#product.Cell", [k, _, rest]) => {
                    Some(call("#product.Field", [k.clone(), layout(rest)?]))
                }
                ("#product.Fork", [l, r]) => {
                    Some(call("#product.Branch", [layout(l)?, layout(r)?]))
                }
                _ => None,
            }
        }
        let (GADT_ROW, [_, payload]) = row.named() else {
            return None;
        };
        let shape = layout(payload)?;
        let Pi(Mode::Implicit, id, _, _, rest) = &self.globals[name].ty else {
            return None;
        };
        let signature = self.subst(rest, *id, &shape);
        Some((call(name, [shape]), signature))
    }

    fn map_replace(&mut self, map: Judgment, element: &Term, patch: &Expr) -> Result<Judgment> {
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
        let op = self
            .layout_operation("#map.replace", &self.nf(&ty))
            .ok_or_else(|| {
                self.error(patch, "expected a record of map values with a known layout")
            })?;
        let (v, t) = self.apply_operation(patch, op, [map, (value, ty)])?;
        Ok((v, self.nf(&t)))
    }

    // Record constructors and projections embed the layout as ordinary
    // arguments. Reduction can nest two copies of one definition's binder
    // (e.g. wrap (wrap f)). Give just the shadowing copy a fresh identity
    // before emitting it. A product scopes its range, never its domain.
    pub(super) fn freshen_layout(&self, mut ty: Term) -> Term {
        fn visit(env: &Checker, t: &mut Term, bound: &mut Vec<Id>) {
            if let Pi(_, _, _, domain, _) = t {
                visit(env, domain, bound);
            }
            match t {
                Lam(id, name, body) | Pi(_, id, name, _, body) => {
                    if *id != 0 && bound.contains(id) {
                        let fresh = env.id();
                        **body = env.subst(body, *id, &Local(fresh, name.clone()));
                        *id = fresh;
                    }
                    bound.push(*id);
                    visit(env, body, bound);
                    bound.pop();
                }
                App(f, xs) => {
                    visit(env, std::sync::Arc::make_mut(f), bound);
                    for x in xs {
                        visit(env, x, bound);
                    }
                }
                Ann(x, a) => {
                    visit(env, x, bound);
                    visit(env, a, bound);
                }
                List(xs) => {
                    for x in xs {
                        visit(env, x, bound);
                    }
                }
                Case(_, arms) => {
                    for (_, x) in arms {
                        visit(env, x, bound);
                    }
                }
                Local(..) | Const(_) | Meta(_) | Certificate(_) | Nat(_) | Text(_) => (),
            }
        }
        visit(self, &mut ty, &mut Vec::new());
        ty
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
                let want = expected.and_then(|row| Self::gadt_field_type(row, k));
                let (v, ty) = self.judge(x, want)?;
                let ty = self.freshen_layout(ty);
                values.insert(k.clone(), Self::callback(v, &ty));
                ty
            };
            if self.large(&ty) {
                return Err(self.error(x, "record fields must have small types"));
            }
            types.insert(k.clone(), ty);
        }
        let ty = self.product_type(types);
        if is_type {
            return Ok((ty, c("Type")));
        }
        product::pack(ty, values).ok_or_else(|| Diagnostic::new(None, "invalid product layout"))
    }

    // A proposition is not a Type. Select a proof cell without resizing it.
    // Replay checks the proposed constructor at the original field type.
    fn proof_field(&self, field: &Term) -> bool {
        let mut ty = field;
        while let Pi(_, _, _, _, body) = ty {
            ty = body;
        }
        let (Local(i, _), args) = ty.split() else {
            return self.predicate(ty);
        };
        // A predicate can be bound by this field's own telescope, as in
        // (p : Prop) -> p or (p : Nat -> Prop) -> p 0 -> p 0. Those binders
        // are no longer in locals by the time the row is assembled.
        let mut scope = field;
        while let Pi(_, j, _, domain, body) = scope {
            if i == j {
                return lower::predicate_arity(domain) == Some(args.len());
            }
            scope = body;
        }
        self.locals
            .iter()
            .find(|b| matches!(&b.value,Local(j,_) if j==i))
            .and_then(|b| lower::predicate_arity(&b.ty))
            == Some(args.len())
    }

    // Both indices come from the same ordered map. Splitting wide rows
    // bounds constructor depth and avoids a copy of a long suffix type at
    // every position. No record-specific rule is needed for conversion.
    pub(super) fn product_type(&self, fields: Fields) -> Term {
        product::row_type(fields, |ty| self.proof_field(ty))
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

    // A builder may construct the outer specification in a different
    // order. Repack only that product, never the environment inside it.
    pub(super) fn adapter_product(&self, value: Term, ty: Term) -> Option<Judgment> {
        let (id, fields) = self.product_fields(&self.freshen_layout(ty))?;
        let (values, types): (Fields, Fields) = fields
            .into_iter()
            .map(|(k, (v, t))| ((k.clone(), v), (k, t)))
            .unzip();
        let (body, result) = product::pack(self.product_type(types), values)?;
        Some((Lam(id, String::new(), Box::new(body)).app(value), result))
    }

    fn product_patch(
        &mut self,
        site: &Expr,
        op: &str,
        left: Judgment,
        patch: &Expr,
        key: Option<String>,
    ) -> Result<Judgment> {
        let left = (left.0, self.freshen_layout(left.1));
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
            let Some((id, fields)) = self.product_fields(&self.freshen_layout(self.nf(&t))) else {
                return Err(self.error(patch, format!("expected a concrete `{op}` record")));
            };
            right = Some((id, v));
            fields
        };
        // Report all overlaps between the two original layouts, even if the
        // values agree. Neither side has precedence in a disjoint union.
        let disjoint = matches!(op, "merge" | "insert");
        if disjoint {
            let overlaps: Vec<_> = changes
                .keys()
                .filter(|k| entries.contains_key(*k))
                .map(|k| format!("`{k}`"))
                .collect();
            if !overlaps.is_empty() {
                let suffix = if overlaps.len() == 1 { "" } else { "s" };
                return Err(self.error(patch, format!(
                    "duplicate field{suffix} {} in `{op}`; each field must come from one source",
                    overlaps.join(", ")
                )));
            }
        }
        let labels = List(changes.keys().cloned().map(Text).collect());
        for (k, (v, t)) in changes {
            if self.large(&t) {
                return Err(self.error(patch, "record fields must have small types"));
            }
            if op == "override" && !entries.get(&k).is_some_and(|(_, a)| self.defeq(a, &t)) {
                return Err(self.error(
                    patch,
                    format!("override must preserve field `{k}` and its type"),
                ));
            }
            let t = self.freshen_layout(t);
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
        let (mut v, t) =
            product::pack(ty, values).ok_or_else(|| self.error(site, "invalid product layout"))?;
        if let Some((id, input)) = right {
            v = Lam(id, String::new(), Box::new(v)).app(input);
        }
        let input = if disjoint {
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

    pub(super) fn gadt_field_type<'a>(row: &'a Term, key: &str) -> Option<&'a Term> {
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
        let value = call("#product.unpack", [keys.clone(), payload.clone(), record]);
        Self::read_cell(value, payload, k)
    }

    fn read_cell(mut value: Term, payload: &Term, k: &str) -> Option<Judgment> {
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

    // A separate `unpack` per import copies both indices of the entire
    // product into every projection. Bind each fork path once under the
    // linker's private parameter, leaving only a bounded cell read per key.
    pub(super) fn input_block(
        &mut self,
        var: Term,
        keys: &Term,
        layout: &Term,
        body: &Expr,
        want: Option<&Term>,
    ) -> Result<Judgment> {
        fn split(env: &mut Checker, ids: &mut Vec<Id>, value: Term, layout: &Term) {
            let id = env.id();
            env.bind_let(id, value);
            ids.push(id);
            let local = Local(id, String::new());
            if let ("#product.Fork", [l, r]) = layout.named() {
                for (op, part) in [("#product.leftPart", l), ("#product.rightPart", r)] {
                    let path = call(op, [l.clone(), r.clone(), local.clone()]);
                    split(env, ids, path, part);
                }
                return;
            }
            let mut cell = layout;
            while let ("#product.Cell", [Text(k), _, tail]) = cell.named() {
                if let Some(field) = Checker::read_cell(local.clone(), layout, k) {
                    env.input_fields.insert(k.clone(), field);
                }
                cell = tail;
            }
        }
        let mut ids = Vec::new();
        let root = call("#product.unpack", [keys.clone(), layout.clone(), var]);
        split(self, &mut ids, root, layout);
        let result = self.judge(body, want);
        self.input_fields.clear();
        let (mut value, mut ty) = result?;
        for id in ids.into_iter().rev() {
            let rhs = self.let_values[&id].clone();
            if ty.free(id) {
                ty = self.subst(&ty, id, &rhs);
            }
            value = Lam(id, String::new(), Box::new(value)).app(rhs);
        }
        Ok((value, ty))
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
        let shape = self.freshen_layout(self.nf(&result));
        let method = Self::gadt_field_type(&shape, k)?;
        let first = params
            .iter()
            .find(|(_, i, _, _)| method.free(*i))
            .map(|(_, i, _, _)| i);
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
        // A constant field (e.g. a dictionary's name) has no live type
        // parameter. Specialize at the empty product, not an unsolved meta.
        let shared = if first.is_some() {
            fresh(self)
        } else {
            self.product_type(Fields::new())
        };
        let mut record = v.clone();
        let mut ty = method.clone();
        let mut specialized = shape.clone();
        for (_, i, _, _) in &params {
            let a = if Some(i) == first || !method.free(*i) {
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

    // Expand `...` to ordinary field puns only once the expected type is
    // available. A local Has witness cannot enumerate an abstract row.
    fn remaining_fields(&mut self, pat: &Pattern, ty: &Term) -> Result<Vec<PatternField>> {
        let Some(span) = &pat.rest else {
            return Ok(vec![]);
        };
        let shape = if matches!(ty, Pi(..)) && dictionary::key(ty).is_some() {
            self.nf(&inductive::peel(ty.clone()).1)
        } else {
            self.nf(ty)
        };
        let unknown = || {
            Diagnostic::new(
                span.clone(),
                format!("`...` requires a record with statically known fields, found {ty}"),
            )
        };
        let (GADT_ROW, [List(keys), payload]) = shape.named() else {
            return Err(unknown());
        };
        let selected: BTreeSet<_> = pat.fields.iter().map(|f| &f.label).collect();
        let mut extra = vec![];
        for key in keys {
            let Text(label) = key else {
                return Err(unknown());
            };
            if selected.contains(label) {
                continue;
            }
            if !naktam_syntax::binding_name(label) {
                return Err(Diagnostic::new(
                    span.clone(),
                    format!("`...` cannot bind field `{label}` as a local name"),
                ));
            }
            if payload.product_field(label).is_none() {
                return Err(unknown());
            }
            extra.push(PatternField {
                label: label.clone(),
                span: span.clone(),
                pattern: Pattern::variable(label.clone(), span.clone()),
            });
        }
        self.record(span.clone(), ty, None);
        Ok(extra)
    }

    pub(super) fn bind_fields(
        &mut self,
        v: &Term,
        t: &Term,
        pat: &Pattern,
        seen: &mut BTreeSet<String>,
    ) -> Result<()> {
        let extra = self.remaining_fields(pat, t)?;
        for field in pat.fields.iter().chain(&extra) {
            let mut site: Expr = E::Var(field.label.clone()).into();
            site.span = Some(field.span.clone());
            let (value, ty) = self.field_access(&site, v.clone(), t.clone(), &field.label, true)?;
            let child = &field.pattern;
            if child.is_record() {
                self.bind_fields(&value, &ty, child, seen)?;
            } else if child.name != "_" {
                if !seen.insert(child.name.clone()) {
                    return Err(Diagnostic::new(
                        child.span.clone(),
                        format!("duplicate pattern variable `{}`", child.name),
                    ));
                }
                self.bind(&child.name, ty, value, Some(child.span.clone()), false);
            }
        }
        Ok(())
    }

    // Refutable patterns use the ordinary constructor matrix. Follow the
    // actual payload (including balanced and library-built rows), pruning
    // unmentioned subtrees to wildcards. No label tests survive elaboration.
    pub(super) fn product_pattern(&mut self, pat: &Pattern, domain: &Term) -> Result<Pattern> {
        fn constructor(name: &str, args: Vec<Pattern>) -> Pattern {
            Pattern {
                name: name.into(),
                span: 0..0,
                args,
                constructor: true,
                fields: vec![],
                rest: None,
            }
        }
        fn wildcard() -> Pattern {
            Pattern::variable("_".into(), 0..0)
        }
        fn cells(layout: &Term, fields: &mut BTreeMap<&str, &Pattern>) -> Option<Pattern> {
            if fields.is_empty() {
                return None;
            }
            let (ctor, left, right) = match layout.named() {
                ("#product.Fork", [l, r]) => ("#product.Join", cells(l, fields), cells(r, fields)),
                (name @ ("#product.Cell" | "#product.Fact"), [Text(key), _, tail]) => {
                    let ctor = if name == "#product.Cell" {
                        "#product.Cons"
                    } else {
                        "#product.Prove"
                    };
                    (
                        ctor,
                        fields.remove(key.as_str()).cloned(),
                        cells(tail, fields),
                    )
                }
                _ => return None,
            };
            if left.is_none() && right.is_none() {
                return None;
            }
            Some(constructor(
                ctor,
                vec![
                    left.unwrap_or_else(wildcard),
                    right.unwrap_or_else(wildcard),
                ],
            ))
        }
        let (GADT_ROW, [_, layout]) = domain.named() else {
            return Err(Diagnostic::new(
                pat.span.clone(),
                format!("record pattern requires a concrete record, found {domain}"),
            ));
        };
        let extra = self.remaining_fields(pat, domain)?;
        let mut fields = pat
            .fields
            .iter()
            .chain(&extra)
            .map(|f| (f.label.as_str(), &f.pattern))
            .collect();
        let payload = cells(layout, &mut fields);
        for field in &pat.fields {
            if fields.contains_key(field.label.as_str()) {
                return Err(Diagnostic::new(
                    field.span.clone(),
                    format!("missing field `{}` in {domain}", field.label),
                ));
            }
        }
        Ok(constructor(
            "#product.Wrap",
            vec![payload.unwrap_or_else(wildcard)],
        ))
    }

    pub(super) fn project(&mut self, e: &Expr, r: &Expr, k: &str) -> Result<Judgment> {
        if matches!(&r.kind, E::Var(n) if n == "#inputs")
            && let Some(field) = self.input_fields.get(k)
        {
            return Ok(field.clone());
        }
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
                let ty = self.freshen_layout(ty);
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
            _ if ty.is_producer() && k == "out" && !pattern => Ok((
                call("#nix.render", [call("output", [v, Text("out".into())])]),
                c("Text"),
            )),
            _ if ty.is_producer() && !pattern => Err(self.error(
                e,
                format!(
                    "cannot project `{k}` from Drv; select a named output with `output d \"{k}\"`"
                ),
            )),
            _ if ty.is_artifact() && k == "path" && !pattern => {
                Ok((call("#nix.render", [v]), c("Text")))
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
            _ => Err(self.error(e, format!("invalid arguments to `{n}`"))),
        }
    }
}
