//! Move a checked projection to the generator. The worker receives the field
//! (or column) in place of the row, so it needs neither placeholders for the
//! other fields nor a serializer for them.
use super::*;
use reference::Reader;

fn demanded<'p>(t: &'p T, id: Id, keys: &mut BTreeMap<&'p str, Vec<&'p T>>) -> bool {
    if let ("#product.first", [T::Text(key), _, _, value]) = t.named()
        && value.any(&|t| matches!(t, T::Local(i, _) if *i == id))
    {
        // The projection chain must end at this exact argument.
        fn rooted(t: &T, id: Id) -> bool {
            match t.named() {
                ("#product.unpack", [_, _, T::Local(i, _)]) => *i == id,
                ("#product.rest", [_, _, _, v])
                | ("#product.leftPart" | "#product.rightPart", [_, _, v]) => rooted(v, id),
                _ => false,
            }
        }
        if rooted(value, id) {
            keys.entry(key).or_default().push(t);
            return true;
        }
    }
    // Keep conditional or higher-order record demand on the checked path.
    // These strict data operations and canonical Build sequencing cover the
    // initial subset. A projection itself was handled above.
    if let T::App(_, _) = t
        && t.any(&|t| matches!(t, T::Local(i, _) if *i == id))
    {
        let allowed = match t.named() {
            ("readText" | "readBytes" | "#cmp.concat", [_])
            | ("load", [_, _])
            | ("Std.Interface.loadSaved", [_, _, _]) => true,
            ("monadBind", [T::Const(m), T::Const(d), _, _, _, _])
            | ("monadPure", [T::Const(m), T::Const(d), _, _]) => m == "Build" && d == "buildMonad",
            _ => false,
        };
        if !allowed {
            return false;
        }
    }
    match t {
        T::Local(i, _) => *i != id,
        T::Ann(x, _) | T::Lam(_, _, x) => demanded(x, id, keys),
        T::Pi(..) => true,
        _ => {
            let mut ok = true;
            t.children(|x| ok &= demanded(x, id, keys));
            ok
        }
    }
}

pub(super) struct Projection<'p> {
    binder: Binder,
    field: &'p T,
    pub(super) list: bool,
}

impl<'p> Projection<'p> {
    pub(super) fn apply(&self, c: &mut Compiler<'_, 'p>, value: Expr) -> Result<Expr> {
        let field = lambda(current(), self.binder, c.function(self.field)?);
        if !self.list {
            return Ok(call!(Apply, field, value));
        }
        let map = call!(Apply, c.global("Std.List.map")?, call!(Unit));
        let map = call!(Apply, map, call!(Unit));
        Ok(call!(Apply, call!(Apply, map, field), value))
    }
}

// Only inspect the first unconditional action. Looking inside e.g. a match
// would turn an optional output selection into a mandatory dependency.
fn traversal<'p>(mut job: &'p T, scope: Option<&Scope<'p>>) -> Option<(Binder, &'p T, &'p T)> {
    loop {
        if let Some(scope) = scope {
            job = reference::resolve(job, scope);
        }
        match job {
            T::Ann(value, _) | T::Lam(_, _, value) => job = value,
            _ => match job.named() {
                ("Std.Build.traverse", [_, _, T::Lam(b, _, body), xs]) => {
                    return Some((*b, body, xs));
                }
                ("Std.Build.map", [_, _, _, m]) => job = m,
                _ => job = reference::build_bind(job)?.0,
            },
        }
    }
}

impl<'p> Plan<'p> {
    // A list supplied as a function parameter can change representation only
    // if the traversal is its sole use. Other consumers still expect rows.
    pub(super) fn project_parameter(
        &mut self,
        arg: &'p T,
        domain: &'p T,
        binder: Binder,
        body: &'p T,
        scope: &Scope<'p>,
    ) -> Result<Option<usize>> {
        match domain.named() {
            ("#product.Row", [T::List(labels), _]) => {
                let mut fields = BTreeMap::new();
                ensure!(
                    demanded(body, binder.id, &mut fields),
                    "cannot determine unconditional field demand for {domain}"
                );
                if fields.len() == labels.len()
                    && labels
                        .iter()
                        .all(|k| matches!(k, T::Text(k) if fields.contains_key(k.as_str())))
                {
                    return Ok(None);
                }
                self.project(arg, binder, fields, false, scope).map(Some)
            }
            ("List", [row]) if matches!(row.named(), ("#product.Row", _)) => {
                let Some((item, callback, xs @ T::Local(id, _))) = traversal(body, None) else {
                    return Ok(None);
                };
                if *id != binder.id
                    || body.any(&|t| !std::ptr::eq(t, xs) && matches!(t, T::Local(i, _) if i == id))
                {
                    return Ok(None);
                }
                self.column(arg, item, callback, scope).map(Some)
            }
            _ => Ok(None),
        }
    }

    // A lexical capture is replaced at this exact traversal only. In
    // particular the original rows remain available for the exports.
    pub(super) fn project_traversal(&mut self, job: &'p T, scope: &Scope<'p>) -> Result<()> {
        if let Some((item, callback, xs @ T::Local(id, _))) = traversal(job, Some(scope))
            && let Some(closure::Origin::Data(ty)) = scope.get(id)
            && let ("List", [row]) = ty.named()
            && matches!(row.named(), ("#product.Row", _))
        {
            let slot = self.column(xs, item, callback, scope)?;
            self.slots.insert(xs, slot);
        }
        Ok(())
    }

    fn column(
        &mut self,
        xs: &'p T,
        item: Binder,
        callback: &'p T,
        scope: &Scope<'p>,
    ) -> Result<usize> {
        let mut fields = BTreeMap::new();
        ensure!(
            demanded(callback, item.id, &mut fields),
            "cannot determine unconditional traversal field demand"
        );
        self.project(xs, item, fields, true, scope)
    }

    fn project(
        &mut self,
        term: &'p T,
        binder: Binder,
        mut fields: BTreeMap<&str, Vec<&'p T>>,
        list: bool,
        scope: &Scope<'p>,
    ) -> Result<usize> {
        ensure!(
            fields.len() == 1,
            "selective capture requires one directly projected field"
        );
        let (key, uses) = fields.pop_first().unwrap();
        let field = uses[0];
        ensure!(
            !field.any(&|x| matches!(x, T::Local(id, _) if *id != binder.id)),
            "projection .{key} depends on another binding"
        );
        let ("#product.first", [_, ty, _, _]) = field.named() else {
            bail!("unsupported projection .{key}");
        };
        let reader = if matches!(ty.named(), ("Ref", [_]) | ("Std.Interface.Saved", [_, _])) {
            let reader = if matches!(ty.named(), ("Std.Interface.Saved", [_, _])) {
                Reader::saved(ty, list)
            } else {
                Reader::from_source(term, list, Some(key), scope)
            }
            .with_context(|| format!("cannot recover a closed reader for .{key} : {ty}"))?;
            self.shapes.extend_from_slice(reader.layout());
            Some(reader)
        } else {
            if list {
                self.shapes.push(b'l');
            }
            shape(ty, &mut self.shapes, false)
                .with_context(|| format!("unsupported projected field .{key} : {ty}"))?;
            None
        };
        // The callback now receives the field itself. Replace only the proven
        // projection nodes by a lookup of its original parameter, not a new
        // capture for each occurrence or a lookup of the outer list slot.
        for usage in uses {
            self.slots.insert(usage, binder.id as usize);
        }
        let slot = self.captures.len();
        let ty = match (list, ty) {
            (true, T::App(..)) => format!("List ({ty})"),
            (true, _) => format!("List {ty}"),
            _ => ty.to_string(),
        };
        self.captures.push(closure::Capture {
            term,
            projection: Some(Projection {
                binder,
                field,
                list,
            }),
            reader,
            ty: format!("{ty} via .{key}"),
        });
        Ok(slot)
    }
}
