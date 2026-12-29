//! Lexical closure conversion for deferred data jobs. Index the admitted trees,
//! not evaluator closures: their environments can contain unrelated producers.
use super::*;
use reference::Reader;
use std::rc::Rc;

#[derive(Clone, Copy)]
pub(super) enum Origin<'p> {
    Data(&'p T),
    Let(Binder, &'p T),
}

#[derive(Clone)]
pub(super) struct Scope<'p> {
    locals: BTreeMap<Id, Origin<'p>>,
    pub(super) readers: Rc<provenance::Readers<'p>>,
}

impl<'p> Scope<'p> {
    pub(super) fn get(&self, id: &Id) -> Option<&Origin<'p>> {
        self.locals.get(id)
    }
}

// Ids are lexical, not globally unique. Key scopes by the exact call site in
// the immutable Verified tree. Addresses never participate in emission order.
#[derive(Default)]
pub(in super::super) struct Origins<'p> {
    scopes: BTreeMap<*const T, Scope<'p>>,
    readers: Option<Rc<provenance::Readers<'p>>>,
}

impl<'p> Origins<'p> {
    pub(super) fn scope(&mut self, program: &'p Verified, job: &'p T) -> Option<&Scope<'p>> {
        let key = std::ptr::from_ref(job);
        if !self.scopes.contains_key(&key) {
            // Index only the owning definition, on demand. Wrapper calls can
            // contain a job before any direct persistence call mentions it.
            let (name, body) = program
                .ordered_definitions()
                .find(|(_, body)| body.any(&|term| std::ptr::eq(term, job)))?;
            let readers = self
                .readers
                .get_or_insert_with(|| Rc::new(provenance::Readers::new(program)))
                .clone();
            self.visit(
                body,
                program.definition_types().get(name),
                &mut Scope {
                    locals: BTreeMap::new(),
                    readers,
                },
            );
        }
        self.scopes.get(&key)
    }

    fn visit(&mut self, t: &'p T, ty: Option<&'p T>, scope: &mut Scope<'p>) {
        self.scopes.insert(t, scope.clone());
        match t {
            T::Ann(value, ty) => self.visit(value, Some(ty), scope),
            T::Pi(..) => (),
            T::Lam(b, _, body) => {
                if let Some(T::Pi(_, _, _, domain, range)) = ty {
                    scope.locals.insert(b.id, Origin::Data(domain));
                    self.visit(body, Some(range), scope);
                    scope.locals.remove(&b.id);
                } else {
                    self.visit(body, None, scope);
                }
            }
            T::App(f, xs)
                if let T::Lam(b, _, body) = &**f
                    && let [rhs] = &xs[..] =>
            {
                self.visit(rhs, None, scope);
                scope.locals.insert(b.id, Origin::Let(*b, rhs));
                self.visit(body, ty, scope);
                scope.locals.remove(&b.id);
            }
            _ => match t.named() {
                // The input type of k is a replayed argument of bind. Never
                // guess a type from the local name or a diagnostic string.
                ("monadBind", [_, _, a, _, m, T::Lam(b, _, body)])
                | ("bind" | "Std.Build.bind", [a, _, m, T::Lam(b, _, body)]) => {
                    self.visit(m, None, scope);
                    scope.locals.insert(b.id, Origin::Data(a));
                    self.visit(body, None, scope);
                    scope.locals.remove(&b.id);
                }
                _ => t.children(|x| self.visit(x, None, scope)),
            },
        }
    }
}

pub(super) struct Capture<'p> {
    pub(super) term: &'p T,
    pub(super) projection: Option<projection::Projection<'p>>,
    pub(super) reader: Option<Reader<'p>>,
    // Keep the checked type for inspection before lowering Ref to Store.
    pub(super) ty: String,
}

#[derive(Default)]
pub(super) struct Plan<'p> {
    pub(super) shapes: Vec<u8>,
    pub(super) captures: Vec<Capture<'p>>,
    pub(super) slots: BTreeMap<*const T, usize>,
    data: BTreeMap<Id, usize>,
    lets: Vec<(Binder, &'p T)>,
    lifted: BTreeSet<Id>,
    bound: BTreeSet<Id>,
    binders: BTreeSet<Id>,
}

impl<'p> Plan<'p> {
    pub(super) fn argument(
        &mut self,
        t: &'p T,
        ty: &'p T,
        record: bool,
        scope: &Scope<'p>,
    ) -> Result<usize> {
        if let T::Local(id, _) = t
            && let Some(&slot) = self.data.get(id)
        {
            return Ok(slot);
        }
        let reader = match ty.named() {
            ("Std.Interface.Saved", [_, _]) => Some(
                Reader::saved(ty, false)
                    .with_context(|| format!("cannot recover a closed format for {ty}"))?,
            ),
            ("List", [element]) if matches!(element.named(), ("Std.Interface.Saved", [_, _])) => {
                Some(
                    Reader::saved(element, true)
                        .with_context(|| format!("cannot recover a closed format for {ty}"))?,
                )
            }
            ("Ref", [_]) | ("Std.Object.StoreRef", []) if scope.readers.is_selection(t) => {
                Some(Reader::artifact())
            }
            ("Ref", [_]) => Some(
                Reader::infer(t, false, scope)
                    .with_context(|| format!("cannot recover a closed reader for {ty}"))?,
            ),
            ("List", [element]) if matches!(element.named(), ("Ref", [_])) => Some(
                Reader::infer(t, true, scope)
                    .with_context(|| format!("cannot recover a uniform closed reader for {ty}"))?,
            ),
            _ => None,
        };
        if let Some(reader) = &reader {
            self.shapes.extend_from_slice(reader.layout());
        } else {
            if matches!(ty, T::Pi(..)) {
                bail!("cannot capture a runtime function");
            }
            shape(ty, &mut self.shapes, record)
                .with_context(|| format!("unsupported capture type: {ty}"))?;
        }
        let slot = self.captures.len();
        self.captures.push(Capture {
            term: t,
            projection: None,
            reader,
            ty: ty.to_string(),
        });
        if let T::Local(id, _) = t {
            self.data.insert(*id, slot);
        }
        Ok(slot)
    }

    // Move only reachable lexical definitions, in dependency order. A let
    // outside this residual root has already been captured by the evaluator;
    // its original dependencies need not be available here.
    fn visit(
        &mut self,
        machine: &Machine<'p>,
        t: &'p T,
        root: &T,
        scope: &Scope<'p>,
    ) -> Result<()> {
        if self.slots.contains_key(&std::ptr::from_ref(t)) {
            return Ok(());
        }
        match t {
            T::Lam(b, _, body) => {
                self.binders.insert(b.id);
                self.bound.insert(b.id);
                self.visit(machine, body, root, scope)?;
                self.bound.remove(&b.id);
            }
            T::Local(id, _) if !self.bound.contains(id) => match *scope
                .get(id)
                .with_context(|| format!("unknown lexical origin for {t}"))?
            {
                Origin::Data(ty) => {
                    let slot = self.argument(t, ty, false, scope)?;
                    self.slots.insert(t, slot);
                }
                Origin::Let(b, rhs) if self.lifted.insert(*id) => {
                    if !root.any(&|x| std::ptr::eq(x, rhs)) {
                        bail!("binding {t} is outside the deferred continuation");
                    }
                    self.binders.insert(*id);
                    let bound = std::mem::take(&mut self.bound);
                    self.visit(machine, rhs, root, scope)?;
                    self.bound = bound;
                    self.lets.push((b, rhs));
                }
                Origin::Let(..) => (),
            },
            _ => {
                let mut ok = Ok(());
                runtime_children(machine, t, |x| {
                    if ok.is_ok() {
                        ok = self.visit(machine, x, root, scope);
                    }
                });
                ok?;
            }
        }
        Ok(())
    }

    pub(super) fn close(
        &mut self,
        machine: &Machine<'p>,
        job: &'p T,
        root: &T,
        scope: &Scope<'p>,
    ) -> Result<()> {
        self.project_traversal(job, scope)?;
        // A direct first read is unconditionally required. Select its external
        // Store in discovery. Do not hoist selections out of branches, other
        // lambdas or later reads that might depend on a worker-local result.
        if let Some(source) = external_input(job, scope) {
            static STORE: std::sync::LazyLock<T> =
                std::sync::LazyLock::new(|| T::Const("Store".into()));
            let slot = self.argument(source, &STORE, false, scope)?;
            self.slots.insert(source, slot);
        }
        self.visit(machine, job, root, scope)?;
        // The worker ABI puts its captures in consecutive environment slots.
        // Reject overlap rather than letting a lambda shadow a capture.
        if self
            .binders
            .iter()
            .any(|&id| (id as usize) < self.captures.len())
        {
            bail!("a local binder overlaps a worker capture slot");
        }
        Ok(())
    }

    pub(super) fn compile(&mut self, child: &mut Compiler<'_, 'p>, job: &'p T) -> Result<Expr> {
        child.slots = std::mem::take(&mut self.slots);
        let mut code = child.term(job)?;
        // Recreate semicolon bindings as lazy lambda applications. In
        // particular, repeated calls share a single captured local function.
        for &(binder, value) in self.lets.iter().rev() {
            let id = child.functions.len();
            child.functions.push(code);
            let f = lambda(current(), binder, Word(id as u64));
            code = call!(Apply, f, call!(Delay, current(), child.function(value)?));
        }
        child.slots.clear();
        Ok(code)
    }
}

pub(super) fn local_function<'p>(scope: &Scope<'p>, head: &T) -> Option<(&'p T, &'p T)> {
    let T::Local(id, _) = head else { return None };
    let Origin::Let(_, T::Ann(body, ty)) = *scope.get(id)? else {
        return None;
    };
    matches!(**body, T::Lam(..)).then_some((ty, body))
}

// The head of a fully applied local worker can refer to an external Store,
// or compute a Store from its parameters. Only the former can be captured.
fn external_input<'p>(job: &'p T, scope: &Scope<'p>) -> Option<&'p T> {
    let mut body = job;
    if let T::Local(id, _) = job
        && let Origin::Let(_, rhs) = *scope.get(id)?
    {
        body = rhs;
    }
    let mut params = BTreeSet::new();
    loop {
        match body {
            T::Ann(value, _) => body = value,
            T::Lam(b, _, next) => {
                params.insert(b.id);
                body = next;
            }
            _ => break,
        }
    }
    let source = first_input(body)?;
    if source.any(&|x| matches!(x, T::Local(id, _) if params.contains(id))) {
        return None;
    }
    Some(source)
}

fn first_input(job: &T) -> Option<&T> {
    match job.named() {
        ("readText" | "readBytes", [source])
            if matches!(source, T::Local(..))
                || matches!(
                    source.named(),
                    ("output" | "refStore", [_, _]) | ("#product.first", [_, _, _, _])
                ) =>
        {
            Some(source)
        }
        ("Std.Build.map", [_, _, _, m]) | ("bind" | "Std.Build.bind", [_, _, m, _]) => {
            first_input(m)
        }
        ("monadBind", [T::Const(m), T::Const(d), _, _, input, _])
            if m == "Build" && d == "buildMonad" =>
        {
            first_input(input)
        }
        _ => None,
    }
}
