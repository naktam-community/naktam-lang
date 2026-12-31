//! Closure conversion for the general builder. Code generation is pure: it
//! visits replayed code and captured values, never concrete paths or files.
//! Checked terms become closed functions over explicit environments.
use super::*;
use naktam_native::continuation::{Expr, Expr::Word, Helper, HostTag, Program};
use std::collections::BTreeSet;

macro_rules! call {
    ($op:ident $(,$x:expr)* $(,)?) => {Expr::Call(Helper::$op,vec![$($x),*])};
}
mod commands;
mod identity;
mod infer;
mod lexical;

// Preserve arity without compiling thunks the runtime always discards.
// Only inspect direct heads and installed bindings, never force an alias.
// Hidden arguments (including product labels) are not erased by default.
fn runtime_args<'a, 'p: 'a>(
    machine: &'a Machine<'p>,
    head: &'p T,
    args: &'p [T],
) -> impl Iterator<Item = Option<&'p T>> + 'a {
    let binding = match head {
        T::Const(name) => machine.globals.get(name).map(Arc::as_ref),
        _ => None,
    };
    args.iter().enumerate().map(move |(i, arg)| match binding {
        Some(Transport(n)) if i < *n => None,
        Some(Host(_, slots, _)) if slots.get(i) == Some(&false) => None,
        None if matches!(head, T::Const(k) if product::slot(k, i) == product::Slot::Index) => None,
        _ => Some(arg),
    })
}

// Both native environments and inferred worker slots must follow the same
// operands as code generation. Type checking still sees the complete term.
fn runtime_children<'p>(machine: &Machine<'p>, t: &'p T, mut visit: impl FnMut(&'p T)) {
    match t {
        T::App(head, args) => {
            visit(head);
            runtime_args(machine, head, args).flatten().for_each(visit);
        }
        T::Ann(x, _) => visit(x),
        T::Pi(..) => (),
        _ => t.children(visit),
    }
}

fn literal(x: &str) -> Expr {
    Expr::Data(x.as_bytes().to_vec())
}
fn mask(xs: &[bool]) -> Expr {
    Expr::Data(xs.iter().map(|&x| u8::from(x)).collect())
}
fn current() -> Expr {
    call!(Environment, Expr::Env)
}
fn lambda(env: Expr, b: Binder, body: Expr) -> Expr {
    let mask = (0..8).fold(0u64, |m, i| m | ((b.discards(i) as u64) << i));
    call!(Lambda, env, Word(b.id.into()), Word(mask), body)
}

/// Diagnostics for a compiled site, not an enumeration of runtime instances.
/// These stay outside Program, the image cache key and the store recipe.
#[derive(Debug)]
pub struct PersistenceSite {
    pub job: String,
    pub result: String,
    pub execution: PersistenceExecution,
}

#[derive(Debug)]
pub enum PersistenceExecution {
    Worker {
        slot: usize,
        explicit: bool,
        captures: Vec<String>,
        restores_reader: bool,
    },
    Writer,
    Checked(String),
}

impl PersistenceSite {
    fn new(job: &T, result: impl ToString, execution: PersistenceExecution) -> Self {
        let job = match job.split().0 {
            T::Const(n) if n == "monadPure" || n == "Std.Build.pure" => "pure".into(),
            T::Const(n) if n == "monadBind" || n == "bind" => "inline build".into(),
            head @ (T::Local(..) | T::Const(_)) => head.to_string(),
            _ => "inline build".into(),
        };
        Self {
            job,
            result: result.to_string(),
            execution,
        }
    }
}

#[derive(Debug)]
pub struct Native {
    program: Program,
    workers: Vec<Program>,
    pub captures: Vec<Export>,
    pub generator: bool,
    pub persistence_sites: Vec<PersistenceSite>,
}

impl Native {
    /// Closed code and ordered child programs, without compiling an image or
    /// including diagnostic site names. Artifact captures are separate edges.
    pub fn code(&self) -> impl Serialize + '_ {
        (&self.program, &self.workers)
    }

    pub fn worker_images(&self) -> impl Iterator<Item = Result<Vec<u8>>> + '_ {
        self.workers
            .iter()
            .map(|worker| worker.image(include_bytes!(concat!(env!("OUT_DIR"), "/runtime"))))
    }
    pub fn payload_writer() -> &'static [u8] {
        include_bytes!(concat!(env!("OUT_DIR"), "/writer"))
    }

    pub fn image(&self) -> Result<Vec<u8>> {
        self.program
            .image(include_bytes!(concat!(env!("OUT_DIR"), "/runtime")))
    }
}
struct Compiler<'a, 'p> {
    machine: &'a Machine<'p>,
    scope: Option<usize>,
    functions: Vec<Expr>,
    arguments: Vec<ContextText>,
    rpc: bool,
    selects: bool,
    uses_workspace: bool,
    uses_recipe: bool,
    workers: Option<Vec<Program>>,
    worker_body: bool,
    persistence_sites: Vec<PersistenceSite>,
    // Only the generator needs lexical origins. Only its child uses slots.
    origins: infer::Origins<'p>,
    root: Option<&'p T>,
    leaves: lexical::Leaves<'p>,
    leaf_globals: BTreeMap<usize, usize>,
    missed_selections: Vec<Export>,
    later_selections: Vec<Export>,
    slots: BTreeMap<*const T, usize>,
    globals: BTreeMap<String, usize>,
    // Keep projected thunks alive while their addresses identify shared globals.
    shared: BTreeMap<*const RwLock<Suspension<'p>>, (usize, Arc<RwLock<Suspension<'p>>>)>,
    captures: Vec<Export>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Product {
    Exports,
    Text,
    Bytes,
    Workspace(usize),
}

fn compiler<'a, 'p>(m: &'a Machine<'p>, product: Product) -> Compiler<'a, 'p> {
    Compiler {
        machine: m,
        workers: (product == Product::Exports).then(Vec::new),
        worker_body: false,
        persistence_sites: Vec::new(),
        origins: infer::Origins::default(),
        root: None,
        leaves: BTreeMap::new(),
        leaf_globals: BTreeMap::new(),
        missed_selections: vec![],
        later_selections: vec![],
        slots: BTreeMap::new(),
        scope: if let Product::Workspace(i) = product {
            Some(i)
        } else {
            None
        },
        functions: vec![Word(0)],
        arguments: vec![],
        rpc: product == Product::Exports,
        selects: false,
        uses_workspace: false,
        uses_recipe: false,
        globals: BTreeMap::new(),
        shared: BTreeMap::new(),
        captures: vec![],
    }
}

pub(super) fn generate<'p>(
    m: &Machine<'p>,
    c: &Computation<'p>,
    product: Product,
) -> Result<Derivation> {
    let mut first = compiler(m, product);
    let commands = match product {
        Product::Workspace(id) => first.commands(id, c)?,
        _ => None,
    };
    if commands.is_none() {
        first.functions[0] = first.job(c)?;
    }
    // A later capture (e.g. the other arm of `independent`) can supply an
    // earlier selection. Only then redo closure conversion with those exact
    // identities available from the start. Allocate slots in use order as
    // usual; never carry over the first pass's producer slots or worker ABI.
    let mut compiler = if first
        .missed_selections
        .iter()
        .any(|r| first.captures.contains(r))
    {
        let mut second = compiler(m, product);
        second.later_selections = std::mem::take(&mut first.captures);
        drop(first);
        second.functions[0] = second.job(c)?;
        second
    } else {
        first
    };
    if compiler.selects
        && compiler
            .captures
            .iter()
            .any(|r| matches!(r, Export::Drv(_)))
    {
        compiler.rpc = true;
    }
    let deferred = if product == Product::Exports {
        compiler.defer_selections(c)
    } else {
        BTreeMap::new()
    };
    let program = if let Some((program, argv)) = commands {
        compiler.arguments = argv;
        program
    } else {
        let arity = (compiler.captures.len() + compiler.arguments.len()) as u64;
        identity::program(
            (arity << 8)
                | match product {
                    Product::Exports => 0,
                    Product::Text => 1,
                    Product::Bytes => 2,
                    Product::Workspace(_) => 3,
                },
            compiler.functions,
            0,
        )
    };
    let args = compiler
        .captures
        .iter()
        .enumerate()
        .map(|(slot, r)| {
            vec![match r {
                Export::Store(k) => Part::Store(k.clone()),
                Export::Selected { drv, name } if name == "out" => Part::Output(drv.clone()),
                Export::Selected { drv, name } => Part::Named {
                    drv: drv.clone(),
                    name: name.clone(),
                },
                Export::Drv(Ref::Input(input)) if let Some(name) = deferred.get(&(slot as u64)) => {
                    Part::Deferred {
                        input: input.clone(),
                        name: name.clone(),
                    }
                }
                Export::Drv(drv) => Part::Producer(drv.clone()),
            }]
        })
        .chain(compiler.arguments)
        .collect();
    let (name, persistence) = match product {
        Product::Workspace(_) => ("workspace", None),
        Product::Exports => ("naktam-exports", None),
        Product::Text => ("naktam-text-v1", Some("Text/utf8-v1")),
        Product::Bytes => ("naktam-bytes-v1", Some("Bytes/raw-v1")),
    };
    Ok(Derivation {
        workspace: None,
        published: None,
        native: Some(Native {
            program,
            workers: compiler.workers.unwrap_or_default(),
            persistence_sites: compiler.persistence_sites,
            captures: compiler.captures,
            generator: compiler.rpc,
        }),
        image: None,
        name: name.into(),
        outputs: vec!["out".into()],
        system: "x86_64-linux".into(),
        builder: vec![Part::Literal("<native>".into())],
        args,
        env: BTreeMap::new(),
        sha256: None,
        persistence,
    })
}

impl<'a, 'p> Compiler<'a, 'p> {
    fn worker_compiler(&self) -> Compiler<'a, 'p> {
        let mut child = compiler(self.machine, Product::Bytes);
        child.worker_body = true;
        child
    }
    // Capture already described computations as producers, not requests to
    // realize every possible result. Keep the initial read frontier eager.
    fn defer_selections(&mut self, c: &Computation<'p>) -> BTreeMap<u64, String> {
        let mut selections = BTreeMap::new();
        let Some(frontier) = c.frontier() else {
            return selections;
        };
        let reads = frontier.inputs();
        for (slot, capture) in self.captures.iter_mut().enumerate() {
            if reads.contains(&&*capture) {
                continue;
            }
            let Export::Selected { drv, name } = capture else {
                continue;
            };
            match drv {
                Ref::Node(i) => {
                    // A replaying workspace still needs local data producers
                    // up front. Only imported selections have a fallback slot.
                    let node = &self.machine.nodes[*i];
                    if self.uses_workspace
                        || node.persistence.is_none()
                        || node.native.as_ref().is_some_and(|n| n.generator)
                    {
                        continue;
                    }
                }
                // Recipes and process workers can render a selection without opening it.
                // Preserve the import's exact output; don't widen it to a raw Drv.
                Ref::Input(k) => {
                    let pin = self.machine.verified.and_then(|p| p.stores().get(k));
                    if !(self.uses_recipe || self.uses_workspace)
                        || !matches!(pin, Some(StoreInput::Selected(key)) if key == name)
                    {
                        continue;
                    }
                }
            }
            selections.insert(slot as u64, name.clone());
            *capture = Export::Drv(drv.clone());
        }
        if selections.is_empty() {
            return selections;
        }
        // Restore the original selected Store at each use of its argv slot.
        let mut pending: Vec<_> = self.functions.iter_mut().collect();
        while let Some(expr) = pending.pop() {
            if let Expr::Call(Helper::Capture, args) = expr {
                if let [Word(slot)] = args.as_slice()
                    && let Some(name) = selections.get(slot)
                {
                    let drv = call!(Capture, Word(*slot));
                    let args = call!(
                        Push,
                        call!(Push, call!(Vector), drv),
                        call!(Text, literal(name))
                    );
                    *expr = call!(Host, Word(HostTag::Output as u64), mask(&[]), args);
                }
            } else if let Expr::Call(_, args) = expr {
                pending.extend(args);
            }
        }
        selections
    }
    fn capture_slot(&mut self, r: Export) -> usize {
        self.captures
            .iter()
            .position(|x| x == &r)
            .unwrap_or_else(|| {
                self.captures.push(r);
                self.captures.len() - 1
            })
    }
    fn object(&mut self, r: Export) -> Expr {
        let slot = self.capture_slot(r);
        call!(Capture, Word(slot as u64))
    }
    fn job(&mut self, c: &Computation<'p>) -> Result<Expr> {
        use Computation::*;
        Ok(match c {
            Local(i, args) => self.local(*i, args)?,
            Sequence(ops, tail) => {
                // Reserve capture slots before assigning contextual argv slots.
                let tail = self.job(tail)?;
                let mut prefix = call!(Vector);
                for args in ops {
                    let [op, Seq(xs), Seq(vars), Seq(bytes)] = args.as_slice() else {
                        bail!("invalid local effect")
                    };
                    let start = self.captures.len() + self.arguments.len();
                    for x in xs.iter().chain(vars.iter()) {
                        self.arguments.push(x.text()?.clone());
                    }
                    let counts = u64::from(u32::try_from(xs.len())?)
                        | (u64::from(u32::try_from(vars.len())?) << 32);
                    let bytes = bytes
                        .iter()
                        .map(|x| match x {
                            Nat(n) => Ok(u8::try_from(n)?),
                            _ => bail!("invalid workspace byte"),
                        })
                        .collect::<Result<_>>()?;
                    let op = call!(
                        Effect,
                        literal(&op.plain()?),
                        Word(start as u64),
                        Word(counts),
                        Expr::Data(bytes)
                    );
                    prefix = call!(Push, prefix, op);
                }
                call!(Series, prefix, tail)
            }
            Pure(x) => call!(Pure, self.value(x)?),
            Failed(s) => call!(Failed, literal(s)),
            ReadText(r) | ReadBytes(r) => call!(
                Read,
                self.object(r.clone()),
                Word(matches!(c, ReadBytes(_)) as u64)
            ),
            ReadMember(root, parts) => {
                let mut names = call!(Vector);
                for part in parts {
                    names = call!(Push, names, call!(Text, literal(part)));
                }
                call!(ReadMember, self.object(root.clone()), call!(List, names))
            }
            Bind(a, b) => call!(Bind, self.job(a)?, self.value(b)?),
            Both(a, b) => call!(Both, self.job(a)?, self.job(b)?),
        })
    }
    fn local(&mut self, id: usize, args: &[Value<'p>]) -> Result<Expr> {
        ensure!(
            self.scope == Some(id),
            "expired or foreign workspace handle; publish local state first"
        );
        Ok(call!(Local, self.values(args)?))
    }
    fn global(&mut self, name: &str) -> Result<Expr> {
        if let Some(&id) = self.globals.get(name) {
            return Ok(call!(Global, Word(id as u64)));
        }
        if let Some(v) = self.machine.globals.get(name) {
            let id = self.functions.len();
            self.globals.insert(name.into(), id);
            self.functions.push(Word(0));
            // Discovery may already have forced a shared global (e.g. by
            // decoding a persisted index). Compile the original suspension
            // in an isolated worker, independent of that evaluation history.
            // Host operations and replay-authorized specializations are not
            // Deferred and keep their existing implementations.
            let x = if self.worker_body
                && matches!(v.as_ref(), Deferred(_))
                && let Some(body) = self
                    .machine
                    .verified
                    .and_then(|p| p.definitions().get(name))
            {
                let code = self.root_function(body, BTreeMap::new())?;
                let init = self.functions.len();
                self.functions.push(call!(Delay, call!(Environment), code));
                call!(Global, Word(init as u64))
            } else {
                self.value(v)?
            };
            self.functions[id] = x;
            return Ok(call!(Global, Word(id as u64)));
        }
        Ok(if name == compact::ZERO {
            call!(Number, literal("0"))
        } else if let Some(slots) = self.machine.layouts.get(name) {
            call!(Constructor, literal(name), mask(slots), call!(Vector))
        } else {
            call!(Unit)
        })
    }
    // Evaluated closures and pending globals have separate captured environments.
    fn root_function(&mut self, t: &'p T, leaves: lexical::Leaves<'p>) -> Result<Expr> {
        let outer = self.root.replace(t);
        let previous = std::mem::replace(&mut self.leaves, leaves);
        let result = self.function(t);
        self.leaves = previous;
        self.root = outer;
        result
    }
    fn function(&mut self, t: &'p T) -> Result<Expr> {
        let body = self.term(t)?;
        let id = self.functions.len();
        self.functions.push(body);
        Ok(Word(id as u64))
    }
    // Only the checked private adapter is specialized. A worker receives
    // data, never a closure environment or the generator's argument vector.
    fn worker(&mut self, args: &'p [T]) -> Result<Option<Expr>> {
        let [a, wire, function, labels, inputs] = args else {
            return Ok(None);
        };
        if self.workers.is_none() {
            return Ok(None);
        }
        let site = |execution| {
            let result = T::App(Box::new(T::Const("Ref".into())), vec![a.clone()].into());
            PersistenceSite::new(function, &result, execution)
        };
        // Conservative: closed global functions (or their partial applications).
        // Captured locals, nested graph effects and external references use
        // the ordinary checked definition instead.
        if [wire, function]
            .iter()
            .any(|t| t.any(&|x| matches!(x, T::Local(..))))
        {
            self.persistence_sites
                .push(site(PersistenceExecution::Checked(
                    "explicit worker function or codec refers to a local binding".into(),
                )));
            return Ok(None);
        }
        let mut child = self.worker_compiler();
        let f = call!(Apply, child.global("#worker.encodeWorker")?, call!(Unit));
        let f = call!(Apply, f, child.term(wire)?);
        let f = call!(Apply, f, child.term(function)?);
        if let Err(reason) = child.check_isolation() {
            self.persistence_sites
                .push(site(PersistenceExecution::Checked(reason.to_string())));
            return Ok(None);
        }
        child.functions[0] = f;
        let workers = self.workers.as_mut().unwrap();
        let slot = workers.len();
        workers.push(identity::program(4, child.functions, 0));
        self.persistence_sites
            .push(site(PersistenceExecution::Worker {
                slot,
                explicit: true,
                captures: vec!["List Text".into(), "List Store".into()],
                restores_reader: false,
            }));
        let job = call!(
            Worker,
            Word(slot as u64),
            call!(Delay, current(), self.function(labels)?),
            call!(Delay, current(), self.function(inputs)?)
        );
        let wrap = call!(Apply, self.global("#worker.workerResult")?, call!(Unit));
        let wrap = call!(Apply, wrap, call!(Delay, current(), self.function(wire)?));
        Ok(Some(call!(Apply, wrap, job)))
    }
    fn check_isolation(&self) -> Result<()> {
        ensure!(
            !self.rpc,
            "computation requires graph operations during realization"
        );
        ensure!(
            self.captures.is_empty(),
            "computation captures an implicit artifact"
        );
        Ok(())
    }
    // A use may be inside a loop. Read the argument and restore its
    // selection once, just as for a shared suspended binding.
    fn shared_leaf(&mut self, leaf: Export) -> Expr {
        let slot = self.capture_slot(leaf);
        let id = self.leaf_globals.entry(slot).or_insert_with(|| {
            let id = self.functions.len();
            self.functions.push(call!(Capture, Word(slot as u64)));
            id
        });
        call!(Global, Word(*id as u64))
    }
    fn term(&mut self, t: &'p T) -> Result<Expr> {
        if let Some(&slot) = self.slots.get(&std::ptr::from_ref(t)) {
            return Ok(call!(Lookup, Expr::Env, Word(slot as u64)));
        }
        if let Some(leaf) = self.leaves.get(&std::ptr::from_ref(t)).cloned() {
            return Ok(match leaf {
                lexical::Leaf::Projected(value) => self.value(&value)?,
                lexical::Leaf::Artifact(r) => self.shared_leaf(r),
                lexical::Leaf::SelectedRef(r) => call!(
                    Apply,
                    self.global("Std.Object.artifactRef")?,
                    self.shared_leaf(r)
                ),
                lexical::Leaf::ProbeMap(None) => call!(EmptyMap),
                lexical::Leaf::ProbeMap(Some((key, r))) => {
                    call!(
                        MapInsert,
                        call!(EmptyMap),
                        literal(&key),
                        self.shared_leaf(r)
                    )
                }
            });
        }
        Ok(match t {
            T::Meta(n) | T::Certificate(n) | T::Case(n, _) => match *n {},
            T::Local(i, _) => call!(Lookup, Expr::Env, Word((*i).into())),
            T::Const(n) => self.global(n)?,
            T::Ann(x, _) => self.term(x)?,
            T::Lam(b, _, body) => lambda(current(), *b, self.function(body)?),
            T::App(f, xs) => {
                if let Some((root, parts)) = workspace::member_read(t) {
                    return Ok(call!(ReadMember, self.term(root)?, self.term(parts)?));
                }
                if matches!(f.as_ref(), T::Const(n) if n == "Std.Persist.persist" || n == "Std.Interface.persist")
                    && let T::Const(name) = f.as_ref()
                    && let Some(worker) =
                        self.inferred_worker(name, &xs.iter().collect::<Vec<_>>(), &[])?
                {
                    return Ok(worker);
                }
                if let Some(worker) = self.forwarding_worker(t)? {
                    return Ok(worker);
                }
                if matches!(f.as_ref(), T::Const(n) if n == "#worker.compute")
                    && let Some(worker) = self.worker(xs)?
                {
                    return Ok(worker);
                }
                let mut applied = self.term(f)?;
                for arg in runtime_args(self.machine, f, xs) {
                    let value = match arg {
                        Some(x) => call!(Delay, current(), self.function(x)?),
                        None => call!(Unit),
                    };
                    applied = call!(Apply, applied, value);
                }
                applied
            }
            T::Nat(n) => call!(Number, literal(&n.to_string())),
            T::Text(x) => call!(Text, literal(x)),
            T::List(xs) => {
                let mut v = call!(Vector);
                for x in xs {
                    v = call!(Push, v, self.term(x)?);
                }
                call!(List, v)
            }
            T::Pi(..) => call!(Unit),
        })
    }
    fn values<'v>(&mut self, xs: impl IntoIterator<Item = &'v Value<'p>>) -> Result<Expr>
    where
        'p: 'v,
    {
        let mut v = call!(Vector);
        for x in xs {
            v = call!(Push, v, self.value(x)?);
        }
        Ok(v)
    }
    fn value(&mut self, v: &Value<'p>) -> Result<Expr> {
        Ok(match v {
            Deferred(cell) => {
                let key = Arc::as_ptr(cell);
                if let Some(&(id, _)) = self.shared.get(&key) {
                    return Ok(call!(Global, Word(id as u64)));
                }
                let init = match &*cell.try_read().ok().context("recursive native capture")? {
                    Suspension::Ready(v) => self.value(v)?,
                    Suspension::Pending(e, t, _) => {
                        let (env, body) = self.close(e, t)?;
                        call!(Delay, env, body)
                    }
                };
                let id = self.functions.len();
                self.functions.push(init);
                self.shared.insert(key, (id, cell.clone()));
                call!(Global, Word(id as u64))
            }
            Nat(n) => call!(Number, literal(&n.to_string())),
            Str(parts) => {
                let mut s = call!(Vector);
                for p in parts.iter() {
                    let x = match p {
                        Part::Literal(s) => call!(Text, literal(s)),
                        Part::Output(drv) => call!(
                            Render,
                            self.object(Export::Selected {
                                drv: drv.clone(),
                                name: "out".into()
                            })
                        ),
                        Part::Named { drv, name } => call!(
                            Render,
                            self.object(Export::Selected {
                                drv: drv.clone(),
                                name: name.clone()
                            })
                        ),
                        Part::Store(k) => call!(Render, self.object(Export::Store(k.clone()))),
                        Part::Producer(_) | Part::Deferred { .. } => {
                            bail!("cannot interpolate a producer")
                        }
                    };
                    s = call!(Push, s, x);
                }
                call!(Concat, s)
            }
            Seq(xs) => call!(List, self.values(xs.iter())?),
            KnownMap(fs) => {
                let mut r = call!(EmptyMap);
                for (k, x) in fs.iter() {
                    r = call!(MapInsert, r, literal(k), self.value(x)?);
                }
                r
            }
            Closure(e, b, t) | Discard(e, b, t) => {
                let (env, body) = self.close(e, t)?;
                lambda(env, *b, body)
            }
            Implicit(x) => call!(Hidden, self.value(x)?),
            Ctor(k, _, args) => call!(
                Constructor,
                literal(k),
                mask(&self.machine.layouts[k]),
                self.values(args.iter())?
            ),
            Handler(i, args) => self.local(*i, args)?,
            Host(op, slots, args) => {
                self.uses_workspace |= matches!(op, HostOp::Workspace);
                self.uses_recipe |= matches!(op, HostOp::Node);
                self.selects |= matches!(op, HostOp::Output);
                self.rpc |= matches!(
                    op,
                    HostOp::PersistText | HostOp::PersistBytes | HostOp::Node | HostOp::Workspace
                );
                let tag = match op {
                    HostOp::Pure => HostTag::Pure,
                    HostOp::Bind => HostTag::Bind,
                    HostOp::FailBuild => HostTag::FailBuild,
                    HostOp::ReadText => HostTag::ReadText,
                    HostOp::ReadBytes => HostTag::ReadBytes,
                    HostOp::PersistText => HostTag::PersistText,
                    HostOp::PersistBytes => HostTag::PersistBytes,
                    HostOp::Independent => HostTag::Independent,
                    HostOp::Workspace => HostTag::Workspace,
                    HostOp::Utf8Bytes => HostTag::Utf8Bytes,
                    HostOp::DecodeUtf8 => HostTag::DecodeUtf8,
                    HostOp::Concat => HostTag::Concat,
                    HostOp::HasPrefix => HostTag::HasPrefix,
                    HostOp::Node => HostTag::Node,
                    HostOp::Output => HostTag::Output,
                    HostOp::Render => HostTag::Render,
                    HostOp::Replace => HostTag::Replace,
                    HostOp::Probe => HostTag::Probe,
                    HostOp::Compile | HostOp::Chunks | HostOp::PublishImage => {
                        bail!("cannot stage a machine image from runtime data")
                    }
                };
                let mut values = self.values(args)?;
                if matches!(op, HostOp::Workspace) && args.is_empty() && self.workers.is_some() {
                    values = self.command_worker_args(values)?;
                }
                call!(Host, Word(tag as u64), mask(slots), values)
            }
            Integer(op, args) => {
                use compact::Integer::*;
                let tag = match op {
                    Add => 0,
                    Subtract => 1,
                    Multiply => 2,
                    Quotient => 3,
                };
                call!(Arithmetic, Word(tag), self.values(args)?)
            }
            Lists(op, args) => {
                use compact::ListOp::*;
                let (tag, p) = match op {
                    Pairs(p) => (0, p),
                    Lengths(p) => (1, p),
                };
                let bits = p.both_empty as u64
                    | ((p.left_empty as u64) << 1)
                    | ((p.right_empty as u64) << 2)
                    | ((p.mismatch as u64) << 3);
                call!(Comparison, Word(tag), Word(bits), self.values(args)?)
            }
            Eliminator(r, args) => {
                let mut layout = call!(
                    Layout,
                    Word((r.kind == Elimination::Rec) as u64),
                    Word(r.implicit as u64),
                    Word(r.scrutinee() as u64)
                );
                for (k, children) in &r.branches {
                    let children = children
                        .iter()
                        .flat_map(|&i| (i as u64).to_le_bytes())
                        .collect();
                    layout = call!(Branch, layout, literal(k), Expr::Data(children));
                }
                call!(Eliminate, layout, self.values(args)?)
            }
            Transport(n) => call!(Transport, Word(*n as u64)),
            Erased => call!(Unit),
            Object(r) => self.object(r.clone()),
            Build(c) => self.job(c)?,
            RuntimeText(_) | Image(..) => {
                bail!("unsupported staged capture in ordinary Build function")
            }
        })
    }
}
