mod branches;
mod build;
mod workspace;
use build::Computation;
pub use build::Frontier;
mod eliminate;
mod host;
mod native;
mod persist;
#[path = "residual/product.rs"]
mod product;
mod residual;
pub use native::executable;
pub use residual::{Native, PersistenceExecution, PersistenceSite};

use anyhow::{Context, Result, bail, ensure};
use naktam_core::{
    StoreInput, compact,
    term::{Binder, Code as T, Id},
};
use naktam_verify::{Elimination, HostOp, Recursor, Verified};
use num_bigint::BigUint;
use serde::Serialize;
use std::{
    borrow::Cow,
    collections::{BTreeMap, VecDeque},
    sync::{Arc, RwLock},
};

#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Ref {
    Input(String),
    Node(usize),
}
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Part {
    Literal(String),
    // Keep the original default-output encoding for graph clients.
    Output(Ref),
    Producer(Ref),
    Named { drv: Ref, name: String },
    // The generator receives the producer and this selection's metadata,
    // not the output's contents or access to other outputs.
    Deferred { input: String, name: String },
    Store(String),
}
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub enum Export {
    Store(String),
    Selected {
        drv: Ref,
        name: String,
    },
    #[serde(untagged)]
    Drv(Ref),
}

impl PartialEq<Ref> for Export {
    fn eq(&self, other: &Ref) -> bool {
        matches!(self, Self::Drv(d) if d == other)
    }
}

pub type ContextText = Vec<Part>;
#[derive(Debug, Serialize)]
pub struct Derivation {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub workspace: Option<workspace::Description>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub published: Option<native::Published>,
    #[serde(skip)]
    pub native: Option<Native>,
    #[serde(skip)]
    pub image: Option<Vec<u8>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub persistence: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sha256: Option<String>,
    pub name: String,
    pub outputs: Vec<String>,
    pub system: String,
    pub builder: ContextText,
    pub args: Vec<ContextText>,
    pub env: BTreeMap<String, ContextText>,
}
#[derive(Debug, Serialize)]
pub struct Graph {
    /// Source locations are optional diagnostics and never feed registration.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub bindings: BTreeMap<String, String>,
    /// Groups of producers at the same depth, populated from validated
    /// contextual edges. Not a claim about parallel filesystem operations.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub independent: Vec<Vec<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub generator: Option<Derivation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub deferred: Option<Frontier>,
    pub inputs: BTreeMap<String, Export>,
    pub nodes: Vec<Derivation>,
    pub outputs: BTreeMap<String, Export>,
}
type Locals<'p> = BTreeMap<Id, Arc<Value<'p>>>;
type Env<'p> = BTreeMap<String, Arc<Value<'p>>>;
// Only bindings (globals, lambda parameters and record fields) can be
// suspended. Evaluation and projection always return a forced value.
#[derive(Debug)]
enum Suspension<'p> {
    Pending(Arc<Locals<'p>>, &'p T, bool),
    Ready(Value<'p>),
}
#[derive(Clone, Debug)]
enum Value<'p> {
    Deferred(Arc<RwLock<Suspension<'p>>>),
    Nat(BigUint),
    Str(Arc<ContextText>),
    RuntimeText(Arc<Vec<persist::Chunk>>),
    Image(std::sync::Arc<Vec<u8>>, u32),
    Seq(Arc<VecDeque<Value<'p>>>),
    KnownMap(Arc<Env<'p>>),
    // Borrow immutable code from Verified; applying a closure must not copy its body.
    Closure(Arc<Locals<'p>>, Binder, &'p T),
    // A selected match arm discards its next parameter. Keep the distinction
    // across partial application without changing eager ordinary graph calls.
    Discard(Arc<Locals<'p>>, Binder, &'p T),
    Implicit(Box<Value<'p>>),
    // Copying a list of rows or binding a tree must not recursively clone
    // every product cell. Only partial application extends the field list.
    Ctor(String, usize, Arc<Vec<Value<'p>>>),
    // A partial host call borrows its remaining checked slots. Only explicit
    // operands enter the argument vector.
    Handler(usize, Vec<Value<'p>>),
    Host(HostOp, &'p [bool], Vec<Value<'p>>),
    Integer(compact::Integer, Vec<Value<'p>>),
    Lists(compact::ListOp, Vec<Value<'p>>),
    Eliminator(&'p Recursor, Vec<Value<'p>>),
    // Number of erased arguments before the payload (supports partial use).
    Transport(usize),
    Build(Arc<Computation<'p>>),
    Object(Export),
    Erased,
}
use Value::*;
impl<'p> Value<'p> {
    // Only recursors may skip an unused induction hypothesis. Ordinary
    // arguments retain their evaluation policy even for constant functions.
    fn discards_hypothesis(&self, position: u32) -> bool {
        matches!(self, Closure(_, binder, _) | Discard(_, binder, _) if binder.discards(position))
    }
    fn text(&self) -> Result<&ContextText> {
        match self {
            Str(t) => Ok(t),
            _ => bail!("expected Text"),
        }
    }
    fn plain(&self) -> Result<String> {
        Ok(self.plain_str()?.into_owned())
    }
    /// Convert the public typed reference constructors to the interchange
    /// object they identify. `ProductRef` publishes its producer; direct and
    /// selected references publish the exact artifact identity they carry.
    fn reference_object(&self) -> Option<Export> {
        let Ctor(tag, 0, args) = self else {
            return None;
        };
        let object = |value: &Value<'p>| match value {
            Object(export) => Some(export.clone()),
            Implicit(value) => match value.as_ref() {
                Object(export) => Some(export.clone()),
                _ => None,
            },
            _ => None,
        };
        match tag.as_str() {
            "ProductRef" => args
                .iter()
                .find_map(|arg| object(arg).filter(|export| matches!(export, Export::Drv(_)))),
            "ProvidedRef" | "TextRef" | "DataRef" => args
                .iter()
                .find_map(|arg| object(arg).filter(|export| !matches!(export, Export::Drv(_)))),
            _ => None,
        }
    }
    // Borrow literals for prefix tests. When flattening interpolations,
    // reject output references anywhere, even beyond the requested prefix.
    fn plain_str(&self) -> Result<Cow<'_, str>> {
        let parts = self.text()?;
        if let [Part::Literal(s)] = parts.as_slice() {
            return Ok(Cow::Borrowed(s));
        }
        let mut out = String::new();
        for part in parts {
            let Part::Literal(s) = part else {
                bail!("expected context-free text")
            };
            out += s
        }
        Ok(Cow::Owned(out))
    }
    // The first hidden parameter of each Cell is its actual label. Keep
    // the constructor spine for recursors; only consumers at the boundary
    // need a keyed view. In particular, never force or render a field here.
    fn row_fields(&self) -> Option<Env<'p>> {
        let Ctor(name, 0, args) = self else {
            return None;
        };
        if name != "#product.Wrap" {
            return None;
        }
        args.last()?.payload_fields()
    }
    fn payload_fields(&self) -> Option<Env<'p>> {
        let mut pending = vec![self];
        let mut fields = Env::new();
        while let Some(cell) = pending.pop() {
            let Ctor(name, 0, args) = cell else {
                return None;
            };
            match (name.as_str(), args.as_slice()) {
                ("#product.Nil", []) => (),
                ("#product.Join", [_, _, left, right]) => pending.extend([left, right]),
                ("#product.Cons" | "#product.Prove", [Implicit(key), _, _, value, tail]) => {
                    let key = key.plain().ok()?;
                    if fields.insert(key, Arc::new(value.clone())).is_some() {
                        return None;
                    }
                    pending.push(tail);
                }
                _ => return None,
            }
        }
        Some(fields)
    }
    fn show(&self) -> String {
        fn show_fields(fields: &Env<'_>) -> String {
            format!(
                "{{ {} }}",
                fields
                    .iter()
                    .map(|(k, v)| format!("{k} = {}", v.show()))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        if let Some(fields) = self.row_fields() {
            return show_fields(&fields);
        }
        match self {
            Nat(n) => n.to_string(),
            Image(image, _) => format!("<ELF x86_64: {} bytes>", image.len()),
            Str(_) => self
                .plain()
                .map_or_else(|_| "<contextual text>".into(), |s| format!("{s:?}")),
            Seq(xs) => format!(
                "[{}]",
                xs.iter().map(Value::show).collect::<Vec<_>>().join(", ")
            ),
            KnownMap(r) => show_fields(r),
            Ctor(n, _, xs) => xs
                .iter()
                .filter(|x| !matches!(x, Implicit(_)))
                .fold(naktam_core::surface_name(n).to_owned(), |s, x| {
                    format!("{s} {}", x.show())
                }),
            Build(_) => "<Build>".into(),
            Erased => "<erased>".into(),
            Object(Export::Drv(r)) => format!("{r:?}"),
            Object(r) => format!("{r:?}"),
            _ => "<function>".into(),
        }
    }
}
#[derive(Default)]
struct Machine<'p> {
    verified: Option<&'p Verified>,
    demand: bool,
    scope_count: usize,
    active_scope: Option<usize>,
    branch_base: Option<usize>,
    specializing: bool,
    pure_bytes: BTreeMap<usize, Value<'p>>,
    globals: Arc<Env<'p>>,
    layouts: Arc<BTreeMap<String, Vec<bool>>>,
    nodes: Vec<Derivation>,
}
fn boolean<'p>(b: bool) -> Value<'p> {
    Ctor(if b { "True" } else { "False" }.into(), 0, Arc::default())
}
impl<'p> Machine<'p> {
    fn bind(&mut self, env: &Arc<Locals<'p>>, term: &'p T) -> Result<Value<'p>> {
        if !self.demand || matches!(term, T::Const(name) if name == "#inputs") {
            return self.eval(env, term);
        }
        Self::delay(env, term)
    }
    fn delay(env: &Arc<Locals<'p>>, term: &'p T) -> Result<Value<'p>> {
        Self::suspend(env, term, false)
    }
    fn suspend(env: &Arc<Locals<'p>>, term: &'p T, private: bool) -> Result<Value<'p>> {
        // Forward an existing binding without building chains of indirections.
        if let T::Local(id, name) = term {
            return Ok(env
                .get(id)
                .with_context(|| format!("unbound core local {name}"))?
                .as_ref()
                .clone());
        }
        Ok(Deferred(Arc::new(RwLock::new(Suspension::Pending(
            env.clone(),
            term,
            private,
        )))))
    }
    fn force(&mut self, value: &Value<'p>) -> Result<Value<'p>> {
        let Deferred(cell) = value else {
            return Ok(value.clone());
        };
        // Hold the borrow across evaluation to detect re-entry. Replacing
        // Pending releases the captured locals and shares the resulting node.
        let mut state = cell.try_write().ok().context("recursive binding")?;
        match &*state {
            Suspension::Ready(v) => Ok(v.clone()),
            Suspension::Pending(env, term, private) => {
                ensure!(
                    self.branch_base.is_none() || *private,
                    "shared lazy binding needs serial evaluation"
                );
                let v = self.eval(env, term)?;
                // A speculative text specialization owns its file slots;
                // do not leak them into the surrounding lexical environment.
                if !self.specializing {
                    *state = Suspension::Ready(v.clone());
                }
                Ok(v)
            }
        }
    }
    fn apply(&mut self, f: Value<'p>, x: Value<'p>) -> Result<Value<'p>> {
        match f {
            Transport(0) => Ok(x),
            Transport(n) => Ok(Transport(n - 1)),
            Closure(mut env, binder, body) | Discard(mut env, binder, body) => {
                Arc::make_mut(&mut env).insert(binder.id, Arc::new(x));
                self.eval(&env, body)
            }
            Eliminator(rec, mut args) => {
                if args.len() == rec.scrutinee() {
                    return self.eliminate(rec, &args[rec.handlers()], x);
                }
                args.push(x);
                Ok(Eliminator(rec, args))
            }
            Host(op, slots, mut args) => {
                let (explicit, rest) = slots.split_first().context("empty host layout")?;
                if *explicit {
                    args.push(x);
                }
                if rest.is_empty() {
                    self.host(op, &args)
                } else {
                    Ok(Host(op, rest, args))
                }
            }
            _ => self.apply_primitive(f, x),
        }
    }
    // Keep temporary operands off the recursive closure/recursor stack.
    fn apply_primitive(&mut self, f: Value<'p>, x: Value<'p>) -> Result<Value<'p>> {
        match f {
            Ctor(c, k, mut args) if k > 0 => {
                if c == compact::SUCC {
                    let Nat(i) = x else {
                        bail!("expected a natural")
                    };
                    return Ok(Nat(i + 1u8));
                }
                if c == compact::NIL {
                    return Ok(Seq(Arc::new(VecDeque::new())));
                }
                // An iterator often hands the constructor the only reference
                // to the growing tail. Copy only when that tail is shared.
                if c == compact::CONS && k == 1 {
                    let Seq(mut tail) = x else {
                        bail!("expected list tail")
                    };
                    let head = Arc::make_mut(&mut args)
                        .pop()
                        .context("missing list head")?;
                    Arc::make_mut(&mut tail).push_front(head);
                    return Ok(Seq(tail));
                }
                let hidden = self.layouts.get(&c).is_some_and(|mask| !mask[args.len()]);
                Arc::make_mut(&mut args).push(if hidden { Implicit(Box::new(x)) } else { x });
                Ok(Ctor(c, k - 1, args))
            }
            Handler(scope, mut args) => {
                args.push(x);
                if args.len() == 4 {
                    Ok(Build(Arc::new(Computation::Local(scope, args))))
                } else {
                    Ok(Handler(scope, args))
                }
            }
            Integer(op, mut args) => {
                args.push(x);
                if args.len() < op.arity() {
                    return Ok(Integer(op, args));
                }
                let result = op.compute(&args, |v| match v {
                    Nat(n) => Some(n),
                    _ => None,
                });
                Ok(Nat(
                    result.context("invalid integer operands or division by zero")?
                ))
            }
            Lists(op, mut args) => {
                use compact::ListCall;
                args.push(x);
                match op.apply(
                    &args,
                    |v| match v {
                        Seq(xs) => Some(xs.iter()),
                        _ => None,
                    },
                    |compare, x, y| {
                        let partial = self.apply(compare.clone(), x.clone())?;
                        match self.apply(partial, y.clone())? {
                            Ctor(n, 0, _) if n == "True" => Ok(true),
                            Ctor(n, 0, _) if n == "False" => Ok(false),
                            _ => bail!("invalid comparison result"),
                        }
                    },
                )? {
                    ListCall::Value(b) => Ok(boolean(b)),
                    ListCall::Partial => Ok(Lists(op, args)),
                    ListCall::Open => bail!("invalid list operands"),
                }
            }
            Erased => Ok(Erased),
            _ => bail!("not a function"),
        }
    }
    fn application(&mut self, env: &Arc<Locals<'p>>, f: &'p T, xs: &'p [T]) -> Result<Value<'p>> {
        let mut value = self.eval(env, f)?;
        for (i, x) in xs.iter().enumerate() {
            if matches!(value, Host(HostOp::Independent, [true, true], _))
                && let [left, right] = &xs[i..]
                && let Some(jobs) = self.branches(env, vec![left, right])
            {
                return jobs
                    .into_iter()
                    .try_fold(value, |v, job| self.apply(v, job));
            }
            if matches!(value, Erased) {
                return Ok(Erased);
            }
            let slot = match &value {
                Ctor(n, _, args) => product::slot(n, args.len()),
                _ => product::Slot::Ordinary,
            };
            // A type-level index may itself mention a derivation. It
            // must not add a graph node just because it was inferred.
            let arg = if matches!(
                value,
                Discard(..) | Transport(1..) | Host(_, [false, ..], _)
            ) || slot == product::Slot::Index
            {
                Erased
            } else if let Eliminator(rec, args) = &value
                && rec.handlers().contains(&args.len())
            {
                // A flat match chooses one branch. Do not evaluate a
                // nullary handler (or a host call in it) before selection.
                Self::suspend(env, x, self.branch_base.is_some())?
            } else if self.demand
                && (matches!(value, Closure(..) | Host(HostOp::Pure, ..))
                    || slot == product::Slot::Field)
            {
                // Semicolon blocks elaborate to lambda applications.
                self.bind(env, x)?
            } else if i == 4
                && xs.len() == 5
                && matches!(f, T::Const(k) if k == "Std.RecordGadt.collectBuilds")
                && let Some(row) = self.collected(env, x)?
            {
                row
            } else {
                self.eval(env, x)?
            };
            value = self.apply(value, arg)?;
        }
        Ok(value)
    }
    // Execute the elaborated core, including inferred indices, not the untyped AST.
    fn eval(&mut self, env: &Arc<Locals<'p>>, t: &'p T) -> Result<Value<'p>> {
        match t {
            // Immediate applications are the checked encoding of a block.
            // Extend the environment in order without retaining one Rust
            // call frame per binding. A suspension still sees the old scope.
            T::App(f, xs) if matches!(**f, T::Lam(..)) && xs.len() == 1 => self.block(env, t),
            T::App(_, _) if let Some((root, parts)) = workspace::member_read(t) => {
                self.read_member(env, root, parts)
            }
            T::App(f, xs) => self.application(env, f, xs),
            _ => self.atom(env, t),
        }
    }
    fn block(&mut self, env: &Arc<Locals<'p>>, t: &'p T) -> Result<Value<'p>> {
        let mut scope = env.clone();
        let mut tail = t;
        while let (T::Lam(binder, _, body), [rhs]) = tail.split() {
            let value = self.bind(&scope, rhs)?;
            Arc::make_mut(&mut scope).insert(binder.id, Arc::new(value));
            tail = body;
        }
        self.eval(&scope, tail)
    }
    fn read_member(
        &mut self,
        env: &Arc<Locals<'p>>,
        root: &'p T,
        parts: &'p T,
    ) -> Result<Value<'p>> {
        let Object(root) = self.eval(env, root)? else {
            bail!("expected member root")
        };
        let Seq(parts) = self.eval(env, parts)? else {
            bail!("expected member components")
        };
        let parts = parts.iter().map(Value::plain).collect::<Result<_>>()?;
        Ok(Build(Arc::new(Computation::ReadMember(root, parts))))
    }
    fn atom(&mut self, env: &Arc<Locals<'p>>, t: &'p T) -> Result<Value<'p>> {
        Ok(match t {
            T::Meta(never) | T::Certificate(never) | T::Case(never, _) => match *never {},
            T::App(..) => unreachable!(),
            T::Local(i, n) => self.force(
                env.get(i)
                    .with_context(|| format!("unbound core local {n}"))?,
            )?,
            T::Ann(x, _) => self.eval(env, x)?,
            T::Const(n) => {
                if let Some(value) = self.globals.get(n).cloned() {
                    self.force(&value)
                        .with_context(|| format!("evaluating {n}"))?
                } else if n == compact::ZERO {
                    Nat(BigUint::default())
                } else if let Some(layout) = self.layouts.get(n) {
                    Ctor(n.clone(), layout.len(), Arc::default())
                } else {
                    Erased
                }
            }
            T::Lam(binder, _, body) => Closure(env.clone(), *binder, body),
            T::Nat(n) => Nat(n.clone()),
            T::Text(s) => Str(Arc::new(vec![Part::Literal(s.clone())])),
            T::List(xs) => Seq(Arc::new(
                xs.iter()
                    .map(|x| self.eval(env, x))
                    .collect::<Result<_>>()?,
            )),
            T::Pi(..) => Erased,
        })
    }
    fn run(&mut self, verified: &'p Verified) -> Result<Value<'p>> {
        self.verified = Some(verified);
        self.layouts = Arc::new(verified.layouts().clone());
        self.install_hosts(verified);
        // Proof and type eliminators are erased. In particular an
        // induction proof over a large literal must not iterate at runtime.
        for (name, rec) in verified.recursors() {
            if matches!(rec.kind, Elimination::Rec | Elimination::Fold) {
                Arc::make_mut(&mut self.globals)
                    .insert(name.clone(), Arc::new(Eliminator(rec, vec![])));
            }
        }
        let env = Arc::new(Locals::new());
        for (name, body) in verified.ordered_definitions() {
            let x = if let Some(op) = verified.integer_operation(name) {
                Integer(op, vec![])
            } else if let Some(op) = verified.list_operation(name) {
                Lists(op, vec![])
            } else if let Some(erased) = verified.erased_prefix(name) {
                Transport(erased)
            } else {
                self.bind(&env, body)
                    .with_context(|| format!("evaluating {name}"))?
            };
            Arc::make_mut(&mut self.globals).insert(name.into(), Arc::new(x));
        }
        if let Some(entry) = verified.entry() {
            let inputs = symbolic_inputs(verified);
            if !verified.stores().is_empty() {
                // The checked entry builds the product. Supply just the
                // symbolic leaves in manifest order, not sorted field order.
                for (i, key) in verified.input_keys().iter().enumerate() {
                    let slot = naktam_core::product::input_slot(i);
                    Arc::make_mut(&mut self.globals)
                        .insert(slot, Arc::new(Object(inputs[key].clone())));
                }
            } else {
                let fields = inputs
                    .into_iter()
                    .map(|(k, input)| (k, Arc::new(Object(input))))
                    .collect();
                Arc::make_mut(&mut self.globals)
                    .insert("#inputs".into(), Arc::new(KnownMap(Arc::new(fields))));
            }
            self.eval(&env, entry)
        } else {
            let main = self.globals.get("main").context("missing main")?.clone();
            self.force(&main)
        }
    }
}
fn symbolic_inputs(program: &Verified) -> BTreeMap<String, Export> {
    program
        .input_keys()
        .iter()
        .map(|n| {
            let input = match program.stores().get(n) {
                Some(StoreInput::Direct) => Export::Store(n.clone()),
                Some(StoreInput::Selected(name)) => Export::Selected {
                    drv: Ref::Input(n.clone()),
                    name: name.clone(),
                },
                None => Export::Drv(Ref::Input(n.clone())),
            };
            (n.clone(), input)
        })
        .collect()
}

pub fn evaluate(program: &Verified) -> Result<String> {
    let result = Machine::default().result(program)?;
    if let Build(c) = &result
        && let Some(frontier) = c.frontier()
    {
        return Ok(format!("<deferred: {frontier:?}>"));
    }
    Ok(result.show())
}
pub fn graph(program: &Verified) -> Result<Graph> {
    graph_for(program, None)
}
/// Evaluate one export, sharing dependencies but not forcing sibling recipes.
pub fn selected_graph(program: &Verified, output: &str) -> Result<Graph> {
    graph_for(program, Some(output))
}
// Use the same closure representation for full and selected registration.
// Otherwise identical persistence requests could acquire different builder
// identities merely because a sibling export was also requested.
fn captures_artifacts(program: &Verified) -> bool {
    let mut dependent: std::collections::BTreeSet<&str> = program
        .host_bindings()
        .filter_map(|(name, op, _)| {
            matches!(
                op,
                HostOp::PersistText
                    | HostOp::PersistBytes
                    | HostOp::ReadText
                    | HostOp::ReadBytes
                    | HostOp::PublishImage
                    | HostOp::Workspace
            )
            .then_some(name)
        })
        .collect();
    for (name, code) in program.ordered_definitions() {
        if code.any(&|t| matches!(t,T::Const(k) if dependent.contains(k.as_str()))) {
            dependent.insert(name);
        }
    }
    dependent.contains("main")
}
fn graph_for(program: &Verified, output: Option<&str>) -> Result<Graph> {
    // A completed Build may already have reduced to its payload. Check the
    // replayed entry type before evaluation, including for selected exports.
    let ty = program.entry_type().context("missing result type")?;
    let ("Build", [payload]) = ty.named() else {
        bail!("construction requires main : Build a; use `main = pure ...` to forward values")
    };
    let mut m = Machine {
        demand: output.is_some() || captures_artifacts(program),
        ..Machine::default()
    };
    let result = m.result(program)?;
    if let Build(c) = &result {
        match payload.named() {
            ("Ref", [_]) => {
                if let Some(name) = output {
                    ensure!(
                        name == "default",
                        "unknown output `{name}`; choose --output from: default"
                    );
                }
            }
            ("KnownMap" | "Objects" | "#product.Row", _) => (),
            _ => bail!("expected Build (Ref a) or Build of an object collection"),
        }
        let generator = residual::generate(&m, c, residual::Product::Exports)?;
        return Ok(Graph {
            bindings: BTreeMap::new(),
            independent: vec![],
            generator: Some(generator),
            inputs: symbolic_inputs(program),
            nodes: m.nodes,
            outputs: BTreeMap::new(),
            deferred: Some(build::deferred(c)?),
        });
    }
    let r = build::exports(result)?;
    if let Some(name) = output
        && !r.contains_key(name)
    {
        bail!("{}", naktam_core::objects::missing_output(&r, name));
    }
    let mut outputs = BTreeMap::new();
    for (k, v) in r.iter() {
        let selected = output.is_none_or(|name| name == k);
        // Still reject a record containing non-objects. If
        // normalization left a field type undecided, check it at runtime.
        if !selected && known_object(payload, k) {
            continue;
        }
        let value = m.force(v)?;
        let object = match &value {
            Object(object) => Some(object.clone()),
            _ => value.reference_object(),
        }
        .with_context(|| {
            format!("{k} is not a derivation or store object (expected a typed Ref a)")
        })?;
        if selected {
            outputs.insert(k.clone(), object);
        }
    }
    Ok(Graph {
        bindings: BTreeMap::new(),
        independent: vec![],
        generator: None,
        deferred: None,
        inputs: symbolic_inputs(program),
        nodes: m.nodes,
        outputs,
    })
}

fn known_object(payload: &T, key: &str) -> bool {
    match payload.named() {
        ("KnownMap", [ty, _]) => is_output_type(ty),
        ("#product.Row", [_, fields]) => fields.product_field(key).is_some_and(is_output_type),
        _ => false,
    }
}

fn is_output_type(ty: &T) -> bool {
    ty.is_artifact() || ty.is_producer() || matches!(ty.named(), ("Ref", [_]))
}
