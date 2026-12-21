mod eliminate;
mod host;
mod native;
pub use native::executable;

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
    cell::RefCell,
    collections::{BTreeMap, VecDeque},
    rc::Rc,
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
    Named { drv: Ref, name: String },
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
    pub inputs: BTreeMap<String, Export>,
    pub nodes: Vec<Derivation>,
    pub outputs: BTreeMap<String, Export>,
}
type Locals<'p> = BTreeMap<Id, Rc<Value<'p>>>;
type Env<'p> = BTreeMap<String, Rc<Value<'p>>>;
// Only bindings (globals, lambda parameters and record fields) can be
// suspended. Evaluation and projection always return a forced value.
#[derive(Debug)]
enum Suspension<'p> {
    Pending(Rc<Locals<'p>>, &'p T),
    Ready(Value<'p>),
}
#[derive(Clone, Debug)]
enum Value<'p> {
    Deferred(Rc<RefCell<Suspension<'p>>>),
    Nat(BigUint),
    Str(Rc<ContextText>),
    Image(Rc<Vec<u8>>, u32),
    Seq(Rc<VecDeque<Value<'p>>>),
    Rec(Rc<Env<'p>>),
    // Borrow immutable code from Verified; applying a closure must not copy its body.
    Closure(Rc<Locals<'p>>, Binder, &'p T),
    Implicit(Box<Value<'p>>),
    Ctor(String, usize, Vec<Value<'p>>),
    // A partial host call borrows its remaining checked slots. Only explicit
    // operands enter the argument vector.
    Host(HostOp, &'p [bool], Vec<Value<'p>>),
    Integer(compact::Integer, Vec<Value<'p>>),
    Lists(compact::ListOp, Vec<Value<'p>>),
    Eliminator(&'p Recursor, Vec<Value<'p>>),
    // Number of erased arguments before the payload (supports partial use).
    Transport(usize),
    Object(Export),
    Erased,
}
use Value::*;
impl<'p> Value<'p> {
    // Only recursors may skip an unused induction hypothesis. Ordinary
    // arguments retain their evaluation policy even for constant functions.
    fn discards_hypothesis(&self, position: u32) -> bool {
        matches!(self, Closure(_, binder, _) if binder.discards(position))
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
    fn show(&self) -> String {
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
            Rec(r) => format!(
                "{{ {} }}",
                r.iter()
                    .map(|(k, v)| format!("{k} = {}", v.show()))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Ctor(n, _, xs) => xs
                .iter()
                .filter(|x| !matches!(x, Implicit(_)))
                .fold(naktam_core::surface_name(n).to_owned(), |s, x| {
                    format!("{s} {}", x.show())
                }),
            Erased => "<erased>".into(),
            Object(Export::Drv(r)) => format!("{r:?}"),
            Object(r) => format!("{r:?}"),
            _ => "<function>".into(),
        }
    }
}
#[derive(Default)]
struct Machine<'p> {
    demand: bool,
    globals: Env<'p>,
    layouts: BTreeMap<String, Vec<bool>>,
    nodes: Vec<Derivation>,
}
fn boolean<'p>(b: bool) -> Value<'p> {
    Ctor(if b { "True" } else { "False" }.into(), 0, vec![])
}
impl<'p> Machine<'p> {
    fn bind(&mut self, env: &Rc<Locals<'p>>, term: &'p T) -> Result<Value<'p>> {
        if !self.demand {
            return self.eval(env, term);
        }
        Self::delay(env, term)
    }
    fn delay(env: &Rc<Locals<'p>>, term: &'p T) -> Result<Value<'p>> {
        // Forward an existing binding without building chains of indirections.
        if let T::Local(id, name) = term {
            return Ok(env
                .get(id)
                .with_context(|| format!("unbound core local {name}"))?
                .as_ref()
                .clone());
        }
        Ok(Deferred(Rc::new(RefCell::new(Suspension::Pending(
            env.clone(),
            term,
        )))))
    }
    fn force(&mut self, value: &Value<'p>) -> Result<Value<'p>> {
        let Deferred(cell) = value else {
            return Ok(value.clone());
        };
        // Hold the borrow across evaluation to detect re-entry. Replacing
        // Pending releases the captured locals and shares the resulting node.
        let mut state = cell.try_borrow_mut().context("recursive binding")?;
        match &*state {
            Suspension::Ready(v) => Ok(v.clone()),
            Suspension::Pending(env, term) => {
                let v = self.eval(env, term)?;
                *state = Suspension::Ready(v.clone());
                Ok(v)
            }
        }
    }
    fn optional_field(&mut self, v: &Value<'p>, k: &str) -> Result<Option<Value<'p>>> {
        match v {
            Rec(r) => r.get(k).map(|field| self.force(field)).transpose(),
            _ => bail!("cannot project {k}"),
        }
    }
    fn field(&mut self, v: &Value<'p>, k: &str) -> Result<Value<'p>> {
        self.optional_field(v, k)?
            .with_context(|| format!("missing field {k}"))
    }
    fn apply(&mut self, f: Value<'p>, x: Value<'p>) -> Result<Value<'p>> {
        match f {
            Transport(0) => Ok(x),
            Transport(n) => Ok(Transport(n - 1)),
            Closure(mut env, binder, body) => {
                Rc::make_mut(&mut env).insert(binder.id, Rc::new(x));
                self.eval(&env, body)
            }
            Ctor(c, k, mut args) if k > 0 => {
                if c == compact::SUCC {
                    let Nat(i) = x else {
                        bail!("expected a natural")
                    };
                    return Ok(Nat(i + 1u8));
                }
                if c == compact::NIL {
                    return Ok(Seq(Rc::new(VecDeque::new())));
                }
                // An iterator often hands the constructor the only reference
                // to the growing tail. Copy only when that tail is shared.
                if c == compact::CONS && k == 1 {
                    let Seq(mut tail) = x else {
                        bail!("expected list tail")
                    };
                    Rc::make_mut(&mut tail).push_front(args.pop().context("missing list head")?);
                    return Ok(Seq(tail));
                }
                let hidden = self.layouts.get(&c).is_some_and(|mask| !mask[args.len()]);
                args.push(if hidden { Implicit(Box::new(x)) } else { x });
                Ok(Ctor(c, k - 1, args))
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
    // Execute the elaborated core, including inferred indices, not the untyped AST.
    fn eval(&mut self, env: &Rc<Locals<'p>>, t: &'p T) -> Result<Value<'p>> {
        Ok(match t {
            T::Meta(never) | T::Certificate(never) | T::Case(never, _) => match *never {},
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
                    Ctor(n.clone(), layout.len(), vec![])
                } else {
                    Erased
                }
            }
            T::Lam(binder, _, body) => Closure(env.clone(), *binder, body),
            T::App(f, xs) => {
                let mut value = self.eval(env, f)?;
                for x in xs {
                    if matches!(value, Erased) {
                        return Ok(Erased);
                    }
                    // A type-level index may itself mention a derivation. It
                    // must not add a graph node just because it was inferred.
                    let arg = if matches!(value, Transport(1..) | Host(_, [false, ..], _)) {
                        Erased
                    } else if let Eliminator(rec, args) = &value
                        && rec.handlers().contains(&args.len())
                    {
                        // A flat match chooses one branch. Do not evaluate a
                        // nullary handler (or a host call in it) before selection.
                        Self::delay(env, x)?
                    } else if self.demand && matches!(value, Closure(..)) {
                        // Semicolon blocks elaborate to lambda applications.
                        self.bind(env, x)?
                    } else {
                        self.eval(env, x)?
                    };
                    value = self.apply(value, arg)?;
                }
                value
            }
            T::Nat(n) => Nat(n.clone()),
            T::Text(s) => Str(Rc::new(vec![Part::Literal(s.clone())])),
            T::List(xs) => Seq(Rc::new(
                xs.iter()
                    .map(|x| self.eval(env, x))
                    .collect::<Result<_>>()?,
            )),
            T::Record(fs) => Rec(Rc::new(
                fs.iter()
                    .map(|(k, v)| Ok((k.clone(), Rc::new(self.bind(env, v)?))))
                    .collect::<Result<_>>()?,
            )),
            T::Proj(v, k) => {
                let r = self.eval(env, v)?;
                self.field(&r, k)?
            }
            T::Pi(..) | T::Row(_) => Erased,
        })
    }
    fn run(&mut self, verified: &'p Verified) -> Result<Value<'p>> {
        self.layouts = verified.layouts().clone();
        self.install_hosts(verified);
        // Proof and type eliminators are erased. In particular an
        // induction proof over a large literal must not iterate at runtime.
        for (name, rec) in verified.recursors() {
            if matches!(rec.kind, Elimination::Rec | Elimination::Fold) {
                self.globals
                    .insert(name.clone(), Rc::new(Eliminator(rec, vec![])));
            }
        }
        let env = Rc::new(Locals::new());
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
            self.globals.insert(name.into(), Rc::new(x));
        }
        if let Some(entry) = verified.entry() {
            let inputs = Rec(Rc::new(
                symbolic_inputs(verified)
                    .into_iter()
                    .map(|(k, input)| (k, Rc::new(Object(input))))
                    .collect(),
            ));
            self.globals.insert("#inputs".into(), Rc::new(inputs));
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
    Ok(Machine::default().run(program)?.show())
}
pub fn graph(program: &Verified) -> Result<Graph> {
    graph_for(program, None)
}
/// Evaluate one export, sharing dependencies but not forcing sibling recipes.
pub fn selected_graph(program: &Verified, output: &str) -> Result<Graph> {
    graph_for(program, Some(output))
}
fn graph_for(program: &Verified, output: Option<&str>) -> Result<Graph> {
    let mut m = Machine {
        demand: output.is_some(),
        ..Machine::default()
    };
    let Rec(r) = m.run(program)? else {
        bail!("main must return a record of derivations or store objects")
    };
    if let Some(name) = output {
        ensure!(!r.is_empty(), "empty package collection");
        ensure!(
            r.contains_key(name),
            "unknown output `{name}`; choose --output from: {}",
            r.keys().cloned().collect::<Vec<_>>().join(", ")
        );
    }
    let mut outputs = BTreeMap::new();
    for (k, v) in r.iter() {
        let selected = output.is_none_or(|name| name == k);
        // Still reject a record containing non-objects. If
        // normalization left a field type undecided, check it at runtime.
        if !selected && known_object(program, k) {
            continue;
        }
        let Object(d) = m.force(v)? else {
            bail!("{k} is not a derivation or store object (expected Drv or Store)")
        };
        if selected {
            outputs.insert(k.clone(), d);
        }
    }
    Ok(Graph {
        inputs: symbolic_inputs(program),
        nodes: m.nodes,
        outputs,
    })
}

fn known_object(program: &Verified, key: &str) -> bool {
    match program.entry_type().map(T::named) {
        Some(("KnownMap", [ty, _])) => matches!(ty.named(), ("Drv" | "Store", [])),
        Some(("Record", [T::Row(fields)])) => fields
            .get(key)
            .is_some_and(|ty| matches!(ty.named(), ("Drv" | "Store", []))),
        _ => false,
    }
}
