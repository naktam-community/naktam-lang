mod native;
pub use native::executable;

use anyhow::{Context, Result, bail, ensure};
use naktam_core::{
    Pattern, compact,
    term::{Id, Term as T},
};
use naktam_verify::{Elimination, Verified};
use num_bigint::BigUint;
use serde::Serialize;
use std::{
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
    Output(Ref),
}
pub type ContextText = Vec<Part>;
#[derive(Debug, Serialize)]
pub struct Derivation {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sha256: Option<String>,
    pub name: String,
    pub system: String,
    pub builder: ContextText,
    pub args: Vec<ContextText>,
    pub env: BTreeMap<String, ContextText>,
}
#[derive(Debug, Serialize)]
pub struct Graph {
    pub nodes: Vec<Derivation>,
    pub outputs: BTreeMap<String, Ref>,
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
    Closure(Rc<Locals<'p>>, &'p T),
    Implicit(Box<Value<'p>>),
    Ctor(String, usize, Vec<Value<'p>>),
    Builtin(String, Vec<Value<'p>>),
    // Number of erased arguments before the payload (supports partial use).
    Transport(usize),
    Drv(Ref),
    Erased,
}
use Value::*;
impl<'p> Value<'p> {
    fn text(&self) -> Result<&ContextText> {
        match self {
            Str(t) => Ok(t),
            _ => bail!("expected Text"),
        }
    }
    fn plain(&self) -> Result<String> {
        let mut out = String::new();
        for part in self.text()? {
            let Part::Literal(s) = part else {
                bail!("expected context-free text")
            };
            out += s
        }
        Ok(out)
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
            Drv(r) => format!("{r:?}"),
            _ => "<function>".into(),
        }
    }
}
#[derive(Default)]
struct Machine<'p> {
    demand: bool,
    globals: Env<'p>,
    layouts: BTreeMap<String, Vec<bool>>,
    host_layouts: BTreeMap<String, Vec<bool>>,
    recursors: BTreeMap<String, naktam_verify::Recursor>,
    nodes: Vec<Derivation>,
}
fn boolean<'p>(b: bool) -> Value<'p> {
    Ctor(if b { "True" } else { "False" }.into(), 0, vec![])
}
// A checked substitution wrapper returns its final argument unchanged.
// Recognize the body, not the public function's name. Erase the prefix
// before evaluating any indices (which may themselves mention builders).
fn substitution_prefix(mut body: &T) -> Option<usize> {
    let mut count = 0;
    let mut last = None;
    while let T::Lam(id, _, rest) = body {
        count += 1;
        last = Some(*id);
        body = rest;
    }
    match body.named() {
        ("#subst", [_, _, _, _, _, _, T::Local(id, _)]) if Some(*id) == last => Some(count - 1),
        _ => None,
    }
}
fn matches_pattern<'p>(p: &Pattern, x: &Value<'p>, bindings: &mut Vec<Value<'p>>) -> bool {
    if !p.constructor {
        if p.name != "_" {
            bindings.push(x.clone());
        }
        return true;
    }
    // Inspect one layer of a compact value, exactly as for an ordinary ctor.
    if let Nat(n) = x {
        return if *n == BigUint::default() {
            p.name == compact::ZERO && p.args.is_empty()
        } else {
            p.name == compact::SUCC
                && p.args.len() == 1
                && matches_pattern(&p.args[0], &Nat(n - 1u8), bindings)
        };
    }
    if let Seq(xs) = x {
        // The first pattern slot is the erased, uniform element type.
        return match (p.name.as_str(), &p.args[..], xs.front()) {
            (compact::NIL, [_], None) => true,
            (compact::CONS, [_, head, tail], Some(x)) => {
                matches_pattern(head, x, bindings)
                    && matches_pattern(
                        tail,
                        &Seq(Rc::new(xs.iter().skip(1).cloned().collect())),
                        bindings,
                    )
            }
            _ => false,
        };
    }
    let Ctor(c, 0, args) = x else { return false };
    let mut fields = args
        .iter()
        .map(|x| if let Implicit(v) = x { v.as_ref() } else { x });
    c == &p.name
        && p.args.iter().all(|p| {
            fields
                .next()
                .is_some_and(|x| matches_pattern(p, x, bindings))
        })
        && fields.next().is_none()
}
impl<'p> Machine<'p> {
    fn bind(&mut self, env: &Rc<Locals<'p>>, term: &'p T) -> Result<Value<'p>> {
        if !self.demand {
            return self.eval(env, term);
        }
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
    fn eliminate(
        &mut self,
        rec: &naktam_verify::Recursor,
        handlers: &[Value<'p>],
        value: Value<'p>,
    ) -> Result<Value<'p>> {
        // Stack-safe implementations of the checked two-branch eliminators.
        if let [base, step] = handlers {
            match value {
                Nat(k) => {
                    let mut acc = base.clone();
                    let mut i = BigUint::default();
                    while i < k {
                        let mut f = step.clone();
                        if rec.kind == Elimination::Rec {
                            f = self.apply(f, Nat(i.clone()))?;
                        }
                        acc = self.apply(f, acc)?;
                        i += 1u8;
                    }
                    return Ok(acc);
                }
                Seq(xs) => {
                    let mut acc = base.clone();
                    let mut tail = Rc::new(VecDeque::new());
                    for x in xs.iter().rev() {
                        let mut f = self.apply(step.clone(), x.clone())?;
                        if rec.kind == Elimination::Rec {
                            f = self.apply(f, Seq(tail.clone()))?;
                        }
                        acc = self.apply(f, acc)?;
                        if rec.kind == Elimination::Rec {
                            Rc::make_mut(&mut tail).push_front(x.clone());
                        }
                    }
                    return Ok(acc);
                }
                _ => (),
            }
        }
        let Ctor(k, 0, fields) = value else {
            bail!("recursor expects a constructor")
        };
        let Some((index, (_, recursive))) = rec.branches.iter().enumerate().find(|(_, b)| b.0 == k)
        else {
            bail!("invalid recursor branch")
        };
        let mut handler = handlers[index].clone();
        let mut hypotheses = vec![];
        let mut j = 0;
        for field in fields.into_iter().skip(rec.implicit - 1) {
            if let Implicit(hidden) = field {
                handler = self.apply(handler, *hidden)?;
                continue;
            }
            if recursive.contains(&j) {
                let child = self.eliminate(rec, handlers, field.clone())?;
                if rec.kind == Elimination::Rec {
                    handler = self.apply(handler, field)?;
                    hypotheses.push(child)
                } else {
                    handler = self.apply(handler, child)?
                }
            } else {
                handler = self.apply(handler, field)?
            }
            j += 1;
        }
        for ih in hypotheses {
            handler = self.apply(handler, ih)?
        }
        Ok(handler)
    }
    fn apply(&mut self, f: Value<'p>, x: Value<'p>) -> Result<Value<'p>> {
        match f {
            Transport(0) => Ok(x),
            Transport(n) => Ok(Transport(n - 1)),
            Closure(mut env, e) => match e {
                T::Lam(id, _, body) => {
                    Rc::make_mut(&mut env).insert(*id, Rc::new(x));
                    self.eval(&env, body)
                }
                T::Case(arms) => {
                    for (pat, rhs) in arms {
                        let mut bindings = vec![];
                        if matches_pattern(pat, &x, &mut bindings) {
                            let mut result = self.eval(&env, rhs)?;
                            for v in bindings {
                                result = self.apply(result, v)?
                            }
                            return Ok(result);
                        }
                    }
                    bail!("incomplete match")
                }
                _ => bail!("invalid closure"),
            },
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
            Builtin(n, mut args) => {
                args.push(x);
                if let Some(rec) = self.recursors.get(&n).cloned() {
                    let end = rec.implicit + rec.branches.len();
                    if args.len() != end + rec.indices + 1 {
                        return Ok(Builtin(n, args));
                    }
                    let value = args.pop().unwrap();
                    return self.eliminate(&rec, &args[rec.implicit..end], value);
                }
                match (n.as_str(), args.as_slice()) {
                    ("linuxX86_64", [arity, functions]) => native::compile(self, arity, functions),
                    ("imageChunks", [Image(image, _)]) => Ok(native::chunks(image)),
                    ("#nix.output", [Drv(d)]) => Ok(Str(Rc::new(vec![Part::Output(d.clone())]))),
                    ("#nix.node", [_, _, _, r]) => {
                        let Seq(vs) = self.field(r, "args")? else {
                            bail!("expected args list")
                        };
                        let Rec(vars) = self.field(r, "env")? else {
                            bail!("expected environment record")
                        };
                        let env = vars
                            .iter()
                            .map(|(k, v)| Ok((k.clone(), self.force(v)?.text()?.clone())))
                            .collect::<Result<_>>()?;
                        let sha256 = match self.field(r, "sha256")? {
                            Ctor(n, 0, _) if n == "None" => None,
                            Ctor(n, 0, fields) if n == "Some" => Some(fields[1].plain()?),
                            _ => bail!("expected optional hash"),
                        };
                        let d = Derivation {
                            sha256,
                            env,
                            name: self.field(r, "name")?.plain()?,
                            system: self.field(r, "system")?.plain()?,
                            builder: self.field(r, "builder")?.text()?.clone(),
                            args: vs
                                .iter()
                                .map(|v| v.text().cloned())
                                .collect::<Result<_>>()?,
                        };
                        let index = self.nodes.len();
                        self.nodes.push(d);
                        Ok(Drv(Ref::Node(index)))
                    }
                    ("+", [Nat(a), Nat(b)]) => Ok(Nat(a + b)),
                    ("-", [Nat(a), Nat(b)]) => {
                        Ok(Nat(if a > b { a - b } else { BigUint::default() }))
                    }
                    ("*", [Nat(a), Nat(b)]) => Ok(Nat(a * b)),
                    ("==" | "!=", [a, b]) => Ok(boolean(equal(a, b)? == (n == "=="))),
                    ("#map.get", [_, _, k, _, r]) => self.field(r, &k.plain()?),
                    ("#map.lookup", [_, _, r, k]) => {
                        let mut fields = vec![Implicit(Box::new(Erased))];
                        match self.optional_field(r, &k.plain()?)? {
                            Some(v) => {
                                fields.push(v);
                                Ok(Ctor("Some".into(), 0, fields))
                            }
                            None => Ok(Ctor("None".into(), 0, fields)),
                        }
                    }
                    ("#nat.quotient", [Nat(a), Nat(b), _]) => {
                        ensure!(*b != BigUint::default(), "division by zero");
                        Ok(Nat(a / b))
                    }
                    ("insert", [k, v, Rec(r)]) => {
                        let mut t = r.as_ref().clone();
                        ensure!(
                            t.insert(k.plain()?, Rc::new(v.clone())).is_none(),
                            "field already exists"
                        );
                        Ok(Rec(Rc::new(t)))
                    }
                    ("overlay" | "merge" | "override", [Rec(a), Rec(b)])
                    | ("#map.replace", [_, _, _, _, _, Rec(a), Rec(b)]) => {
                        let mut fields = a.as_ref().clone();
                        for (k, v) in b.iter() {
                            let old = fields.insert(k.clone(), v.clone());
                            ensure!(n != "merge" || old.is_none(), "duplicate field {k}")
                        }
                        Ok(Rec(Rc::new(fields)))
                    }
                    _ => Ok(Builtin(n, args)),
                }
            }
            Erased => Ok(Erased),
            _ => bail!("not a function"),
        }
    }
    // Execute the elaborated core, including inferred indices, not the untyped AST.
    fn eval(&mut self, env: &Rc<Locals<'p>>, t: &'p T) -> Result<Value<'p>> {
        Ok(match t {
            T::Local(i, n) => self.force(
                env.get(i)
                    .with_context(|| format!("unbound core local {n}"))?,
            )?,
            T::Meta(_) => bail!("unresolved metavariable in checked term"),
            T::Ann(x, _) | T::Guard(x, _) => self.eval(env, x)?,
            T::Const(n) => {
                if let Some(value) = self.globals.get(n).cloned() {
                    self.force(&value)
                        .with_context(|| format!("evaluating {n}"))?
                } else if n == compact::ZERO {
                    Nat(BigUint::default())
                } else if let Some(layout) = self.layouts.get(n) {
                    Ctor(n.clone(), layout.len(), vec![])
                } else if n == "#subst" {
                    Transport(6)
                } else if self.recursors.contains_key(n)
                    || matches!(
                        n.as_str(),
                        "#nix.node"
                            | "#nix.output"
                            | "insert"
                            | "merge"
                            | "overlay"
                            | "override"
                            | "linuxX86_64"
                            | "imageChunks"
                            | "+"
                            | "-"
                            | "*"
                            | "#nat.quotient"
                            | "=="
                            | "!="
                            | "#map.get"
                            | "#map.lookup"
                            | "#map.replace"
                    )
                {
                    Builtin(n.clone(), vec![])
                } else {
                    Erased
                }
            }
            T::Lam(..) | T::Case(_) => Closure(env.clone(), t),
            T::App(f, xs) if matches!(&**f,T::Const(n) if n=="#concat") => {
                let mut parts = vec![];
                for x in xs {
                    parts.extend(self.eval(env, x)?.text()?.iter().cloned())
                }
                Str(Rc::new(parts))
            }
            T::App(f, xs) => {
                let mut value = self.eval(env, f)?;
                for x in xs {
                    if matches!(value, Erased) {
                        return Ok(Erased);
                    }
                    // A type-level index may itself mention a derivation. It
                    // must not add a graph node just because it was inferred.
                    let arg = if matches!(value, Transport(1..))
                        || matches!(&value, Builtin(n, args) if self.host_layouts.get(n)
                            .and_then(|layout| layout.get(args.len())) == Some(&false))
                    {
                        Erased
                    } else if self.demand
                        && (matches!(value, Closure(_, T::Lam(..)))
                            || matches!(&value, Builtin(n, args) if n == "insert" && args.len() == 1))
                    {
                        // Semicolon blocks elaborate to lambda applications. The
                        // payload of insert is a field, just like a record literal.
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
        let p = verified.program();
        self.layouts = verified.layouts().clone();
        self.host_layouts = verified.host_layouts().clone();
        // Proposition-valued eliminators are erased. In particular an
        // induction proof over a large literal must not iterate at runtime.
        self.recursors = verified
            .recursors()
            .iter()
            .filter(|(_, rec)| rec.kind != Elimination::Induct)
            .map(|(n, rec)| (n.clone(), rec.clone()))
            .collect();
        let env = Rc::new(Locals::new());
        for (name, body) in verified.ordered_definitions() {
            let x = if let Some(erased) = substitution_prefix(body) {
                Transport(erased)
            } else {
                self.bind(&env, body)
                    .with_context(|| format!("evaluating {name}"))?
            };
            self.globals.insert(name.into(), Rc::new(x));
        }
        if let Some(entry) = verified.entry() {
            let inputs = Rec(Rc::new(
                p.keys
                    .iter()
                    .map(|n| (n.clone(), Rc::new(Drv(Ref::Input(n.clone())))))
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
fn equal<'p>(a: &Value<'p>, b: &Value<'p>) -> Result<bool> {
    Ok(match (a, b) {
        (Implicit(_), Implicit(_)) => true,
        (Nat(x), Nat(y)) => x == y,
        (Str(_), Str(_)) => a.plain()? == b.plain()?,
        (Ctor(x, _, _), Ctor(y, _, _)) if x != y => false,
        (Seq(xs), Seq(ys)) => equal_items(xs.iter(), ys.iter())?,
        (Ctor(_, _, xs), Ctor(_, _, ys)) => equal_items(xs.iter(), ys.iter())?,
        _ => bail!("unsupported computational equality"),
    })
}
fn equal_items<'a, 'p: 'a>(
    xs: impl ExactSizeIterator<Item = &'a Value<'p>>,
    ys: impl ExactSizeIterator<Item = &'a Value<'p>>,
) -> Result<bool> {
    if xs.len() != ys.len() {
        return Ok(false);
    }
    for (x, y) in xs.zip(ys) {
        if !equal(x, y)? {
            return Ok(false);
        }
    }
    Ok(true)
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
        bail!("main must return a record of derivations")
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
        // Still reject a mixed record of derivations and other values. If
        // normalization left a field type undecided, check it at runtime.
        if !selected && known_derivation(program, k) {
            continue;
        }
        let Drv(d) = m.force(v)? else {
            bail!("{k} is not a derivation")
        };
        if selected {
            outputs.insert(k.clone(), d);
        }
    }
    Ok(Graph {
        nodes: m.nodes,
        outputs,
    })
}

fn known_derivation(program: &Verified, key: &str) -> bool {
    match program.entry_type().map(T::named) {
        Some(("KnownMap", [ty, _])) => ty.named() == ("Drv", &[]),
        Some(("Record", [T::Row(fields)])) => {
            fields.get(key).is_some_and(|ty| ty.named() == ("Drv", &[]))
        }
        _ => false,
    }
}
