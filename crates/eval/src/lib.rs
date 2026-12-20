mod native;
pub use native::executable;

use anyhow::{Context, Result, bail, ensure};
use naktam_core::{
    ItemKind, Pattern,
    term::{Id, Term as T},
};
use naktam_verify::Verified;
use num_bigint::BigUint;
use serde::Serialize;
use std::{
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
type Locals = BTreeMap<Id, Rc<Value>>;
type Env = BTreeMap<String, Rc<Value>>;
#[derive(Clone, Debug)]
enum Value {
    Nat(BigUint),
    Str(ContextText),
    Image(Rc<Vec<u8>>, u32),
    Seq(Rc<VecDeque<Value>>),
    Rec(Env),
    Closure(Rc<Locals>, T),
    Implicit(Box<Value>),
    Ctor(String, usize, Vec<Value>),
    Builtin(String, Vec<Value>),
    // Number of erased arguments before the payload (supports partial use).
    Transport(usize),
    Drv(Ref),
    Erased,
}
use Value::*;
impl Value {
    fn text(&self) -> Result<ContextText> {
        match self {
            Str(t) => Ok(t.clone()),
            _ => bail!("expected Text"),
        }
    }
    fn plain(&self) -> Result<String> {
        let mut out = String::new();
        for part in self.text()? {
            let Part::Literal(s) = part else {
                bail!("expected context-free text")
            };
            out += &s
        }
        Ok(out)
    }
    fn field(&self, k: &str) -> Result<Value> {
        match self {
            Rec(r) => Ok(r
                .get(k)
                .with_context(|| format!("missing field {k}"))?
                .as_ref()
                .clone()),
            Drv(d) if k == "out" => Ok(Str(vec![Part::Output(d.clone())])),
            _ => bail!("cannot project {k}"),
        }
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
                .fold(n.clone(), |s, x| format!("{s} {}", x.show())),
            Erased => "<erased>".into(),
            Drv(r) => format!("{r:?}"),
            _ => "<function>".into(),
        }
    }
}
#[derive(Default)]
struct Machine {
    globals: Env,
    layouts: BTreeMap<String, Vec<bool>>,
    recursors: BTreeMap<String, naktam_verify::Recursor>,
    nodes: Vec<Derivation>,
}
fn boolean(b: bool) -> Value {
    Ctor(if b { "True" } else { "False" }.into(), 0, vec![])
}
fn matches_pattern(p: &Pattern, x: &Value, bindings: &mut Vec<Value>) -> bool {
    if !p.constructor {
        if p.name != "_" {
            bindings.push(x.clone());
        }
        return true;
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
impl Machine {
    fn eliminate(
        &mut self,
        rec: &naktam_verify::Recursor,
        handlers: &[Value],
        value: Value,
    ) -> Result<Value> {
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
                if rec.motive {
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
    fn apply(&mut self, f: Value, x: Value) -> Result<Value> {
        match f {
            Transport(0) => Ok(x),
            Transport(n) => Ok(Transport(n - 1)),
            Closure(env, e) => match e {
                T::Lam(id, _, body) => {
                    let mut scope = (*env).clone();
                    scope.insert(id, Rc::new(x));
                    self.eval(&scope, &body)
                }
                T::Case(arms) => {
                    for (pat, rhs) in arms {
                        let mut bindings = vec![];
                        if matches_pattern(&pat, &x, &mut bindings) {
                            let mut result = self.eval(&env, &rhs)?;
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
                let hidden = self.layouts.get(&c).is_some_and(|mask| !mask[args.len()]);
                args.push(if hidden { Implicit(Box::new(x)) } else { x });
                Ok(Ctor(c, k - 1, args))
            }
            Builtin(n, mut args) => {
                // A right fold often hands listCons the only reference to its
                // growing tail. Prepend in place then, copy only on sharing.
                if n == "listCons" && args.len() == 2 {
                    let Seq(mut tail) = x else {
                        bail!("expected list tail")
                    };
                    Rc::make_mut(&mut tail).push_front(args.pop().unwrap());
                    return Ok(Seq(tail));
                }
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
                    ("linuxX86_64", [arity, functions]) => native::compile(arity, functions),
                    ("imageChunks", [Image(image, _)]) => Ok(native::chunks(image)),
                    ("drv" | "package", [r]) => {
                        let Seq(vs) = r.field("args")? else {
                            bail!("expected args list")
                        };
                        let env = if let Ok(Rec(vars)) = r.field("env") {
                            vars.iter()
                                .map(|(k, v)| Ok((k.clone(), v.text()?)))
                                .collect::<Result<_>>()?
                        } else {
                            BTreeMap::new()
                        };
                        let d = Derivation {
                            sha256: r.field("sha256").ok().map(|v| v.plain()).transpose()?,
                            env,
                            name: r.field("name")?.plain()?,
                            system: r.field("system")?.plain()?,
                            builder: r.field("builder")?.text()?,
                            args: vs.iter().map(Value::text).collect::<Result<_>>()?,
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
                    ("#lookup", [r, k]) => {
                        let mut fields = vec![Implicit(Box::new(Erased))];
                        match r.field(&k.plain()?) {
                            Ok(v) => {
                                fields.push(v);
                                Ok(Ctor("Some".into(), 0, fields))
                            }
                            Err(_) => Ok(Ctor("None".into(), 0, fields)),
                        }
                    }
                    ("fst" | "snd", [Ctor(c, 0, parts)]) if c == "Pair" && parts.len() == 2 => {
                        Ok(parts[usize::from(n == "snd")].clone())
                    }
                    ("divide", [Nat(a), Nat(b), _]) | ("/", [Nat(a), Nat(b)]) => {
                        ensure!(*b != BigUint::default(), "division by zero");
                        Ok(Nat(a / b))
                    }
                    ("insert", [k, v, Rec(r)]) => {
                        let mut t = r.clone();
                        ensure!(
                            t.insert(k.plain()?, Rc::new(v.clone())).is_none(),
                            "field already exists"
                        );
                        Ok(Rec(t))
                    }
                    ("overlay" | "merge" | "override", [Rec(a), Rec(b)]) => {
                        let mut r = a.clone();
                        for (k, v) in b {
                            let old = r.insert(k.clone(), v.clone());
                            ensure!(n != "merge" || old.is_none(), "duplicate field {k}")
                        }
                        Ok(Rec(r))
                    }
                    ("foldList", [_, _, f, z, Seq(xs)]) => {
                        let mut acc = z.clone();
                        for v in xs.iter().rev() {
                            let g = self.apply(f.clone(), v.clone())?;
                            acc = self.apply(g, acc)?
                        }
                        Ok(acc)
                    }
                    ("foldNat", [_, z, f, Nat(k)]) => {
                        let mut acc = z.clone();
                        let mut i = BigUint::default();
                        while &i < k {
                            let g = self.apply(f.clone(), Nat(i.clone()))?;
                            acc = self.apply(g, acc)?;
                            i += 1u8
                        }
                        Ok(acc)
                    }
                    _ => Ok(Builtin(n, args)),
                }
            }
            Erased => Ok(Erased),
            _ => bail!("not a function"),
        }
    }
    // Execute the elaborated core, including inferred indices, not the untyped AST.
    fn eval(&mut self, env: &Locals, t: &T) -> Result<Value> {
        Ok(match t {
            T::Local(i, n) => env
                .get(i)
                .with_context(|| format!("unbound core local {n}"))?
                .as_ref()
                .clone(),
            T::Meta(_) => bail!("unresolved metavariable in checked term"),
            T::Ann(x, _) => self.eval(env, x)?,
            T::Const(n) => {
                if let Some(value) = self.globals.get(n) {
                    value.as_ref().clone()
                } else if let Some(layout) = self.layouts.get(n) {
                    Ctor(n.clone(), layout.len(), vec![])
                } else if n == "Pair" {
                    Ctor(n.clone(), 2, vec![])
                } else if n == "transport" || n == "rewrite" {
                    Transport(5) // carrier, endpoints, family, equality
                } else if n == "cast" {
                    Transport(3) // source type, destination type, equality
                } else if self.recursors.contains_key(n)
                    || matches!(
                        n.as_str(),
                        "fst"
                            | "snd"
                            | "drv"
                            | "insert"
                            | "merge"
                            | "overlay"
                            | "override"
                            | "linuxX86_64"
                            | "imageChunks"
                            | "listCons"
                            | "divide"
                            | "foldList"
                            | "foldNat"
                            | "+"
                            | "-"
                            | "*"
                            | "/"
                            | "=="
                            | "!="
                            | "#lookup"
                    )
                {
                    Builtin(n.clone(), vec![])
                } else {
                    Erased
                }
            }
            T::Lam(..) | T::Case(_) => Closure(Rc::new(env.clone()), t.clone()),
            T::App(f, xs) if matches!(&**f,T::Const(n) if n=="#concat") => {
                let mut parts = vec![];
                for x in xs {
                    parts.extend(self.eval(env, x)?.text()?)
                }
                Str(parts)
            }
            T::App(f, xs) => {
                let mut value = self.eval(env, f)?;
                for x in xs {
                    if matches!(value, Erased) {
                        return Ok(Erased);
                    }
                    // A type-level index may itself mention a derivation. It
                    // must not add a graph node just because it was inferred.
                    let arg = if matches!(value, Transport(1..)) {
                        Erased
                    } else {
                        self.eval(env, x)?
                    };
                    value = self.apply(value, arg)?;
                }
                value
            }
            T::Nat(n) => Nat(n.clone()),
            T::Text(s) => Str(vec![Part::Literal(s.clone())]),
            T::List(xs) => Seq(Rc::new(
                xs.iter()
                    .map(|x| self.eval(env, x))
                    .collect::<Result<_>>()?,
            )),
            T::Record(fs) => Rec(fs
                .iter()
                .map(|(k, v)| Ok((k.clone(), Rc::new(self.eval(env, v)?))))
                .collect::<Result<_>>()?),
            T::Proj(v, k) => self.eval(env, v)?.field(k)?,
            T::Pi(..) | T::Row(_) => Erased,
        })
    }
    fn run(&mut self, verified: &Verified) -> Result<Value> {
        let p = verified.program();
        self.layouts = verified.layouts().clone();
        self.recursors = verified.recursors().clone();
        let env = Locals::new();
        for item in &p.items {
            if let ItemKind::Def(n, _) = &item.kind {
                let x = self
                    .eval(&env, &verified.definitions()[n])
                    .with_context(|| format!("evaluating {n}"))?;
                self.globals.insert(n.clone(), Rc::new(x));
            }
        }
        if let Some(entry) = verified.entry() {
            let inputs = Rec(p
                .keys
                .iter()
                .map(|n| (n.clone(), Rc::new(Drv(Ref::Input(n.clone())))))
                .collect());
            self.globals.insert("#inputs".into(), Rc::new(inputs));
            self.eval(&env, entry)
        } else {
            Ok(self
                .globals
                .get("main")
                .context("missing main")?
                .as_ref()
                .clone())
        }
    }
}
fn equal(a: &Value, b: &Value) -> Result<bool> {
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
fn equal_items<'a>(
    xs: impl ExactSizeIterator<Item = &'a Value>,
    ys: impl ExactSizeIterator<Item = &'a Value>,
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
    let mut m = Machine::default();
    let Rec(r) = m.run(program)? else {
        bail!("main must return a record of derivations")
    };
    let outputs = r
        .iter()
        .map(|(k, v)| {
            let Drv(d) = v.as_ref() else {
                bail!("{k} is not a derivation")
            };
            Ok((k.clone(), d.clone()))
        })
        .collect::<Result<_>>()?;
    Ok(Graph {
        nodes: m.nodes,
        outputs,
    })
}
