//! Test-only experiments on replayed programs. No production hook or proof
//! authority. See docs/DEMAND.md for the scope of the comparison.
mod compare;
mod demand;
mod memory;
mod selective;
mod stack;
mod work;

use super::*;
use demand::{Demand, Operand};
use memory::{Args, Heap, Shared};
use naktam_core::compact::{SUCC, ZERO};
use naktam_kernel::Environment;
use selective::Hint;
use std::cell::Cell;
use work::Meter;

const DEPTHS: [usize; 6] = [0, 1, 4, 8, 12, 14];
const MAX_DEPTH: u32 = 14;
const EVAL_DEPTH: usize = 96;

fn lam(id: Id, body: Term) -> Term {
    Lam(id, "x".into(), Box::new(body))
}
fn var(id: Id) -> Term {
    Local(id, "x".into())
}
fn lit(n: u32) -> Term {
    Nat(n.into())
}

fn fixture() -> Environment {
    let mut base = Checker::default();
    base.prelude();
    let mut source = String::from(
        r#"
once : (Nat -> Nat) -> Nat -> Nat
once = f => x => f x
twice : (Nat -> Nat) -> Nat -> Nat
twice = f => x => f (f x)
keep : Nat -> Nat -> Nat
keep = x => y => x
left = keep 7
right = keep 9
skip : Nat -> Nat
skip = x => 4
take : Nat -> Nat
take = x => x
predecessor = foldNat 0 (i => acc => i) 8
"#,
    );
    for (name, step, start) in [
        ("linear", "once", "(x : Nat) => x"),
        ("repeat", "twice", "(x : Nat) => x"),
        ("change", "twice", "(x : Nat) => NatSucc x"),
    ] {
        for depth in DEPTHS {
            source.push_str(&format!(
                "{name}{depth} = foldNat ({start}) (i => {step}) {depth}\n"
            ));
        }
    }
    let program = bundled(&source).unwrap();
    let proposed = base.propose_library(&program).unwrap();
    base.kernel()
        .recheck_library(&proposed.submission(&program))
        .unwrap()
}

// A binding shares the captured chain. Count live bindings, not process RSS
// or bytes: these have different layouts from the kernel's syntax nodes.
type Scope<'a> = Option<Shared<Binding<'a>>>;
struct Binding<'a> {
    id: Id,
    value: Operand<'a>,
    outer: Scope<'a>,
    live: &'a Cell<usize>,
}
impl Drop for Binding<'_> {
    fn drop(&mut self) {
        self.live.set(self.live.get() - 1);
    }
}

struct Closure<'a> {
    id: Id,
    // A property of this capture, not just the lambda's source.
    hint: Cell<Hint>,
    name: &'a str,
    body: &'a Term,
    scope: Scope<'a>,
    // A single completed atomic call, per *closure*, not per lambda body.
    last: Cell<Option<Completed>>,
}

#[derive(Clone, Copy)]
struct Completed {
    input: Atom,
    output: Atom,
    body_cost: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum Head<'a> {
    Global(&'a str),
    Rigid(usize),
}

#[derive(Clone, Copy, PartialEq)]
enum Atom {
    Literal(u32),
    Rigid(usize),
}

#[derive(Clone)]
enum Value<'a> {
    Function(Shared<Closure<'a>>),
    Product(&'a Mode, Shared<Self>, Shared<Closure<'a>>),
    Number(u32),
    // Keep even a long run of successors over an open term compact.
    Shift(u32, Shared<Self>),
    Spine(Head<'a>, Args<'a>),
}

impl Value<'_> {
    fn atom(&self) -> Option<Atom> {
        match self {
            Self::Number(n) => Some(Atom::Literal(*n)),
            Self::Spine(Head::Rigid(i), args) if args.is_empty() => Some(Atom::Rigid(*i)),
            _ => None,
        }
    }

    fn from_atom(atom: Atom) -> Self {
        match atom {
            Atom::Literal(n) => Self::Number(n),
            Atom::Rigid(i) => Self::Spine(Head::Rigid(i), Args::default()),
        }
    }
}

#[derive(Debug, PartialEq)]
enum Stop {
    LiveLimit,
    AllocationLimit,
    WorkLimit,
    FrameLimit,
    EvalDepth,
    BetaLimit,
    ComparisonLimit,
    Unsupported,
}
type Outcome<T> = std::result::Result<T, Stop>;

struct Experiment<'a> {
    env: &'a Environment,
    live: &'a Cell<usize>,
    peak: usize,
    memo: bool,
    demand: Demand,
    probes: usize,
    forces: usize,
    reused: usize,
    deepest: usize,
    heap: Heap,
    trim_leaf: bool,
    work: Meter,
    eval_depth: usize,
    beta_limit: usize,
    beta: usize,
    hits: usize,
    comparisons: usize,
    next_rigid: usize,
}

impl<'a> Experiment<'a> {
    fn new(env: &'a Environment, live: &'a Cell<usize>, memo: bool) -> Self {
        Self {
            env,
            live,
            peak: 0,
            memo,
            demand: Demand::Strict,
            probes: 0,
            forces: 0,
            reused: 0,
            deepest: 0,
            heap: Heap::new(256 << 10, 16 << 20),
            trim_leaf: true,
            work: Meter::new(1_000_000),
            eval_depth: 0,
            beta_limit: 40_000,
            beta: 0,
            hits: 0,
            comparisons: 0,
            next_rigid: 0,
        }
    }

    // In all strategies foldNat is the actual checked prelude definition.
    fn eval(&mut self, t: &'a Term, scope: &Scope<'a>) -> Outcome<Value<'a>> {
        // A long chain of aliases or annotations doesn't need a single beta.
        if self.eval_depth >= EVAL_DEPTH {
            return Err(Stop::EvalDepth);
        }
        self.work.visit()?;
        self.eval_depth += 1;
        self.deepest = self.deepest.max(self.eval_depth);
        let result = self.eval_inner(t, scope);
        self.eval_depth -= 1;
        result
    }

    fn close(
        &mut self,
        id: Id,
        name: &'a str,
        body: &'a Term,
        scope: &Scope<'a>,
    ) -> Outcome<Shared<Closure<'a>>> {
        let hint = match self.demand {
            Demand::Selective | Demand::Refresh => self.predict(id, body, scope)?,
            _ => Hint::Unknown,
        };
        // Constant-time only: no unmetered free-variable traversal.
        let independent =
            matches!(body, Nat(_) | Const(_)) || matches!(body, Local(i, _) if *i == id);
        self.heap.alloc(Closure {
            id,
            hint: Cell::new(hint),
            name,
            body,
            scope: if self.trim_leaf && independent {
                None
            } else {
                scope.clone()
            },
            last: Cell::new(None),
        })
    }

    fn lookup<'s>(&mut self, id: Id, mut scope: &'s Scope<'a>) -> Outcome<&'s Operand<'a>> {
        while let Some(binding) = scope {
            self.work.visit()?;
            if binding.id == id {
                return Ok(&binding.value);
            }
            scope = &binding.outer;
        }
        Err(Stop::Unsupported)
    }

    fn constant(n: &'a str) -> Option<Value<'a>> {
        match n {
            ZERO => Some(Value::Number(0)),
            "Nat" | "Type" | "Prop" | "Bool" | "=" | SUCC | "recNat" => {
                Some(Value::Spine(Head::Global(n), Args::default()))
            }
            _ => None,
        }
    }

    fn eval_inner(&mut self, t: &'a Term, scope: &Scope<'a>) -> Outcome<Value<'a>> {
        match t {
            Nat(n) => Ok(Value::Number(n.try_into().map_err(|_| Stop::Unsupported)?)),
            Pi(mode, id, name, domain, range) => {
                let domain = self.eval(domain, scope)?;
                Ok(Value::Product(
                    mode,
                    self.heap.alloc(domain)?,
                    self.close(*id, name, range, scope)?,
                ))
            }
            Ann(x, _) => self.eval(x, scope),
            Const(n) => match Self::constant(n) {
                Some(v) => Ok(v),
                None => self.eval(self.env.defs.get(n).ok_or(Stop::Unsupported)?, &None),
            },
            Local(id, _) => {
                let operand = self.lookup(*id, scope)?;
                self.force(operand)
            }
            Lam(id, name, body) => Ok(Value::Function(self.close(*id, name, body, scope)?)),
            App(f, args) => {
                let mut head = self.eval(f, scope)?;
                for x in args {
                    head = match head {
                        Value::Function(f) if self.delays(&f)? => {
                            self.work.visit()?;
                            let arg = self.suspend(x, scope)?;
                            self.call(&f, arg)
                        }
                        head => {
                            let arg = self.eval(x, scope)?;
                            self.apply(head, arg)
                        }
                    }?;
                }
                Ok(head)
            }
            _ => Err(Stop::Unsupported),
        }
    }

    fn bind(&mut self, f: &Closure<'a>, arg: Operand<'a>) -> Outcome<Scope<'a>> {
        self.live.set(self.live.get() + 1);
        let inner = self.heap.alloc(Binding {
            id: f.id,
            value: arg,
            outer: f.scope.clone(),
            live: self.live,
        })?;
        self.peak = self.peak.max(self.live.get());
        Ok(Some(inner))
    }

    fn enter(&mut self, f: &Closure<'a>, arg: Operand<'a>) -> Outcome<Value<'a>> {
        let scope = self.bind(f, arg)?;
        self.eval(f.body, &scope)
    }

    fn charge_beta(&mut self) -> Outcome<()> {
        if self.beta >= self.beta_limit {
            return Err(Stop::BetaLimit);
        }
        self.beta += 1;
        Ok(())
    }

    fn call(&mut self, f: &Closure<'a>, arg: Operand<'a>) -> Outcome<Value<'a>> {
        self.charge_beta()?;
        self.enter(f, arg)
    }

    fn successor(&self, arg: Value<'a>) -> Outcome<Value<'a>> {
        match arg {
            Value::Number(x) => Ok(Value::Number(x.checked_add(1).ok_or(Stop::Unsupported)?)),
            Value::Spine(..) => Ok(Value::Shift(1, self.heap.alloc(arg)?)),
            Value::Shift(n, base) => Ok(Value::Shift(
                n.checked_add(1).ok_or(Stop::Unsupported)?,
                base,
            )),
            _ => Err(Stop::Unsupported),
        }
    }

    fn apply(&mut self, f: Value<'a>, arg: Value<'a>) -> Outcome<Value<'a>> {
        self.work.visit()?;
        match f {
            Value::Function(f) => {
                let key = if self.memo { arg.atom() } else { None };
                if let Some(hit) = f.last.get()
                    && Some(hit.input) == key
                {
                    self.work.charge(hit.body_cost)?;
                    self.hits += 1;
                    return Ok(Value::from_atom(hit.output));
                }
                let before = self.work.spent;
                let result = self.call(&f, Operand::Ready(arg))?;
                if let (Some(input), Some(output)) = (key, result.atom()) {
                    // Include nested cache debits, not just physical visits.
                    f.last.set(Some(Completed {
                        input,
                        output,
                        body_cost: self.work.spent - before,
                    }));
                }
                Ok(result)
            }
            Value::Spine(Head::Global(SUCC), args) if args.is_empty() => self.successor(arg),
            Value::Spine(Head::Global("recNat"), args)
                if args.len() == 3 && !matches!(arg, Value::Spine(..)) =>
            {
                let Value::Number(n @ 0..=MAX_DEPTH) = arg else {
                    // Do not misclassify a successor of a rigid as stuck.
                    return Err(Stop::Unsupported);
                };
                let mut acc = args[1].clone();
                for i in 0..n {
                    self.work.visit()?;
                    let next = self.apply(args[2].clone(), Value::Number(i))?;
                    acc = self.apply(next, acc)?;
                }
                Ok(acc)
            }
            Value::Spine(head, args) => Ok(Value::Spine(head, args.append(&self.heap, arg)?)),
            _ => Err(Stop::Unsupported),
        }
    }
}

// Only the fixture's Nat and Nat -> Nat captures. Emit a checked let, not a
// tree substitution: copies of one lambda may reuse the same binder IDs.
// The captured argument is outside the new binder and occurs exactly once.
fn readback(value: &Value<'_>) -> Outcome<Term> {
    match value {
        Value::Number(n) => Ok(Nat((*n).into())),
        Value::Function(f) => {
            let mut term = Lam(f.id, f.name.into(), Box::new(f.body.clone()));
            let mut scope = &f.scope;
            while let Some(binding) = scope {
                if term.free(binding.id) {
                    let Operand::Ready(value) = &binding.value else {
                        return Err(Stop::Unsupported);
                    };
                    let arg = readback(value)?;
                    let arg = if matches!(value, Value::Function(_)) {
                        arg.annotated(arrow(c("Nat"), c("Nat")))
                    } else {
                        arg
                    };
                    term = Lam(binding.id, "capture".into(), Box::new(term)).app(arg);
                }
                scope = &binding.outer;
            }
            Ok(term)
        }
        _ => Err(Stop::Unsupported),
    }
}

fn nodes(t: &Term) -> usize {
    let mut count = 1;
    t.children(|x| count += nodes(x));
    count
}

#[test]
fn closure_costs() {
    let env = fixture();
    let live = Cell::new(0);
    let mut kernel = naktam_kernel::Kernel::new(&env, env.globals.clone());
    eprintln!("case depth tree lets retained peak setup_beta plain_beta memo_beta hits");
    for name in ["linear", "repeat", "change"] {
        for n in DEPTHS {
            let term = &env.defs[&format!("{name}{n}")];
            let expanded = env.nf(term);
            assert!(matches!(expanded, Lam(..)));
            let tree = nodes(&expanded);
            assert!(!expanded.references_global("recNat"));
            let expected = if name == "change" { 4 + (1 << n) } else { 4 };
            // Applying the expanded function costs much more than exposing
            // its lambda. Compare literal results only where they fit.
            if n <= 8 {
                let call = term.clone().app(Nat(4u8.into()));
                assert_eq!(env.nf(&call), Nat(expected.into()));
            }
            let mut lets = 0;
            let mut run = |memo| {
                let mut m = Experiment::new(&env, &live, memo);
                let f = m.eval(term, &None).unwrap();
                if !memo {
                    let shared = readback(&f).unwrap();
                    lets = nodes(&shared);
                    assert!(lets <= 12 * n + 4);
                    assert!(shared.closed());
                    kernel.reserve(highest(&shared)).unwrap();
                    kernel.check(&shared, &arrow(c("Nat"), c("Nat"))).unwrap();
                    // Compare every suspended body, not merely one sample
                    // application. Don't format a huge tree on failure.
                    assert!(env.nf(&shared) == expanded, "readback: {name}{n}");
                }
                assert_eq!(live.get(), n);
                let setup = m.beta;
                assert_eq!(setup, 3 + 2 * n);
                let result = m.apply(f, Value::Number(4)).unwrap();
                assert!(matches!(result, Value::Number(value) if value == expected));
                assert_eq!(live.get(), 0);
                assert!(m.peak <= 2 * n + 3);
                (m.peak, setup, m.beta - setup, m.hits)
            };
            let (peak, setup, plain, _) = run(false);
            let (_, _, cached, hits) = run(true);
            eprintln!("{name} {n} {tree} {lets} {n} {peak} {setup} {plain} {cached} {hits}");
            assert_eq!(
                plain,
                if name == "linear" {
                    n + 1
                } else {
                    (2 << n) - 1
                }
            );
            assert_eq!(cached, if name == "repeat" { n + 1 } else { plain });
            assert_eq!(hits, if name == "repeat" { n } else { 0 });
        }
    }
}

#[test]
fn memo_entries_belong_to_captures_and_completed_calls_only() {
    let env = fixture();
    let live = Cell::new(0);
    let mut m = Experiment::new(&env, &live, true);
    let pred = &env.defs["predecessor"];
    assert_eq!(
        readback(&m.eval(pred, &None).unwrap()).unwrap(),
        env.nf(pred)
    );
    // Same lambda code and input, different captured values.
    let left = m.eval(&env.defs["left"], &None).unwrap();
    let right = m.eval(&env.defs["right"], &None).unwrap();
    for (f, expected) in [(left.clone(), 7), (right, 9), (left, 7)] {
        assert!(matches!(m.apply(f, Value::Number(1)), Ok(Value::Number(n)) if n == expected));
    }
    assert_eq!(m.hits, 1);
    assert_eq!(live.get(), 0);

    // A completed inner application may be reusable, never a partial outer
    // one. Here the changing inputs also prevent any reuse between calls.
    let f = m.eval(&env.defs["change14"], &None).unwrap();
    m.beta_limit = m.beta + 4096;
    assert!(matches!(
        m.apply(f.clone(), Value::Number(4)),
        Err(Stop::BetaLimit)
    ));
    assert_eq!(m.beta, m.beta_limit);
    assert_eq!(live.get(), 14);
    assert!(matches!(m.apply(f, Value::Number(4)), Err(Stop::BetaLimit)));
    assert_eq!(live.get(), 0);
}
