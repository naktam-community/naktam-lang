// Runtime linked into a native continuation, not into the evaluator. This file
// plus natural.rs and graph.rs have no dependencies outside the Rust sysroot.
#![allow(dead_code, unused_variables, unused_imports)]
mod product;
use std::{
    cell::OnceCell,
    collections::{BTreeMap, BTreeSet, VecDeque},
    env, fs,
    rc::Rc,
};

type Env = BTreeMap<u32, V>;
type Code = u64;
// None suspends a branch. Only independent siblings can keep stepping;
// the outer run submits their combined read frontier once.
type Pending = Vec<Artifact>;
type Step = dyn Fn(&mut Pending) -> Option<V>;
#[derive(Clone)]
enum V {
    Unit,
    Lazy(Rc<(OnceCell<V>, Env, Code)>),
    Function(u8, Rc<dyn Fn(V) -> V>),
    Hidden(Rc<V>),
    Tag(&'static str, Vec<V>),
    KnownMap(Rc<BTreeMap<String, V>>),
    Number(Natural),
    Sequence(Rc<VecDeque<V>>),
    Cons(Rc<Prefix>),
    // A read produces List Nat, but a snapshot need not allocate a V per
    // byte. Only materialize the list when a list operation inspects it.
    Octets(Rc<Vec<u8>>),
    Text(String, Vec<Artifact>),
    Object(Artifact),
    // Keep the pure spine inspectable. Planning a workspace never invokes
    // a Step, even if a continuation would attempt a read or another job.
    Return(Rc<V>),
    BindJob(Rc<(V, V)>),
    LocalStep(Rc<Vec<V>>),
    StaticStep(Rc<Frame>),
    Job(Rc<Step>),
}
use V::*;
fn delayed(e: &Env, f: Code) -> V {
    Lazy(Rc::new((OnceCell::new(), e.clone(), f)))
}
fn force(v: &V) -> V {
    match v {
        Lazy(cell) => cell
            .0
            .get_or_init(|| force(&invoke(cell.2, &cell.1)))
            .clone(),
        x => x.clone(),
    }
}
fn function(f: impl Fn(V) -> V + 'static) -> V {
    Function(0, Rc::new(f))
}
fn lambda(e: Env, id: u32, mask: u8, f: Code) -> V {
    Function(
        mask,
        Rc::new(move |v| {
            let mut e = e.clone();
            e.insert(id, v);
            invoke(f, &e)
        }),
    )
}
fn apply(f: V, x: V) -> V {
    match force(&f) {
        Function(_, f) => f(x),
        Unit => Unit,
        _ => panic!("not a function"),
    }
}
fn unused(v: &V, n: u8) -> bool {
    matches!(v, Function(mask,_) if mask & (1<<n)!=0)
}
fn transport(n: usize) -> V {
    function(move |x| if n == 0 { force(&x) } else { transport(n - 1) })
}
fn map_bindings(v: &V) -> Rc<BTreeMap<String, V>> {
    let KnownMap(r) = force(v) else {
        panic!("expected known map")
    };
    r
}
// Decode cell labels without forcing values. Each consumer decides what to demand.
fn row_fields(row: &V) -> BTreeMap<String, V> {
    let Tag("#product.Wrap", xs) = row else {
        panic!("expected a row product")
    };
    let mut fields = BTreeMap::new();
    let mut pending = vec![&xs[2]];
    while let Some(cell) = pending.pop() {
        match cell {
            Tag("#product.Nil", _) => (),
            Tag("#product.Join", args) => pending.extend([&args[2], &args[3]]),
            Tag("#product.Cons" | "#product.Prove", args) => {
                let Hidden(key) = &args[0] else {
                    panic!("missing cell label")
                };
                assert!(fields.insert(plain(key), args[3].clone()).is_none());
                pending.push(&args[4]);
            }
            _ => panic!("invalid row product"),
        }
    }
    fields
}
fn list(xs: Vec<V>) -> V {
    Sequence(Rc::new(xs.into()))
}
// A closure can still own the old tail at every ListCons. Copy-on-write
// on the whole deque therefore copied the entire framed payload per byte.
// Share prepends, keeping literal lists and packed input as flat suffixes.
struct Prefix {
    head: V,
    tail: V,
}
impl Drop for Prefix {
    fn drop(&mut self) {
        // Release long unique spines iteratively. Stop at a shared suffix.
        while let Cons(link) = std::mem::replace(&mut self.tail, Unit) {
            let Ok(mut next) = Rc::try_unwrap(link) else {
                break;
            };
            self.tail = std::mem::replace(&mut next.tail, Unit);
        }
    }
}
fn items(v: &V) -> Rc<VecDeque<V>> {
    match force(v) {
        Sequence(xs) => xs,
        Octets(xs) => Rc::new(xs.iter().copied().map(num).collect()),
        Cons(first) => {
            let mut xs = VecDeque::new();
            let mut link = &first;
            loop {
                xs.push_back(link.head.clone());
                match &link.tail {
                    Cons(next) => link = next,
                    tail => {
                        xs.extend(items(tail).iter().cloned());
                        return Rc::new(xs);
                    }
                }
            }
        }
        _ => panic!("expected list"),
    }
}
fn text(x: &str) -> V {
    Text(x.into(), vec![])
}
fn plain(v: &V) -> String {
    let Text(s, refs) = force(v) else {
        panic!("expected Text")
    };
    assert!(refs.is_empty(), "expected context-free text");
    s
}
fn concat(xs: Vec<V>) -> V {
    let mut out = String::new();
    let mut refs = vec![];
    for x in xs {
        let Text(s, ctx) = force(&x) else {
            panic!("expected Text")
        };
        out += &s;
        refs.extend(ctx);
    }
    Text(out, refs)
}
fn boolean(b: bool) -> V {
    Tag(if b { "True" } else { "False" }, vec![])
}
fn constructor(k: &'static str, mask: &'static [u8], args: Vec<V>) -> V {
    if args.len() == mask.len() {
        return match k {
            "NatZero" => num(0),
            "NatSucc" => Number(nat(&args[0]).add(&one())),
            "ListNil" => list(vec![]),
            "ListCons" => Cons(Rc::new(Prefix {
                head: force(&args[1]),
                tail: force(&args[2]),
            })),
            _ => Tag(k, args),
        };
    }
    function(move |x| {
        let mut a = args.clone();
        let x = match product::slot(k, a.len()) {
            product::Slot::Index => Unit,
            product::Slot::Field => x,
            product::Slot::Ordinary => force(&x),
        };
        a.push(if mask[a.len()] != 0 {
            x
        } else {
            Hidden(Rc::new(x))
        });
        constructor(k, mask, a)
    })
}
struct Layout {
    rec: bool,
    implicit: usize,
    index: usize,
    branches: Vec<(&'static str, Vec<usize>)>,
}
fn eliminator(r: Rc<Layout>, args: Vec<V>) -> V {
    function(move |x| {
        if args.len() == r.index {
            return eliminate(
                &r,
                &args[r.implicit..r.implicit + r.branches.len()],
                force(&x),
            );
        }
        let mut a = args.clone();
        a.push(x);
        eliminator(r.clone(), a)
    })
}
fn eliminate(r: &Layout, h: &[V], x: V) -> V {
    match x {
        Number(n) => {
            assert_eq!(r.branches[0].0, "NatZero");
            if n == zero() {
                return force(&h[0]);
            }
            let step = force(&h[1]);
            if r.rec && unused(&step, 1) {
                return apply(apply(step, Number(n.sub(&one()))), Unit);
            }
            let mut i = zero();
            let mut acc = force(&h[0]);
            while i != n {
                let f = if r.rec {
                    apply(step.clone(), Number(i.clone()))
                } else {
                    step.clone()
                };
                acc = apply(f, acc);
                i = i.add(&one());
            }
            acc
        }
        Sequence(_) | Octets(_) | Cons(_) => {
            assert_eq!(r.branches[0].0, "ListNil");
            if let Cons(link) = &x {
                let step = force(&h[1]);
                if r.rec && unused(&step, 2) {
                    return apply(
                        apply(apply(step, link.head.clone()), link.tail.clone()),
                        Unit,
                    );
                }
            }
            let xs = items(&x);
            let Some(head) = xs.front() else {
                return force(&h[0]);
            };
            let step = force(&h[1]);
            if r.rec && unused(&step, 2) {
                return apply(
                    apply(
                        apply(step, head.clone()),
                        list(xs.iter().skip(1).cloned().collect()),
                    ),
                    Unit,
                );
            }
            let mut acc = force(&h[0]);
            let mut tail = Rc::new(VecDeque::new());
            for x in xs.iter().rev() {
                let mut f = apply(step.clone(), x.clone());
                if r.rec {
                    f = apply(f, Sequence(tail.clone()));
                }
                acc = apply(f, acc);
                if r.rec {
                    Rc::make_mut(&mut tail).push_front(x.clone());
                }
            }
            acc
        }
        Tag(k, fields) => {
            let i = r
                .branches
                .iter()
                .position(|b| b.0 == k)
                .expect("invalid constructor");
            let mut f = force(&h[i]);
            let mut hypotheses = vec![];
            let mut j = 0;
            for x in fields.into_iter().skip(r.implicit - 1) {
                if let Hidden(v) = x {
                    f = apply(f, (*v).clone());
                    continue;
                }
                let child = r.branches[i].1.contains(&j);
                j += 1;
                if r.rec && child {
                    hypotheses.push(x.clone());
                }
                f = apply(
                    f,
                    if !r.rec && child {
                        eliminate(r, h, x)
                    } else {
                        x
                    },
                );
            }
            for x in hypotheses {
                let ih = if unused(&f, 0) {
                    Unit
                } else {
                    eliminate(r, h, x)
                };
                f = apply(f, ih);
            }
            f
        }
        _ => panic!("invalid scrutinee"),
    }
}
#[derive(Clone, Copy)]
struct PairPlan {
    both_empty: bool,
    left_empty: bool,
    right_empty: bool,
    mismatch: bool,
}
#[derive(Clone, Copy)]
enum OpList {
    Pairs(PairPlan),
    Lengths(PairPlan),
}
fn comparison(op: OpList, args: Vec<V>) -> V {
    let (len, p) = match op {
        OpList::Pairs(p) => (4, p),
        OpList::Lengths(p) => (3, p),
    };
    if args.len() < len {
        return function(move |x| {
            let mut a = args.clone();
            a.push(x);
            comparison(op, a)
        });
    }
    let a = items(&args[len - 2]);
    let b = items(&args[len - 1]);
    if len == 4 {
        for (x, y) in a.iter().zip(b.iter()) {
            if !matches!(
                apply(apply(args[1].clone(), x.clone()), y.clone()),
                Tag("True", _)
            ) {
                return boolean(p.mismatch);
            }
        }
    }
    boolean(if a.len() < b.len() {
        p.left_empty
    } else if a.len() > b.len() {
        p.right_empty
    } else {
        p.both_empty
    })
}
fn bytes(data: &[u8]) -> V {
    list(data.iter().map(|b| num(*b)).collect())
}
fn octets(v: &V) -> Option<Vec<u8>> {
    match force(v) {
        Octets(xs) => Some((*xs).clone()),
        Sequence(_) | Cons(_) => items(v).iter().map(|x| nat(x).byte()).collect(),
        _ => panic!("expected list"),
    }
}
fn run(m: &V) -> V {
    let mut pending = Pending::new();
    match step_job(m, &mut pending) {
        Some(value) => force(&value),
        None => resume(pending),
    }
}
// Bind keeps a pure payload suspended until the continuation needs it.
fn step_job(m: &V, pending: &mut Pending) -> Option<V> {
    match force(m) {
        Return(x) => Some((*x).clone()),
        BindJob(pair) => {
            let value = step_job(&pair.0, pending)?;
            step_job(&apply(pair.1.clone(), value), pending)
        }
        LocalStep(args) => Some(perform_local(&args)),
        Job(f) => f(pending),
        _ => panic!("expected Build"),
    }
}
fn immediate(f: impl Fn() -> V + 'static) -> V {
    Job(Rc::new(move |_| Some(f())))
}
fn pure(x: V) -> V {
    Return(Rc::new(x))
}
// Report user-facing failures without invoking the runtime panic hook.
fn builder_error(message: impl std::fmt::Display) -> ! {
    eprintln!("naktam builder: {message}");
    std::process::exit(1);
}
fn failed(msg: &str) -> V {
    let s = msg.to_string();
    immediate(move || builder_error(format_args!("build failed: {s}")))
}
fn read(v: V, binary: bool) -> V {
    Job(Rc::new(move |pending| {
        let path = readable(artifact(&v), pending)?;
        let data = fs::read(&path).unwrap_or_else(|e| panic!("cannot read {path}: {e}"));
        Some(if binary {
            Octets(Rc::new(data))
        } else {
            text(std::str::from_utf8(&data).expect("invalid UTF-8"))
        })
    }))
}
fn member(root: V, parts: V) -> V {
    let parts = items(&parts).iter().map(plain).collect::<Vec<_>>();
    Job(Rc::new(move |pending| {
        assert!(!LIVE.get(), "load dependencies before opening a workspace");
        let path = readable(artifact(&root), pending)?;
        Some(Octets(Rc::new(read_member(Path::new(&path), &parts))))
    }))
}
fn bind(m: V, k: V) -> V {
    BindJob(Rc::new((m, k)))
}
fn both(a: V, b: V) -> V {
    Job(Rc::new(move |pending| {
        // Do not short-circuit on a blocked left branch, or force pure fields.
        let left = step_job(&a, pending);
        let right = step_job(&b, pending);
        Some(product::pair(
            left?,
            right?,
            Tag,
            |x| Hidden(Rc::new(x)),
            text,
            Unit,
        ))
    }))
}
include!("../../../native/src/abi.rs");
macro_rules! runtime_tags {
    ($($name:ident),*) => {
        #[derive(Clone, Copy)]
        enum Op { $($name),* }
        const HOSTS:&[Op]=&[$(Op::$name),*];
    };
}
host_tags!(runtime_tags);
fn host(op: Op, slots: &'static [u8], args: Vec<V>) -> V {
    if let Some((&explicit, rest)) = slots.split_first() {
        return function(move |x| {
            let mut a = args.clone();
            if explicit != 0 {
                a.push(if matches!(op, Op::Pure) { x } else { force(&x) });
            }
            host(op, rest, a)
        });
    }
    use Op::*;
    match (op, args.as_slice()) {
        (Pure, [x]) => pure(x.clone()),
        (Bind, [m, k]) => bind(m.clone(), k.clone()),
        (FailBuild, [s]) => failed(&plain(s)),
        (Independent, [a, b]) => both(a.clone(), b.clone()),
        (ReadText | ReadBytes, [x]) => read(x.clone(), matches!(op, ReadBytes)),
        (PersistText | PersistBytes, [m]) => persist(m.clone(), matches!(op, PersistBytes)),
        (Utf8Bytes, [x]) => bytes(plain(x).as_bytes()),
        (DecodeUtf8, [xs]) => match octets(xs).and_then(|b| String::from_utf8(b).ok()) {
            None => Tag("Nothing", vec![Unit]),
            Some(s) => Tag("Just", vec![Unit, text(&s)]),
        },
        (Concat, [xs]) => concat(items(xs).iter().cloned().collect()),
        (HasPrefix, [prefix, x]) => boolean(plain(x).starts_with(&plain(prefix))),
        (Render, [x]) => render(x.clone()),
        (Output, [d, k]) => Object(artifact(d).select(plain(k))),
        (Node, _) => node(&args),
        (Workspace, _) => dynamic_workspace(args),
        (Probe, [r, k, _, yes, no]) => match map_bindings(r).get(&plain(k)) {
            Some(x) => apply(yes.clone(), x.clone()),
            None => apply(no.clone(), Unit),
        },
        (Replace, [a, b]) => {
            let mut r = map_bindings(a);
            for (key, value) in row_fields(b) {
                *Rc::make_mut(&mut r)
                    .get_mut(&key)
                    .expect("missing map binding") = value;
            }
            KnownMap(r)
        }
        _ => panic!("unsupported native operation"),
    }
}
fn data(v: &V, binary: bool) -> Vec<u8> {
    if binary {
        octets(v).expect("byte outside 0..255")
    } else {
        let Text(s, _) = force(v) else {
            panic!("expected text")
        };
        s.into_bytes()
    }
}
enum Product {
    Commands,
    InferredWorker,
    Worker,
    Workspace,
    Exports,
    Text,
    Bytes,
}
fn main() {
    std::panic::set_hook(Box::new(|failure| {
        eprintln!("naktam builder: {failure}");
        std::process::exit(1);
    }));
    if matches!(product(), Product::InferredWorker) {
        run_inferred_worker();
        return;
    }
    if matches!(product(), Product::Commands) {
        LIVE.set(true);
        run_commands();
        return;
    }
    if matches!(product(), Product::Worker) {
        run_worker();
        return;
    }
    if matches!(product(), Product::Workspace) {
        LIVE.set(true);
    }
    assert_eq!(
        env::args_os().len() as u64,
        bridge::arity() + 1,
        "native argument count mismatch"
    );
    let value = run(&invoke(0, &Env::new()));
    match product() {
        Product::Workspace => finish_workspace(value),
        Product::Exports => publish(value),
        kind => {
            let binary = matches!(kind, Product::Bytes);
            if env::var_os("naktamClient").is_some() {
                submit(store_value(&result_name(), &value, binary));
            } else {
                fs::write(var("out"), data(&value, binary)).unwrap();
            }
        }
    }
}

include!("natural.rs");
#[path = "../../../core/src/objects.rs"]
mod objects;
include!("graph.rs");
include!("worker.rs");
include!("workspace.rs");
mod bridge;
use bridge::{invoke, product};

include!("capture.rs");
