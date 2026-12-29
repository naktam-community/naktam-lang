//! Fixed-width ABI between Cranelift code and the embedded runtime.
#![allow(non_snake_case)]
use super::*;
use std::arch::global_asm;

global_asm!(
    ".pushsection .nkcode,\"ax\",@progbits",
    ".globl nkcode",
    "nkcode: .byte 0",
    ".popsection",
    ".pushsection .nkdata,\"a\",@progbits",
    ".globl nkdata",
    "nkdata: .byte 0",
    ".popsection"
);
unsafe extern "C" {
    static nkcode: u8;
    static nkdata: u8;
}
type Entry = extern "C" fn(u64, u64) -> u64;
type Helper = extern "C" fn(u64, u64, u64, u64) -> u64;
macro_rules! table { ($($name:ident),*) => { static HELPERS:&[Helper]=&[$($name),*]; }; }
helpers!(table);

// Only generated code calls these helpers. Each non-borrowed handle has
// exactly one consumer. Shared payloads use Rc, never foreign enum layouts.
fn give<T>(x: T) -> u64 {
    Box::into_raw(Box::new(x)) as u64
}
fn take<T>(x: u64) -> T {
    unsafe { *Box::from_raw(x as *mut T) }
}
fn val(x: u64) -> V {
    take(x)
}
fn vecs(x: u64) -> Vec<V> {
    take(x)
}
fn word(offset: u64) -> u64 {
    unsafe {
        (&raw const nkdata)
            .wrapping_add(offset as usize)
            .cast::<u64>()
            .read_unaligned()
    }
}
fn blob(at: u64) -> &'static [u8] {
    unsafe {
        std::slice::from_raw_parts(
            (&raw const nkdata).wrapping_add(at as usize + 8),
            word(at) as usize,
        )
    }
}
fn string(at: u64) -> &'static str {
    std::str::from_utf8(blob(at)).unwrap()
}
pub(super) fn arity() -> u64 {
    word(0) >> 8
}
pub(super) fn product() -> Product {
    match word(0) & 255 {
        0 => Product::Exports,
        1 => Product::Text,
        2 => Product::Bytes,
        3 => Product::Workspace,
        4 => Product::Worker,
        5 => Product::InferredWorker,
        6 => Product::Commands,
        _ => unreachable!(),
    }
}
pub(super) fn invoke(id: u64, e: &Env) -> V {
    let address = (&raw const nkcode).wrapping_add(word(8 + 8 * id) as usize);
    let entry: Entry = unsafe { std::mem::transmute(address) };
    val(entry(e as *const Env as u64, HELPERS.as_ptr() as u64))
}
thread_local! {
    static GLOBALS:RefCell<BTreeMap<u64,V>>=RefCell::new(BTreeMap::new());
    static ARGS:Vec<String>=env::args().skip(1).collect();
}
// The shared list in abi.rs sets the order, independent of Rust layouts.
extern "C" fn Unit(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(V::Unit)
}
extern "C" fn Number(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(number(string(a)))
}
extern "C" fn Text(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(text(string(a)))
}
extern "C" fn Apply(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(apply(val(a), val(b)))
}
extern "C" fn Lambda(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(lambda(take(a), b as u32, c as u8, d))
}
extern "C" fn Delay(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(delayed(&take(a), b))
}
extern "C" fn Global(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give({
        GLOBALS
            .with_borrow(|g| g.get(&a).cloned())
            .unwrap_or_else(|| {
                let v = invoke(a, &Env::new());
                GLOBALS.with_borrow_mut(|g| g.insert(a, v.clone()));
                v
            })
    })
}
extern "C" fn Lookup(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(force(&unsafe { &*(a as *const Env) }[&(b as u32)]))
}
extern "C" fn Environment(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(if a == 0 {
        Env::new()
    } else {
        unsafe { &*(a as *const Env) }.clone()
    })
}
extern "C" fn Extend(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give({
        let mut e: Env = take(a);
        e.insert(b as u32, val(c));
        e
    })
}
extern "C" fn Vector(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(Vec::<V>::new())
}
extern "C" fn Push(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give({
        let mut xs = vecs(a);
        xs.push(val(b));
        xs
    })
}
extern "C" fn List(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(list(vecs(a)))
}
extern "C" fn EmptyMap(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(V::KnownMap(Rc::default()))
}
extern "C" fn MapInsert(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give({
        let V::KnownMap(mut r) = val(a) else {
            unreachable!()
        };
        Rc::make_mut(&mut r).insert(string(b).to_owned(), val(c));
        V::KnownMap(r)
    })
}
extern "C" fn Hidden(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(V::Hidden(Rc::new(val(a))))
}
extern "C" fn Constructor(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(constructor(string(a), blob(b), vecs(c)))
}
extern "C" fn Layout(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(super::Layout {
        rec: a != 0,
        implicit: b as usize,
        index: c as usize,
        branches: vec![],
    })
}
extern "C" fn Branch(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give({
        let mut layout: super::Layout = take(a);
        let children = blob(c)
            .chunks_exact(8)
            .map(|n| usize::from_le_bytes(n.try_into().unwrap()))
            .collect();
        layout.branches.push((string(b), children));
        layout
    })
}
extern "C" fn Eliminate(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(eliminator(Rc::new(take(a)), vecs(b)))
}
extern "C" fn Transport(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(transport(a as usize))
}
extern "C" fn Host(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(host(HOSTS[a as usize], blob(b), vecs(c)))
}
extern "C" fn Arithmetic(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(arithmetic(
        match a {
            0 => super::Arithmetic::Add,
            1 => super::Arithmetic::Subtract,
            2 => super::Arithmetic::Multiply,
            3 => super::Arithmetic::Quotient,
            _ => unreachable!(),
        },
        vecs(b),
    ))
}
extern "C" fn Comparison(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give({
        let p = PairPlan {
            both_empty: b & 1 != 0,
            left_empty: b & 2 != 0,
            right_empty: b & 4 != 0,
            mismatch: b & 8 != 0,
        };
        comparison(
            if a == 0 {
                OpList::Pairs(p)
            } else {
                OpList::Lengths(p)
            },
            vecs(c),
        )
    })
}
extern "C" fn Capture(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(capture(a as usize))
}
extern "C" fn Render(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(render(val(a)))
}
extern "C" fn Concat(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(concat(vecs(a)))
}
extern "C" fn Pure(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(pure(val(a)))
}
extern "C" fn Failed(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(failed(string(a)))
}
extern "C" fn Read(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(read(val(a), b != 0))
}
extern "C" fn ReadMember(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(member(val(a), val(b)))
}
extern "C" fn Bind(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(bind(val(a), val(b)))
}
extern "C" fn Both(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(both(val(a), val(b)))
}
extern "C" fn Local(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(local(vecs(a)))
}
extern "C" fn Effect(a: u64, b: u64, c: u64, d: u64) -> u64 {
    let start = b as usize;
    let middle = start + (c as u32 as usize);
    let end = middle + (c >> 32) as usize;
    give(StaticStep(Rc::new(Frame {
        op: string(a),
        args: start..middle,
        vars: middle..end,
        data: blob(d),
    })))
}
extern "C" fn Series(a: u64, b: u64, c: u64, d: u64) -> u64 {
    let prefix: Vec<_> = vecs(a)
        .into_iter()
        .map(|v| {
            let StaticStep(frame) = v else { unreachable!() };
            Rc::unwrap_or_clone(frame)
        })
        .collect();
    let tail = val(b);
    give(Job(Rc::new(move |pending| {
        ARGS.with(|argv| series(&prefix, argv));
        Some(force(&step_job(&tail, pending)?))
    })))
}
extern "C" fn Worker(a: u64, b: u64, c: u64, d: u64) -> u64 {
    let job = worker(a, val(b), val(c));
    give(function(move |_| job.clone()))
}

extern "C" fn InferredWorker(a: u64, b: u64, c: u64, d: u64) -> u64 {
    give(inferred_worker(a, blob(b).to_vec(), vecs(c)))
}
