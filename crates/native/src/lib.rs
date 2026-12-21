//! Pure code generation for the staged word language in Std.Machine.
//! Input is compiler IR, not a protocol consumed by the built program.
use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;

#[cfg(unix)]
mod cache;
pub mod continuation;
mod elf;
mod lower;
mod x86_64;

#[derive(serde::Serialize)]
pub struct Function {
    pub name: String,
    pub params: Vec<String>,
    pub body: Vec<Op>,
}

#[derive(serde::Serialize)]
pub enum Op {
    Const(u64),
    Data(String),
    // Raw compiler-generated literals, not a surface word-language operation.
    Bytes(Vec<u8>),
    Local(String),
    Set(String),
    Args(u32),
    Argc,
    Env,
    Add,
    Sub,
    Mul,
    And,
    Or,
    Eq,
    Lt,
    Not,
    Load8,
    Load64,
    Store8,
    Store64,
    Copy,
    Equal,
    Drop,
    Call(String, usize),
    Syscall(usize),
    Return,
    If,
    Else,
    Loop,
    While,
    End,
}

impl Op {
    pub fn decode(op: &str, name: String, value: u64) -> Result<Self> {
        use Op::*;
        Ok(match op {
            "const" => Const(value),
            "data" => {
                ensure!(!name.contains('\0'), "NUL in native literal");
                Data(name)
            }
            "get" => Local(name),
            "set" => Set(name),
            "args" => Args(value.try_into()?),
            "argc" => Argc,
            "env" => Env,
            "add" => Add,
            "sub" => Sub,
            "mul" => Mul,
            "and" => And,
            "or" => Or,
            "eq" => Eq,
            "lt" => Lt,
            "not" => Not,
            "load8" => Load8,
            "load64" => Load64,
            "store8" => Store8,
            "store64" => Store64,
            "copy" => Copy,
            "equal" => Equal,
            "drop" => Drop,
            "return" => Return,
            "call" => Call(name, value.try_into()?),
            "syscall" => Syscall(value.try_into()?),
            "if" => If,
            "else" => Else,
            "loop" => Loop,
            "while" => While,
            "end" => End,
            _ => bail!("unknown native operation {op}"),
        })
    }
}

// Validate the operand stack and structured control flow independently of
// Std.Machine's smart constructors. Every statement boundary is stack-neutral.
fn validate(f: &Function, functions: &BTreeMap<&str, &Function>, arity: u32) -> Result<()> {
    use Op::*;
    let mut slots = 0u32;
    let mut depth = 0usize;
    let mut blocks = Vec::new();
    let mut locals = std::collections::BTreeSet::new();
    for p in &f.params {
        ensure!(locals.insert(p), "duplicate parameter {p}");
    }
    for op in &f.body {
        let (take, give) = match op {
            Const(_) | Data(_) | Bytes(_) | Argc | Env => (0, 1),
            Args(n) => {
                ensure!(f.name == "main", "argv reservations are only valid in main");
                slots = slots.checked_add(*n).context("too many arguments")?;
                (0, 1)
            }
            Local(n) => {
                ensure!(locals.contains(n), "unknown local {n}");
                (0, 1)
            }
            Set(n) => {
                locals.insert(n);
                (1, 0)
            }
            Load8 | Load64 | Not => (1, 1),
            Add | Sub | Mul | And | Or | Eq | Lt => (2, 1),
            Store8 | Store64 => (2, 0),
            Copy => (3, 0),
            Equal => (3, 1),
            Drop | Return => (1, 0),
            Call(name, count) => {
                let callee = functions
                    .get(name.as_str())
                    .with_context(|| format!("unknown function {name}"))?;
                ensure!(
                    *count == callee.params.len(),
                    "wrong argument count for {name}"
                );
                (*count, 1)
            }
            Syscall(n) => {
                ensure!(*n <= 6, "too many syscall arguments");
                (*n + 1, 1)
            }
            If => {
                blocks.push("if");
                (1, 0)
            }
            Else => {
                ensure!(blocks.pop() == Some("if"), "unmatched else");
                blocks.push("else");
                (0, 0)
            }
            Loop => {
                blocks.push("loop");
                (0, 0)
            }
            While => {
                ensure!(blocks.pop() == Some("loop"), "unmatched loop test");
                blocks.push("while");
                (1, 0)
            }
            End => {
                ensure!(
                    matches!(blocks.pop(), Some("if" | "else" | "while")),
                    "unmatched end"
                );
                (0, 0)
            }
        };
        depth = depth.checked_sub(take).context("native stack underflow")? + give;
        if give == 0 {
            ensure!(depth == 0, "unused operands at statement boundary");
        }
    }
    // Cranelift uses 16-bit block parameter indices. Leave one slot for
    // the process stack at entry or an explicit loop/merge value.
    ensure!(locals.len() < u16::MAX as usize, "too many native locals");
    ensure!(
        depth == 0 && blocks.is_empty(),
        "unfinished native expression or block"
    );
    ensure!(
        f.name != "main" || slots == arity,
        "native argv layout mismatch: {slots} slots for {arity} arguments"
    );
    Ok(())
}

fn checked(program: &[Function], arity: u32) -> Result<BTreeMap<&str, &Function>> {
    let functions: BTreeMap<_, _> = program.iter().map(|f| (f.name.as_str(), f)).collect();
    ensure!(
        functions.len() == program.len(),
        "duplicate native function"
    );
    ensure!(
        functions.get("main").is_some_and(|f| f.params.is_empty()),
        "expected parameterless main"
    );
    ensure!(
        arity <= (i32::MAX as u32 - 16) / 8,
        "too many native arguments"
    );
    for f in program {
        validate(f, &functions, arity).with_context(|| format!("in native function {}", f.name))?;
    }
    Ok(functions)
}

pub fn compile(program: &[Function], arity: u32) -> Result<Vec<u8>> {
    Ok(elf::executable(x86_64::emit(&checked(program, arity)?)?))
}

/// Only code generation is cacheable. Validate even the unused functions on
/// every invocation, and never use an entry to supply the runtime arguments.
pub fn compile_cached(program: &[Function], arity: u32) -> Result<Vec<u8>> {
    let functions = checked(program, arity)?;
    let emit = || Ok(elf::executable(x86_64::emit(&functions)?));
    #[cfg(unix)]
    if let Some(cache) = cache::Entry::open(&functions, arity) {
        return cache.get_or_compile(emit);
    }
    emit()
}

#[cfg(test)]
mod tests {
    use super::{Function, Op, Op::*, compile};

    fn entry(body: Vec<Op>) -> Function {
        Function {
            name: "main".into(),
            params: vec![],
            body,
        }
    }

    #[test]
    fn rejects_malformed_control_flow_and_stacks_before_emission() {
        for body in [
            vec![Add],
            vec![Const(1)],
            vec![Const(2), Const(3), Return],
            vec![Loop, End],
            vec![Const(1), If, Else, Else, End],
            vec![Const(1), While],
            vec![Const(1), If],
            vec![End],
            vec![Syscall(7)],
            vec![Local("x".into()), Drop],
            vec![Call("missing".into(), 0), Drop],
            vec![Const(1), Call("main".into(), 1), Drop],
        ] {
            assert!(compile(&[entry(body)], 0).is_err());
        }
        assert!(compile(&[entry(vec![]), entry(vec![])], 0).is_err());
        assert!(Op::decode("invalid", String::new(), 0).is_err());
        assert!(Op::decode("data", "a\0b".into(), 0).is_err());
    }

    #[test]
    fn reserves_slots_even_in_branches_and_elides_unreachable_code() {
        let main = entry(vec![Const(0), If, Args(2), Drop, Else, Args(1), Drop, End]);
        assert!(compile(std::slice::from_ref(&main), 2).is_err());
        let elf = compile(std::slice::from_ref(&main), 3).unwrap();
        let unused = Function {
            name: "unused".into(),
            params: vec![],
            body: vec![Data("hidden".into()), Return],
        };
        assert_eq!(elf, compile(&[unused, main], 3).unwrap());
        assert_eq!(&elf[..6], b"\x7fELF\x02\x01");
    }
}
