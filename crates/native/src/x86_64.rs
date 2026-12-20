//! Small stack-machine lowering. The expression stack lives below rbp, locals
//! use negative rbp offsets and parameters positive offsets. Calls leave the
//! result in rax; only rbp and r15 (the initial process stack) are preserved.
use super::{Function, Op};
use anyhow::{Result, ensure};
use std::collections::BTreeMap;

#[derive(Default)]
struct Code {
    bytes: Vec<u8>,
    calls: Vec<(usize, String)>,
    literals: BTreeMap<String, Vec<usize>>,
}

enum Block {
    Forward(usize),
    Loop(usize),
    While { start: usize, exit: usize },
}

impl Code {
    fn put(&mut self, bytes: &[u8]) {
        self.bytes.extend(bytes);
    }
    fn here(&self) -> usize {
        self.bytes.len()
    }
    fn hole(&mut self, opcode: &[u8]) -> usize {
        self.put(opcode);
        let at = self.here();
        self.put(&[0; 4]);
        at
    }
    fn patch(&mut self, at: usize, target: usize) -> Result<()> {
        let offset = i32::try_from(target as i64 - (at + 4) as i64)?;
        self.bytes[at..at + 4].copy_from_slice(&offset.to_le_bytes());
        Ok(())
    }
    fn call(&mut self, name: &str) {
        let at = self.hole(&[0xe8]);
        self.calls.push((at, name.to_owned()));
    }
    fn branch_zero(&mut self) -> usize {
        self.hole(&[0x58, 0x48, 0x85, 0xc0, 0x0f, 0x84]) // pop rax; test rax,rax; jz
    }
    fn function(&mut self, f: &Function) -> Result<()> {
        use Op::*;
        self.put(&[0x55, 0x48, 0x89, 0xe5]); // push rbp; mov rbp,rsp
        let mut offsets = BTreeMap::new();
        for (i, p) in f.params.iter().rev().enumerate() {
            offsets.insert(p, i32::try_from(16 + 8 * i)?);
        }
        let mut local = 0i32;
        for op in &f.body {
            if let Set(n) = op
                && !offsets.contains_key(n)
            {
                local = local
                    .checked_sub(8)
                    .ok_or_else(|| anyhow::anyhow!("native frame too large"))?;
                offsets.insert(n, local);
                self.put(&[0x6a, 0]); // initialize even on paths skipping the assignment
            }
        }
        let mut arg = 16u32; // skip argc and argv[0]
        let mut blocks = Vec::new();
        for op in &f.body {
            match op {
                Const(n) if *n < 128 => self.put(&[0x6a, *n as u8]),
                Const(n) if *n <= i32::MAX as u64 => {
                    self.put(&[0x68]);
                    self.put(&(*n as i32).to_le_bytes());
                }
                Const(n) => {
                    self.put(&[0x48, 0xb8]);
                    self.put(&n.to_le_bytes());
                    self.put(&[0x50]);
                }
                Data(s) => {
                    let at = self.hole(&[0x48, 0x8d, 0x05]); // lea rax,[rip+disp32]
                    self.literals.entry(s.clone()).or_default().push(at);
                    self.put(&[0x50]);
                }
                Local(n) | Set(n) => {
                    self.put(if matches!(op, Local(_)) {
                        &[0xff, 0xb5]
                    } else {
                        &[0x8f, 0x85]
                    });
                    self.put(&offsets[n].to_le_bytes());
                }
                Argc => self.put(&[0x41, 0xff, 0x37]), // push [r15]
                Env => self.put(&[0x49, 0x8b, 0x07, 0x49, 0x8d, 0x44, 0xc7, 0x10, 0x50]),
                Args(count) => {
                    self.put(&[0x49, 0x8d, 0x87]);
                    self.put(&arg.to_le_bytes());
                    self.put(&[0x50]);
                    arg += 8 * count;
                }
                Add | Sub | Mul | And | Or | Eq | Lt => {
                    self.put(&[0x59, 0x58]); // right -> rcx; left -> rax
                    self.put(match op {
                        Add => &[0x48, 0x01, 0xc8],
                        Sub => &[0x48, 0x29, 0xc8],
                        Mul => &[0x48, 0x0f, 0xaf, 0xc1],
                        And => &[0x48, 0x21, 0xc8],
                        Or => &[0x48, 0x09, 0xc8],
                        Eq => &[0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0],
                        Lt => &[0x48, 0x39, 0xc8, 0x0f, 0x9c, 0xc0, 0x0f, 0xb6, 0xc0],
                        _ => unreachable!(),
                    });
                    self.put(&[0x50]);
                }
                Not => self.put(&[
                    0x58, 0x48, 0x85, 0xc0, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x50,
                ]),
                Load8 => self.put(&[0x58, 0x0f, 0xb6, 0x00, 0x50]),
                Load64 => self.put(&[0x58, 0xff, 0x30]),
                Store8 => self.put(&[0x59, 0x58, 0x88, 0x08]),
                Store64 => self.put(&[0x59, 0x58, 0x48, 0x89, 0x08]),
                Copy => self.put(&[0x59, 0x5e, 0x5f, 0xf3, 0xa4]), // count, src, dst; rep movsb
                Equal => self.put(&[
                    0x59, 0x5e, 0x5f, 0x31, 0xc0, 0xf3, 0xa6, 0x0f, 0x94, 0xc0, 0x50,
                ]),
                Drop => self.put(&[0x58]),
                Call(name, count) => {
                    self.call(name);
                    if *count > 0 {
                        self.put(&[0x48, 0x81, 0xc4]);
                        self.put(&i32::try_from(8 * count)?.to_le_bytes());
                    }
                    self.put(&[0x50]);
                }
                Syscall(n) => {
                    // Linux syscall arguments: rdi, rsi, rdx, r10, r8, r9.
                    let pops: [&[u8]; 6] = [
                        &[0x5f],
                        &[0x5e],
                        &[0x5a],
                        &[0x41, 0x5a],
                        &[0x41, 0x58],
                        &[0x41, 0x59],
                    ];
                    for pop in pops[..*n].iter().rev() {
                        self.put(pop);
                    }
                    self.put(&[0x58, 0x0f, 0x05, 0x50]); // pop rax; syscall; push rax
                }
                Return => self.put(&[0x58, 0xc9, 0xc3]), // pop rax; leave; ret
                If => blocks.push(Block::Forward(self.branch_zero())),
                Else => {
                    let Some(Block::Forward(at)) = blocks.pop() else {
                        unreachable!()
                    };
                    blocks.push(Block::Forward(self.hole(&[0xe9])));
                    self.patch(at, self.here())?;
                }
                Loop => blocks.push(Block::Loop(self.here())),
                While => {
                    let Some(Block::Loop(start)) = blocks.pop() else {
                        unreachable!()
                    };
                    blocks.push(Block::While {
                        start,
                        exit: self.branch_zero(),
                    });
                }
                End => match blocks.pop() {
                    Some(Block::Forward(at)) => self.patch(at, self.here())?,
                    Some(Block::While { start, exit }) => {
                        let at = self.hole(&[0xe9]);
                        self.patch(at, start)?;
                        self.patch(exit, self.here())?;
                    }
                    _ => unreachable!(),
                },
            }
        }
        self.put(&[0x31, 0xc0, 0xc9, 0xc3]); // fallthrough returns zero
        Ok(())
    }
}

pub fn emit(functions: &BTreeMap<&str, &Function>) -> Result<Vec<u8>> {
    let mut code = Code::default();
    code.put(&[0x49, 0x89, 0xe7]); // mov r15,rsp
    code.call("main");
    code.put(&[0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]); // exit(main())
    // Only emit functions reachable from the entry. Discover calls in
    // program order so map iteration cannot perturb the executable.
    let mut labels = BTreeMap::new();
    let mut i = 0;
    while i < code.calls.len() {
        let (at, name) = code.calls[i].clone();
        let target = if let Some(offset) = labels.get(&name) {
            *offset
        } else {
            let offset = code.here();
            code.function(functions[name.as_str()])?;
            labels.insert(name, offset);
            offset
        };
        code.patch(at, target)?;
        i += 1;
    }
    for (literal, uses) in std::mem::take(&mut code.literals) {
        for at in uses {
            code.patch(at, code.here())?;
        }
        code.put(literal.as_bytes());
        code.put(&[0]);
    }
    ensure!(code.here() <= i32::MAX as usize, "native image too large");
    Ok(code.bytes)
}
