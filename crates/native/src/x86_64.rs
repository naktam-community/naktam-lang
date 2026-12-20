//! Freestanding Linux ABI and static linking for Cranelift-generated code.
use super::{
    Function,
    lower::{self, Symbol},
};
use anyhow::{Context, Result, bail, ensure};
use cranelift_codegen::{
    self as cl, RelocTarget,
    binemit::Reloc,
    ir::ExternalName,
    isa,
    settings::{self, Configurable},
};
use cranelift_frontend::FunctionBuilderContext;
use std::collections::{BTreeMap, VecDeque};

// Process entry is not a System V function. Pass the initial stack pointer
// in rdi, call main at a 16-byte aligned stack, then exit with its result.
const START: &[u8] = &[
    0x48, 0x89, 0xe7, // mov rdi, rsp
    0xe8, 0, 0, 0, 0, // call main (rel32 at offset 4)
    0x89, 0xc7, // mov edi, eax
    0xb8, 60, 0, 0, 0, // mov eax, SYS_exit
    0x0f, 0x05, // syscall
];

// System V to Linux syscall ABI. Argument 4 moves from rcx to r10. The
// syscall number is the seventh parameter, above the return address.
const SYSCALL: &[u8] = &[
    0x49, 0x89, 0xca, // mov r10, rcx
    0x48, 0x8b, 0x44, 0x24, 8, // mov rax, [rsp+8]
    0x0f, 0x05, 0xc3, // syscall; ret
];

// Local memcpy intrinsic so bulk copies need no libc symbol.
const COPY: &[u8] = &[
    0x48, 0x89, 0xf8, // mov rax, rdi
    0x48, 0x89, 0xd1, // mov rcx, rdx
    0xf3, 0xa4, 0xc3, // rep movsb; ret
];

pub fn emit(functions: &BTreeMap<&str, &Function>) -> Result<Vec<u8>> {
    // Fixed target rather than host CPU detection: the same program must
    // produce the same derivation on machines with different CPU features.
    let mut flags = settings::builder();
    flags.set("opt_level", "speed")?;
    // All symbols are colocated. Use direct RIP-relative addressing rather
    // than a dynamic GOT; reject any absolute relocations below.
    flags.set("is_pic", "false")?;
    let isa =
        isa::lookup_by_name("x86_64-unknown-linux-gnu")?.finish(settings::Flags::new(flags))?;
    let mut ctx = cl::Context::new();
    let mut frontend = FunctionBuilderContext::new();
    let mut bytes = START.to_vec();
    let mut labels = BTreeMap::new();
    // Follow relocations in emission order. Only reachable functions, data
    // and intrinsics are linked; recursive calls reuse their existing label.
    let mut pending = VecDeque::from([(4usize, Symbol::Function("main"), -4i64)]);
    while let Some((at, symbol, addend)) = pending.pop_front() {
        let target = if let Some(&offset) = labels.get(&symbol) {
            offset
        } else {
            let mut offset = bytes.len();
            match symbol {
                Symbol::Syscall => bytes.extend(SYSCALL),
                Symbol::Copy => bytes.extend(COPY),
                Symbol::Literal(text) => {
                    bytes.extend(text.as_bytes());
                    bytes.push(0);
                }
                Symbol::Function(name) => {
                    ctx.clear();
                    let imports = lower::function(
                        functions[name],
                        &mut ctx.func,
                        &mut frontend,
                        isa.frontend_config(),
                    )?;
                    let code = ctx
                        .compile(&*isa, &mut Default::default())
                        .map_err(|e| anyhow::anyhow!("Cranelift failed compiling {name}: {e:?}"))?;
                    let align = code.buffer.min_alignment as usize;
                    offset =
                        (super::elf::ENTRY + offset).next_multiple_of(align) - super::elf::ENTRY;
                    bytes.resize(offset, 0);
                    bytes.extend(code.code_buffer());
                    for reloc in code.buffer.relocs() {
                        ensure!(
                            matches!(reloc.kind, Reloc::X86PCRel4 | Reloc::X86CallPCRel4),
                            "unsupported relocation {:?}",
                            reloc.kind
                        );
                        let RelocTarget::ExternalName(ExternalName::User(id)) = &reloc.target
                        else {
                            bail!("unexpected Cranelift dependency {:?}", reloc.target)
                        };
                        let target = *imports.get(id).context("unknown native symbol")?;
                        pending.push_back((offset + reloc.offset as usize, target, reloc.addend));
                    }
                }
            }
            ensure!(bytes.len() <= i32::MAX as usize, "native image too large");
            labels.insert(symbol, offset);
            offset
        };
        // Both supported relocation kinds encode S + A - P, not S - (P + 4):
        // Cranelift includes the instruction bias in its addend.
        let delta = i32::try_from(target as i64 + addend - at as i64)?;
        bytes[at..at + 4].copy_from_slice(&delta.to_le_bytes());
    }
    Ok(bytes)
}
