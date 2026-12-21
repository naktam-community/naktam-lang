//! Straight-line, closure-converted SSA input. There is no runtime dispatch
//! over this representation. Each call is lowered to its fixed ABI slot.
#[cfg(unix)]
use super::cache;
use super::{elf, lower};
use anyhow::{Result, ensure};
use cranelift_codegen::{
    Context as Codegen,
    ir::{InstBuilder, MemFlagsData, types::I64},
    isa, settings,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use serde::Serialize;
use sha2::{Digest, Sha256};
include!("abi.rs");
macro_rules! indexes {
    ($($name:ident),*) => {
        #[derive(Copy, Clone, Debug, Serialize)]
        #[repr(u32)]
        pub enum Helper { $($name),* }
    };
}
helpers!(indexes);
macro_rules! host_enum {
    ($($name:ident),*) => {
        #[repr(u64)]
        pub enum HostTag { $($name),* }
    };
}
host_tags!(host_enum);
#[derive(Debug, Serialize)]
pub enum Expr {
    Word(u64),
    Env,
    Data(Vec<u8>),
    Call(Helper, Vec<Expr>),
}
#[derive(Debug, Serialize)]
pub struct Program {
    pub product: u64,
    pub functions: Vec<Expr>,
}
impl Program {
    pub fn image(&self, runtime: &[u8]) -> Result<Vec<u8>> {
        let emit = || self.emit(runtime);
        #[cfg(unix)]
        if let Some(cache) = self.cache(runtime) {
            return cache.get_or_compile(emit);
        }
        emit()
    }
    #[cfg(unix)]
    fn cache(&self, runtime: &[u8]) -> Option<cache::Entry> {
        use std::{env, path::PathBuf};
        if env::var_os("NAKTAM_IMAGE_CACHE").is_some_and(|v| v == "0") {
            return None;
        }
        let base = env::var_os("XDG_CACHE_HOME")
            .map(PathBuf::from)
            .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
        let mut hash = Sha256::new()
            .chain_update(b"continuation:x86_64-linux:abi1")
            .chain_update(runtime);
        for source in [
            include_str!("continuation.rs"),
            include_str!("elf.rs"),
            include_str!("abi.rs"),
            include_str!("lower.rs"),
            include_str!("../../../Cargo.lock"),
        ] {
            hash.update(source)
        }
        serde_json::to_writer(&mut hash, self).ok()?;
        cache::Entry::at(&base, hash.finalize().into())
    }
    fn emit(&self, runtime: &[u8]) -> Result<Vec<u8>> {
        let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")?
            .finish(settings::Flags::new(settings::builder()))?;
        let mut ctx = Codegen::new();
        let mut frontend = FunctionBuilderContext::new();
        let mut code = vec![];
        let mut data = vec![0; 8 + self.functions.len() * 8];
        data[..8].copy_from_slice(&self.product.to_le_bytes());
        for (i, body) in self.functions.iter().enumerate() {
            ctx.clear();
            ctx.func.signature = lower::signature(2);
            let mut b = FunctionBuilder::new(&mut ctx.func, &mut frontend);
            let entry = b.create_block();
            b.append_block_params_for_function_params(entry);
            b.switch_to_block(entry);
            b.seal_block(entry);
            let env = b.block_params(entry)[0];
            let table = b.block_params(entry)[1];
            let zero = b.ins().iconst(I64, 0);
            let sig = b.import_signature(lower::signature(4));
            let mut pending = vec![(body, false)];
            let mut values = Vec::new();
            while let Some((expr, visited)) = pending.pop() {
                let value = match expr {
                    Expr::Env => env,
                    Expr::Word(n) => b.ins().iconst(I64, *n as i64),
                    Expr::Data(bytes) => {
                        let at = data.len();
                        data.extend((bytes.len() as u64).to_le_bytes());
                        data.extend(bytes);
                        b.ins().iconst(I64, at as i64)
                    }
                    Expr::Call(_, args) if !visited => {
                        pending.push((expr, true));
                        pending.extend(args.iter().rev().map(|x| (x, false)));
                        continue;
                    }
                    Expr::Call(helper, args) => {
                        ensure!(args.len() <= 4, "invalid runtime arity");
                        let mut operands = [zero; 4];
                        let start = values.len() - args.len();
                        operands[..args.len()].copy_from_slice(&values[start..]);
                        values.truncate(start);
                        let address =
                            b.ins()
                                .load(I64, MemFlagsData::new(), table, *helper as i32 * 8);
                        let call = b.ins().call_indirect(sig, address, &operands);
                        b.inst_results(call)[0]
                    }
                };
                values.push(value);
            }
            b.ins().return_(&values);
            b.finalize(isa.frontend_config());
            let compiled = ctx
                .compile(&*isa, &mut Default::default())
                .map_err(|e| anyhow::anyhow!("continuation function {i}: {e:?}"))?;
            ensure!(
                compiled.buffer.relocs().is_empty(),
                "unsupported continuation relocation"
            );
            let offset = code
                .len()
                .next_multiple_of(compiled.buffer.min_alignment as usize);
            code.resize(offset, 0);
            code.extend(compiled.code_buffer());
            // Function references are indexes. Resolve them to image-relative
            // offsets, never process addresses, in the immutable linkage table.
            data[8 + i * 8..16 + i * 8].copy_from_slice(&(offset as u64).to_le_bytes());
        }
        elf::link_runtime(runtime, &code, &data)
    }
}
