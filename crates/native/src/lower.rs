//! Translate the validated word stack into Cranelift SSA. Only the compiler
//! has an operand stack: Cranelift allocates registers for values and locals.
use super::{Function, Op};
use anyhow::Result;
use cranelift_codegen::{
    ir::{
        self, AbiParam, Block, ExternalName, InstBuilder, MemFlagsData, Signature, Value,
        condcodes::IntCC, types::I64,
    },
    isa::{CallConv, TargetFrontendConfig},
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use std::collections::BTreeMap;

// Distinct namespaces prevent user-defined functions from shadowing intrinsics.
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub enum Symbol<'a> {
    Function(&'a str),
    Literal(&'a [u8]),
    Syscall,
    Copy,
}

pub type Imports<'a> = BTreeMap<ir::UserExternalNameRef, Symbol<'a>>;

pub(super) fn signature(count: usize) -> Signature {
    let mut sig = Signature::new(CallConv::SystemV);
    sig.params.resize(count, AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    sig
}

fn external<'a>(
    b: &mut FunctionBuilder,
    imports: &mut Imports<'a>,
    symbol: Symbol<'a>,
) -> Result<ExternalName> {
    let name = ir::UserExternalName::new(0, imports.len().try_into()?);
    let id = b.func.declare_imported_user_function(name);
    imports.insert(id, symbol);
    Ok(ExternalName::user(id))
}

fn call<'a>(
    b: &mut FunctionBuilder,
    imports: &mut Imports<'a>,
    symbol: Symbol<'a>,
    args: &[Value],
) -> Result<Value> {
    let name = external(b, imports, symbol)?;
    let signature = b.import_signature(signature(args.len()));
    let func = b.import_function(ir::ExtFuncData {
        name,
        signature,
        colocated: true,
        patchable: false,
    });
    let inst = b.ins().call(func, args);
    Ok(b.inst_results(inst)[0])
}

// Inline byte equality: short patterns in a rewrite are tested at every
// position. Stop on the first mismatch and never read beyond either slice.
fn equal(b: &mut FunctionBuilder, left: Value, right: Value, len: Value) -> Value {
    let test = b.create_block();
    let compare = b.create_block();
    let done = b.create_block();
    let index = b.append_block_param(test, I64);
    let result = b.append_block_param(done, I64);
    let zero = b.ins().iconst(I64, 0);
    let one = b.ins().iconst(I64, 1);
    b.ins().jump(test, &[zero.into()]);
    b.switch_to_block(test);
    let end = b.ins().icmp(IntCC::Equal, index, len);
    b.ins().brif(end, done, &[one.into()], compare, &[]);
    b.switch_to_block(compare);
    let left_addr = b.ins().iadd(left, index);
    let right_addr = b.ins().iadd(right, index);
    let x = b.ins().uload8(I64, MemFlagsData::new(), left_addr, 0);
    let y = b.ins().uload8(I64, MemFlagsData::new(), right_addr, 0);
    let same = b.ins().icmp(IntCC::Equal, x, y);
    let next = b.ins().iadd_imm_s(index, 1);
    b.ins()
        .brif(same, test, &[next.into()], done, &[zero.into()]);
    b.switch_to_block(done);
    result
}

enum Control {
    If(Block),
    Else(Block),
    Loop(Block),
    While { header: Block, exit: Block },
}

pub fn function<'a>(
    f: &'a Function,
    func: &mut ir::Function,
    frontend: &mut FunctionBuilderContext,
    config: TargetFrontendConfig,
) -> Result<Imports<'a>> {
    use Op::*;
    // All user functions receive the original Linux process stack as a
    // hidden first argument, so argc and env also work inside nested calls.
    func.signature = signature(1 + f.params.len());
    let mut b = FunctionBuilder::new(func, frontend);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let initial = b.block_params(entry)[0];
    let zero = b.ins().iconst(I64, 0);
    let mut vars = BTreeMap::new();
    for (i, p) in f.params.iter().enumerate() {
        let var = b.declare_var(I64);
        b.def_var(var, b.block_params(entry)[i + 1]);
        vars.insert(p, var);
    }
    // A branch may skip the first assignment to a local.
    for op in &f.body {
        if let Set(n) = op
            && !vars.contains_key(n)
        {
            let var = b.declare_var(I64);
            b.def_var(var, zero);
            vars.insert(n, var);
        }
    }
    let mut imports = Imports::new();
    let mut blocks = Vec::new();
    let mut stack = Vec::new();
    let mut arg = 16i64; // skip argc and argv[0]
    let mem = MemFlagsData::new();
    for op in &f.body {
        // validate() established stack depths and block nesting.
        let mut pop = || stack.pop().unwrap();
        let value = match op {
            Const(n) => b.ins().iconst(I64, *n as i64),
            Data(_) | Bytes(_) => {
                let bytes = match op {
                    Data(s) => s.as_bytes(),
                    Bytes(bytes) => bytes.as_slice(),
                    _ => unreachable!(),
                };
                let name = external(&mut b, &mut imports, Symbol::Literal(bytes))?;
                let gv = b.func.create_global_value(ir::GlobalValueData::Symbol {
                    name,
                    offset: 0.into(),
                    colocated: true,
                    tls: false,
                });
                b.ins().symbol_value(I64, gv)
            }
            Local(n) => b.use_var(vars[n]),
            Set(n) => {
                b.def_var(vars[n], pop());
                continue;
            }
            Argc => b.ins().load(I64, mem, initial, 0),
            Env => {
                let argc = b.ins().load(I64, mem, initial, 0);
                let bytes = b.ins().imul_imm_s(argc, 8);
                let end = b.ins().iadd(initial, bytes);
                b.ins().iadd_imm_s(end, 16)
            }
            Args(count) => {
                let addr = b.ins().iadd_imm_s(initial, arg);
                arg += 8 * i64::from(*count);
                addr
            }
            Add | Sub | Mul | And | Or | Eq | Lt => {
                let right = pop();
                let left = pop();
                match op {
                    Add => b.ins().iadd(left, right),
                    Sub => b.ins().isub(left, right),
                    Mul => b.ins().imul(left, right),
                    And => b.ins().band(left, right),
                    Or => b.ins().bor(left, right),
                    Eq | Lt => {
                        let cc = if matches!(op, Eq) {
                            IntCC::Equal
                        } else {
                            IntCC::SignedLessThan
                        };
                        let bit = b.ins().icmp(cc, left, right);
                        b.ins().uextend(I64, bit)
                    }
                    _ => unreachable!(),
                }
            }
            Not => {
                let bit = b.ins().icmp_imm_s(IntCC::Equal, pop(), 0);
                b.ins().uextend(I64, bit)
            }
            Load8 => b.ins().uload8(I64, mem, pop(), 0),
            Load64 => b.ins().load(I64, mem, pop(), 0),
            Store8 | Store64 => {
                let value = pop();
                let addr = pop();
                if matches!(op, Store8) {
                    b.ins().istore8(mem, value, addr, 0);
                } else {
                    b.ins().store(mem, value, addr, 0);
                }
                continue;
            }
            Copy => {
                let len = pop();
                let src = pop();
                call(&mut b, &mut imports, Symbol::Copy, &[pop(), src, len])?;
                continue;
            }
            Equal => {
                let len = pop();
                let right = pop();
                equal(&mut b, pop(), right, len)
            }
            Drop => {
                pop();
                continue;
            }
            Call(name, count) => {
                let mut args = vec![initial];
                args.extend(stack.drain(stack.len() - count..));
                call(&mut b, &mut imports, Symbol::Function(name), &args)?
            }
            Syscall(n) => {
                // Six argument registers, with the syscall number last.
                let mut args = [zero; 7];
                for slot in args[..*n].iter_mut().rev() {
                    *slot = pop();
                }
                args[6] = pop();
                call(&mut b, &mut imports, Symbol::Syscall, &args)?
            }
            Return => {
                b.ins().return_(&[pop()]);
                // Keep translating dead statements (including argv reservations)
                // until the next structured join. Cranelift removes dead blocks.
                let dead = b.create_block();
                b.switch_to_block(dead);
                continue;
            }
            If | While => {
                let yes = b.create_block();
                let no = b.create_block();
                b.ins().brif(pop(), yes, &[], no, &[]);
                b.switch_to_block(yes);
                if matches!(op, If) {
                    blocks.push(Control::If(no));
                } else {
                    let Some(Control::Loop(header)) = blocks.pop() else {
                        unreachable!()
                    };
                    blocks.push(Control::While { header, exit: no });
                }
                continue;
            }
            Else => {
                let Some(Control::If(no)) = blocks.pop() else {
                    unreachable!()
                };
                let join = b.create_block();
                b.ins().jump(join, &[]);
                b.switch_to_block(no);
                blocks.push(Control::Else(join));
                continue;
            }
            Loop => {
                let header = b.create_block();
                b.ins().jump(header, &[]);
                b.switch_to_block(header);
                blocks.push(Control::Loop(header));
                continue;
            }
            End => {
                let (target, next) = match blocks.pop().unwrap() {
                    Control::If(join) | Control::Else(join) => (join, join),
                    Control::While { header, exit } => (header, exit),
                    Control::Loop(_) => unreachable!(),
                };
                b.ins().jump(target, &[]);
                b.switch_to_block(next);
                continue;
            }
        };
        stack.push(value);
    }
    b.ins().return_(&[zero]);
    b.seal_all_blocks();
    b.finalize(config);
    Ok(imports)
}
