use super::{Machine, Value};
use anyhow::{Context, Result, bail, ensure};
use naktam_native::{Function, Op};
use naktam_verify::Verified;
use std::{collections::VecDeque, fmt::Write, rc::Rc};

impl<'p> Value<'p> {
    fn seq(&self) -> Result<&VecDeque<Value<'p>>> {
        let Value::Seq(items) = self else {
            bail!("expected native list")
        };
        Ok(items)
    }
    fn word(&self) -> Result<u64> {
        let Value::Nat(n) = self else {
            bail!("expected native word")
        };
        u64::try_from(n).context("native word exceeds 64 bits")
    }
}

// Only context-free text enters the executable. In particular a derivation
// reference cannot silently lose its store dependency in a data literal.
pub(super) fn compile<'p>(
    m: &mut Machine<'p>,
    arity: &Value<'p>,
    functions: &Value<'p>,
) -> Result<Value<'p>> {
    let program = functions
        .seq()?
        .iter()
        .map(|f| {
            let params = m
                .field(f, "params")?
                .seq()?
                .iter()
                .map(Value::plain)
                .collect::<Result<_>>()?;
            let body = m
                .field(f, "body")?
                .seq()?
                .iter()
                .map(|op| {
                    Op::decode(
                        &m.field(op, "op")?.plain()?,
                        m.field(op, "name")?.plain()?,
                        m.field(op, "value")?.word()?,
                    )
                })
                .collect::<Result<_>>()?;
            Ok(Function {
                name: m.field(f, "name")?.plain()?,
                params,
                body,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let arity = arity.word()?.try_into()?;
    Ok(Value::Image(
        Rc::new(naktam_native::compile_cached(&program, arity)?),
        arity,
    ))
}

// Nix argv is NUL-free. Keep each string well below Linux's per-argument
// limit and use only fixed-width byte escapes, never evaluated shell code.
pub(super) fn chunks<'p>(image: &[u8]) -> Value<'p> {
    Value::Seq(Rc::new(
        image
            .chunks(16384)
            .map(|chunk| {
                let mut text = String::with_capacity(chunk.len() * 4);
                for b in chunk {
                    write!(&mut text, "\\x{b:02x}").unwrap();
                }
                Value::Str(Rc::new(vec![super::Part::Literal(text)]))
            })
            .collect(),
    ))
}

/// Return a freestanding program and its literal arguments, without executing
/// it. Programs referring to store outputs belong in a derivation instead.
pub fn executable(verified: &Verified) -> Result<(Vec<u8>, Vec<String>)> {
    let mut m = Machine::default();
    let result = m.result(verified)?;
    ensure!(
        !matches!(result, Value::Build(_)),
        "native requires a closed program; use build for deferred values"
    );
    let Value::Image(image, arity) = m
        .field(&result, "image")
        .context("expected a compiled native program")?
    else {
        bail!("expected a NativeImage")
    };
    let args: Vec<String> = m
        .field(&result, "args")?
        .seq()?
        .iter()
        .map(Value::plain)
        .collect::<Result<_>>()?;
    ensure!(
        args.len() == arity as usize,
        "native argument count mismatch"
    );
    ensure!(
        !args.iter().any(|s| s.contains('\0')),
        "NUL in native argument"
    );
    drop(result);
    Ok((Rc::unwrap_or_clone(image), args))
}
