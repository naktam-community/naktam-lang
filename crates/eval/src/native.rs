use super::{Computation, Derivation, Export, Machine, Part, Ref, Value, build, persist};
use anyhow::{Context, Result, bail, ensure};
use naktam_native::{Function, Op};
use naktam_verify::Verified;
use std::{collections::VecDeque, fmt::Write, rc::Rc, sync::Arc};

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
    // Walk each product once. In particular, don't rebuild the token's
    // field map for every operand or force fields before they are needed.
    fn field<'p>(m: &mut Machine<'p>, fields: &super::Env<'p>, k: &str) -> Result<Value<'p>> {
        m.force(
            fields
                .get(k)
                .with_context(|| format!("missing native field {k}"))?,
        )
    }
    let program = functions
        .seq()?
        .iter()
        .map(|f| {
            let routine = f.row_fields().context("expected native routine product")?;
            let params = field(m, &routine, "params")?
                .seq()?
                .iter()
                .map(Value::plain)
                .collect::<Result<_>>()?;
            let body = field(m, &routine, "body")?
                .seq()?
                .iter()
                .map(|op| {
                    let token = op.row_fields().context("expected native token product")?;
                    Op::decode(
                        &field(m, &token, "op")?.plain()?,
                        field(m, &token, "name")?.plain()?,
                        field(m, &token, "value")?.word()?,
                    )
                })
                .collect::<Result<_>>()?;
            Ok(Function {
                name: field(m, &routine, "name")?.plain()?,
                params,
                body,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let arity = arity.word()?.try_into()?;
    Ok(Value::Image(
        Arc::new(naktam_native::compile_cached(&program, arity)?),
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

// A product is distinct from its builder. Never extract a derivation's
// builder as the program, even when both happen to be native ELF images.
#[derive(Debug, serde::Serialize)]
pub struct Published {
    #[serde(skip)]
    image: Arc<Vec<u8>>,
    pub args: Vec<String>,
}

impl Published {
    pub fn image_bytes(&self) -> &[u8] {
        &self.image
    }

    // Only registration needs a writer. Inspection and standalone extraction
    // can use the product directly without compiling a second executable.
    pub fn builder(&self) -> Result<Vec<u8>> {
        persist::image_writer(&self.image)
    }
}

fn program(image: &Value<'_>, argv: &Value<'_>) -> Result<Published> {
    let Value::Image(image, arity) = image else {
        bail!("expected a NativeImage")
    };
    let args = argv
        .seq()?
        .iter()
        .map(Value::plain)
        .collect::<Result<Vec<_>>>()?;
    ensure!(
        args.len() == *arity as usize,
        "native argument count mismatch"
    );
    ensure!(
        !args.iter().any(|s| s.contains('\0')),
        "NUL in native argument"
    );
    Ok(Published {
        image: image.clone(),
        args,
    })
}

pub(super) fn publish<'p>(
    m: &mut Machine<'p>,
    name: &Value<'p>,
    image: &Value<'p>,
    argv: &Value<'p>,
) -> Result<Value<'p>> {
    ensure!(
        !m.specializing,
        "image publication requires general lowering"
    );
    ensure!(
        m.active_scope.is_none(),
        "cannot publish an image in an active workspace"
    );
    let name = name.plain()?;
    ensure!(
        naktam_core::objects::derivation_name(&name),
        "invalid derivation name: {name}"
    );
    let index = m.nodes.len();
    m.nodes.push(Derivation {
        name,
        published: Some(program(image, argv)?),
        workspace: None,
        native: None,
        image: None,
        persistence: None,
        sha256: None,
        outputs: vec!["out".into()],
        system: "x86_64-linux".into(),
        builder: vec![Part::Literal("<native>".into())],
        args: vec![persist::output_argument()],
        env: Default::default(),
    });
    Ok(Value::Build(Rc::new(Computation::Pure(Value::Object(
        Export::Drv(Ref::Node(index)),
    )))))
}

/// Extract the default published executable without reading or realizing
/// store objects. Keep accepting raw Programs for low-level machine clients.
pub fn executable(verified: &Verified) -> Result<(Vec<u8>, Vec<String>)> {
    let mut m = Machine {
        demand: true,
        ..Machine::default()
    };
    let result = m.result(verified)?;
    if matches!(result, Value::Build(_)) {
        bail!("native requires a closed program; use build for deferred values");
    }
    let fields = build::exports(result)?;
    let product = if let Some(default) = fields.get("default") {
        let export = match m.force(default)? {
            Value::Object(export) => Some(export),
            value => value.reference_object(),
        };
        let index = match export {
            Some(Export::Drv(Ref::Node(i))) => i,
            Some(Export::Selected {
                drv: Ref::Node(i),
                name,
            }) if name == "out" => i,
            _ => bail!("native requires a closed M.publish export; use build for store objects"),
        };
        m.nodes[index]
            .published
            .take()
            .context("native requires a closed M.publish export; use build for other derivations")?
    } else {
        let image = fields
            .get("image")
            .context("native requires a `default` export or a compiled native program")?;
        let args = fields.get("args").context("missing field args")?;
        program(&m.force(image)?, &m.force(args)?)?
    };
    drop(m);
    Ok((Arc::unwrap_or_clone(product.image), product.args))
}
