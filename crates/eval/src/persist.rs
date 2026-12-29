//! Specialize checked closures over unavailable text. Only the residual
//! operations are compiled; the executable contains no evaluator or source.
//! Closed machine products reuse the writer with one binary literal and +x.
use super::*;
use naktam_native::{Function, Op::*};

#[derive(Clone, Debug)]
pub(super) enum Chunk {
    File(usize),
    Image(Vec<u8>),
    Text(Part),
}

pub(super) fn extend(parts: &mut Vec<Chunk>, value: &Value<'_>) -> Result<()> {
    match value {
        RuntimeText(chunks) => parts.extend(chunks.iter().cloned()),
        Str(text) => parts.extend(text.iter().cloned().map(Chunk::Text)),
        _ => bail!("expected native Text"),
    }
    Ok(())
}

impl<'p> Machine<'p> {
    fn specialize(
        &mut self,
        c: &Computation<'p>,
        inputs: &mut Vec<ContextText>,
    ) -> Result<Value<'p>> {
        match self.specialize_step(c, inputs)? {
            value @ Deferred(_) => self.force(&value),
            value => Ok(value),
        }
    }

    // As in the native step_job, execute requests but let each product
    // field keep its pure payload suspended until a projection demands it.
    fn specialize_step(
        &mut self,
        c: &Computation<'p>,
        inputs: &mut Vec<ContextText>,
    ) -> Result<Value<'p>> {
        use Computation::*;
        match c {
            Pure(x) => Ok(x.clone()),
            Failed(msg) => bail!("build failed: {msg}"),
            Local(..) | Sequence(..) => bail!("workspace effect outside workspace"),
            ReadBytes(_) | ReadMember(..) => bail!("requires byte lowering"),
            ReadText(r) => {
                let arg = self.host(HostOp::Render, &[Object(r.clone())])?;
                let slot = inputs.len();
                inputs.push(arg.text()?.clone());
                Ok(RuntimeText(Arc::new(vec![Chunk::File(slot)])))
            }
            Bind(first, k) => {
                let x = self.specialize(first, inputs)?;
                let Build(next) = self
                    .apply(k.clone(), x)
                    .context("lowering checked text continuation")?
                else {
                    bail!("expected Build continuation")
                };
                self.specialize_step(&next, inputs)
            }
            Both(a, b) => Ok(Self::pair(
                self.specialize_step(a, inputs)?,
                self.specialize_step(b, inputs)?,
            )),
        }
    }

    pub(super) fn persist(&mut self, c: &Computation<'p>, bytes: bool) -> Result<Value<'p>> {
        ensure!(
            self.active_scope.is_none(),
            "cannot persist across an active workspace; publish local state first"
        );
        if let Computation::Failed(msg) = c {
            return Ok(Build(Arc::new(Computation::Failed(msg.clone()))));
        }
        let mut args = vec![];
        // A nested persistence boundary needs general lowering, rather than
        // reusing a file slot allocated in the speculative parent image.
        ensure!(
            !self.specializing,
            "runtime-dependent persistence requires dynamic continuation lowering"
        );
        let start = self.nodes.len();
        // Specialization is speculative. Do not let it mutate shared lazy
        // suspensions or allocate producers in the outer graph.
        let fast = if bytes {
            None
        } else {
            self.specializing = true;
            let result = self.specialize(c, &mut args);
            self.specializing = false;
            self.nodes.truncate(start);
            result.ok().and_then(|value| {
                let mut chunks = vec![];
                extend(&mut chunks, &value).ok()?;
                Some(chunks)
            })
        };
        let node = if let Some(chunks) = fast {
            let image = compile(&mut args, chunks)?;
            Derivation {
                workspace: None,
                published: None,
                native: None,
                name: "naktam-text-v1".into(),
                outputs: vec!["out".into()],
                system: "x86_64-linux".into(),
                builder: vec![Part::Literal("<native>".into())],
                args,
                env: BTreeMap::new(),
                sha256: None,
                persistence: Some("Text/utf8-v1"),
                image: Some(image),
            }
        } else {
            residual::generate(
                self,
                c,
                if bytes {
                    residual::Product::Bytes
                } else {
                    residual::Product::Text
                },
            )?
        };
        // Keep the wire value, never the source value: codecs need not round-trip.
        // Do not force a payload just to export it or bypass captured inputs.
        if bytes
            && let Computation::Pure(value) = c
            && node
                .native
                .as_ref()
                .is_some_and(|n| !n.generator && n.captures.is_empty())
        {
            self.pure_bytes.insert(start, value.clone());
        }
        let drv = Ref::Node(start);
        self.nodes.push(node);
        Ok(Build(Arc::new(Computation::Pure(Object(
            Export::Selected {
                drv,
                name: "out".into(),
            },
        )))))
    }
}

pub(super) fn output_argument() -> ContextText {
    // Nix substitutes the output placeholder in argv before execution.
    vec![Part::Literal(
        "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9".into(),
    )]
}

pub(super) fn image_writer(image: &[u8]) -> Result<Vec<u8>> {
    compile(&mut vec![], vec![Chunk::Image(image.to_vec())])
}

fn compile(args: &mut Vec<ContextText>, chunks: Vec<Chunk>) -> Result<Vec<u8>> {
    let mut body = vec![];
    for i in 0..args.len() {
        let ptr = format!("ptr{i}");
        let len = format!("len{i}");
        // open read-only, seek to the end and map private, read-only pages.
        body.extend([
            Const(2),
            Args(1),
            Load64,
            Const(0),
            Syscall(2),
            Set("fd".into()),
            local("fd"),
            Const(0),
            Lt,
            If,
            Const(2),
            Return,
            End,
            Const(8),
            local("fd"),
            Const(0),
            Const(2),
            Syscall(3),
            Set(len.clone()),
            Local(len.clone()),
            Const(0),
            Lt,
            If,
            Const(3),
            Return,
            End,
            Const(0),
            Set(ptr.clone()),
            Local(len.clone()),
            If,
            Const(9),
            Const(0),
            Local(len.clone()),
            Const(1),
            Const(2),
            local("fd"),
            Const(0),
            Syscall(6),
            Set(ptr.clone()),
            Local(ptr.clone()),
            Const(0),
            Lt,
            If,
            Const(4),
            Return,
            End,
            Local(ptr),
            Local(len),
            Call("valid".into(), 2),
            Not,
            If,
            Const(65),
            Return,
            End,
            End,
            Const(3),
            local("fd"),
            Syscall(1),
            Drop,
        ]);
    }
    args.push(output_argument());
    let executable = matches!(chunks.as_slice(), [Chunk::Image(_)]);
    body.extend([
        Const(2),
        Args(1),
        Load64,
        Const(0o301),
        Const(if executable { 0o755 } else { 0o644 }),
        Syscall(3),
        Set("out".into()),
        local("out"),
        Const(0),
        Lt,
        If,
        Const(5),
        Return,
        End,
    ]);
    for part in chunks {
        match part {
            Chunk::File(i) => body.extend([
                Local(format!("ptr{i}")),
                Set("p".into()),
                Local(format!("len{i}")),
                Set("n".into()),
            ]),
            Chunk::Image(image) => body.extend([
                Const(image.len() as u64),
                Set("n".into()),
                Bytes(image),
                Set("p".into()),
            ]),
            Chunk::Text(Part::Literal(text)) => body.extend([
                Const(text.len() as u64),
                Set("n".into()),
                Data(text),
                Set("p".into()),
            ]),
            Chunk::Text(part) => {
                args.push(vec![part]);
                body.extend([
                    Args(1),
                    Load64,
                    Set("p".into()),
                    Const(0),
                    Set("n".into()),
                    Loop,
                    local("p"),
                    local("n"),
                    Add,
                    Load8,
                    While,
                    local("n"),
                    Const(1),
                    Add,
                    Set("n".into()),
                    End,
                ]);
            }
        }
        body.extend([
            Loop,
            local("n"),
            While,
            Const(1),
            local("out"),
            local("p"),
            local("n"),
            Syscall(3),
            Set("w".into()),
            local("w"),
            Const(1),
            Lt,
            If,
            Const(6),
            Return,
            End,
            local("p"),
            local("w"),
            Add,
            Set("p".into()),
            local("n"),
            local("w"),
            Sub,
            Set("n".into()),
            End,
        ]);
    }
    body.extend([Const(3), local("out"), Syscall(1), Const(0), Lt, Return]);
    let arity = args.len().try_into()?;
    let mut start = vec![
        Argc,
        Const(u64::from(arity) + 1),
        Eq,
        Not,
        If,
        Const(64),
        Return,
        End,
    ];
    start.extend(body);
    naktam_native::compile(
        &[
            Function {
                name: "main".into(),
                params: vec![],
                body: start,
            },
            utf8(),
        ],
        arity,
    )
}
fn local(name: &str) -> naktam_native::Op {
    Local(name.into())
}

// UTF-8 leading byte ranges and the permitted first continuation range.
// Excludes overlong encodings, surrogates and code points above U+10FFFF.
fn utf8() -> Function {
    let mut body = vec![
        Const(0),
        Set("left".into()),
        Const(128),
        Set("lo".into()),
        Const(191),
        Set("hi".into()),
        Loop,
        local("n"),
        While,
        local("p"),
        Load8,
        Set("b".into()),
        local("left"),
        If,
        local("b"),
        local("lo"),
        Lt,
        local("hi"),
        local("b"),
        Lt,
        Or,
        If,
        Const(0),
        Return,
        End,
        local("left"),
        Const(1),
        Sub,
        Set("left".into()),
        Const(128),
        Set("lo".into()),
        Const(191),
        Set("hi".into()),
        Else,
    ];
    let ranges = [
        (0, 127, 0, 0, 0),
        (194, 223, 1, 128, 191),
        (224, 224, 2, 160, 191),
        (225, 236, 2, 128, 191),
        (237, 237, 2, 128, 159),
        (238, 239, 2, 128, 191),
        (240, 240, 3, 144, 191),
        (241, 243, 3, 128, 191),
        (244, 244, 3, 128, 143),
    ];
    for (a, b, left, lo, hi) in ranges {
        body.extend([
            local("b"),
            Const(a),
            Lt,
            Not,
            local("b"),
            Const(b + 1),
            Lt,
            And,
            If,
            Const(left),
            Set("left".into()),
            Const(lo),
            Set("lo".into()),
            Const(hi),
            Set("hi".into()),
            Else,
        ]);
    }
    body.extend([Const(0), Return]);
    body.extend(ranges.map(|_| End));
    body.extend([
        End,
        local("p"),
        Const(1),
        Add,
        Set("p".into()),
        local("n"),
        Const(1),
        Sub,
        Set("n".into()),
        End,
        local("left"),
        Not,
        Return,
    ]);
    Function {
        name: "valid".into(),
        params: vec!["p".into(), "n".into()],
        body,
    }
}
