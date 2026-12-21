//! Closure conversion for the general builder. Code generation is pure: it
//! visits replayed code and captured values, never concrete paths or files.
//! Checked terms become closed functions over explicit environments.
use super::*;
use naktam_native::continuation::{Expr, Expr::Word, Helper, HostTag, Program};
use std::collections::BTreeSet;

macro_rules! call {
    ($op:ident $(,$x:expr)* $(,)?) => {Expr::Call(Helper::$op,vec![$($x),*])};
}
fn literal(x: &str) -> Expr {
    Expr::Data(x.as_bytes().to_vec())
}
fn mask(xs: &[bool]) -> Expr {
    Expr::Data(xs.iter().map(|&x| u8::from(x)).collect())
}
fn current() -> Expr {
    call!(Environment, Expr::Env)
}
fn lambda(env: Expr, b: Binder, body: Expr) -> Expr {
    let mask = (0..8).fold(0u64, |m, i| m | ((b.discards(i) as u64) << i));
    call!(Lambda, env, Word(b.id.into()), Word(mask), body)
}
#[derive(Debug)]
pub struct Native {
    program: Program,
    pub captures: Vec<Export>,
    pub generator: bool,
}

impl Native {
    pub fn image(&self) -> Result<Vec<u8>> {
        self.program
            .image(include_bytes!(concat!(env!("OUT_DIR"), "/runtime")))
    }
}
struct Compiler<'a, 'p> {
    machine: &'a Machine<'p>,
    scope: Option<usize>,
    functions: Vec<Expr>,
    arguments: Vec<ContextText>,
    rpc: bool,
    selects: bool,
    globals: BTreeMap<String, usize>,
    shared: BTreeMap<*const RefCell<Suspension<'p>>, usize>,
    captures: Vec<Export>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Product {
    Exports,
    Text,
    Bytes,
    Workspace(usize),
}

pub(super) fn generate<'p>(
    m: &Machine<'p>,
    c: &Computation<'p>,
    product: Product,
) -> Result<Derivation> {
    let mut compiler = Compiler {
        machine: m,
        scope: if let Product::Workspace(i) = product {
            Some(i)
        } else {
            None
        },
        functions: vec![Word(0)],
        arguments: vec![],
        rpc: product == Product::Exports,
        selects: false,
        globals: BTreeMap::new(),
        shared: BTreeMap::new(),
        captures: vec![],
    };
    let body = compiler.job(c)?;
    if compiler.selects
        && compiler
            .captures
            .iter()
            .any(|r| matches!(r, Export::Drv(_)))
    {
        compiler.rpc = true;
    }
    compiler.functions[0] = body;
    let arity = (compiler.captures.len() + compiler.arguments.len()) as u64;
    let program = Program {
        product: (arity << 8)
            | match product {
                Product::Exports => 0,
                Product::Text => 1,
                Product::Bytes => 2,
                Product::Workspace(_) => 3,
            },
        functions: compiler.functions,
    };
    let args = compiler
        .captures
        .iter()
        .map(|r| {
            vec![match r {
                Export::Store(k) => Part::Store(k.clone()),
                Export::Selected { drv, name } if name == "out" => Part::Output(drv.clone()),
                Export::Selected { drv, name } => Part::Named {
                    drv: drv.clone(),
                    name: name.clone(),
                },
                Export::Drv(drv) => Part::Producer(drv.clone()),
            }]
        })
        .chain(compiler.arguments)
        .collect();
    let (name, persistence) = match product {
        Product::Workspace(_) => ("workspace", None),
        Product::Exports => ("naktam-exports", None),
        Product::Text => ("naktam-text-v1", Some("Text/utf8-v1")),
        Product::Bytes => ("naktam-bytes-v1", Some("Bytes/raw-v1")),
    };
    Ok(Derivation {
        workspace: None,
        published: None,
        native: Some(Native {
            program,
            captures: compiler.captures,
            generator: compiler.rpc,
        }),
        image: None,
        name: name.into(),
        outputs: vec!["out".into()],
        system: "x86_64-linux".into(),
        builder: vec![Part::Literal("<native>".into())],
        args,
        env: BTreeMap::new(),
        sha256: None,
        persistence,
    })
}

impl<'p> Compiler<'_, 'p> {
    fn object(&mut self, r: Export) -> Expr {
        let slot = self
            .captures
            .iter()
            .position(|x| x == &r)
            .unwrap_or_else(|| {
                self.captures.push(r);
                self.captures.len() - 1
            });
        call!(Capture, Word(slot as u64))
    }
    fn job(&mut self, c: &Computation<'p>) -> Result<Expr> {
        use Computation::*;
        Ok(match c {
            Local(i, args) => self.local(*i, args)?,
            Sequence(ops, tail) => {
                // Reserve capture slots before assigning contextual argv slots.
                let tail = self.job(tail)?;
                let mut prefix = call!(Vector);
                for args in ops {
                    let [op, Seq(xs), Seq(vars), Seq(bytes)] = args.as_slice() else {
                        bail!("invalid local effect")
                    };
                    let start = self.captures.len() + self.arguments.len();
                    for x in xs.iter().chain(vars.iter()) {
                        self.arguments.push(x.text()?.clone());
                    }
                    let counts = u64::from(u32::try_from(xs.len())?)
                        | (u64::from(u32::try_from(vars.len())?) << 32);
                    let bytes = bytes
                        .iter()
                        .map(|x| match x {
                            Nat(n) => Ok(u8::try_from(n)?),
                            _ => bail!("invalid workspace byte"),
                        })
                        .collect::<Result<_>>()?;
                    let op = call!(
                        Effect,
                        literal(&op.plain()?),
                        Word(start as u64),
                        Word(counts),
                        Expr::Data(bytes)
                    );
                    prefix = call!(Push, prefix, op);
                }
                call!(Series, prefix, tail)
            }
            Pure(x) => call!(Pure, self.value(x)?),
            Failed(s) => call!(Failed, literal(s)),
            ReadText(r) | ReadBytes(r) => call!(
                Read,
                self.object(r.clone()),
                Word(matches!(c, ReadBytes(_)) as u64)
            ),
            Bind(a, b) => call!(Bind, self.job(a)?, self.value(b)?),
            Both(a, b) => call!(Both, self.job(a)?, self.job(b)?),
        })
    }
    fn local(&mut self, id: usize, args: &[Value<'p>]) -> Result<Expr> {
        ensure!(
            self.scope == Some(id),
            "expired or foreign workspace handle; publish local state first"
        );
        Ok(call!(Local, self.values(args)?))
    }
    fn global(&mut self, name: &str) -> Result<Expr> {
        if let Some(&id) = self.globals.get(name) {
            return Ok(call!(Global, Word(id as u64)));
        }
        if let Some(v) = self.machine.globals.get(name) {
            let id = self.functions.len();
            self.globals.insert(name.into(), id);
            self.functions.push(Word(0));
            let x = self.value(v)?;
            self.functions[id] = x;
            return Ok(call!(Global, Word(id as u64)));
        }
        Ok(if name == compact::ZERO {
            call!(Number, literal("0"))
        } else if let Some(slots) = self.machine.layouts.get(name) {
            call!(Constructor, literal(name), mask(slots), call!(Vector))
        } else {
            call!(Unit)
        })
    }
    fn function(&mut self, t: &'p T) -> Result<Expr> {
        let body = self.term(t)?;
        let id = self.functions.len();
        self.functions.push(body);
        Ok(Word(id as u64))
    }
    fn term(&mut self, t: &'p T) -> Result<Expr> {
        Ok(match t {
            T::Meta(n) | T::Certificate(n) | T::Case(n, _) => match *n {},
            T::Local(i, _) => call!(Lookup, Expr::Env, Word((*i).into())),
            T::Const(n) => self.global(n)?,
            T::Ann(x, _) => self.term(x)?,
            T::Lam(b, _, body) => lambda(current(), *b, self.function(body)?),
            T::App(f, xs) => {
                let mut f = self.term(f)?;
                for x in xs {
                    f = call!(Apply, f, call!(Delay, current(), self.function(x)?));
                }
                f
            }
            T::Nat(n) => call!(Number, literal(&n.to_string())),
            T::Text(x) => call!(Text, literal(x)),
            T::List(xs) => {
                let mut v = call!(Vector);
                for x in xs {
                    v = call!(Push, v, self.term(x)?);
                }
                call!(List, v)
            }
            T::Record(fs) => {
                let mut v = call!(Record);
                for (k, x) in fs {
                    v = call!(
                        Insert,
                        v,
                        literal(k),
                        call!(Delay, current(), self.function(x)?)
                    );
                }
                v
            }
            T::Proj(x, k) => call!(Field, self.term(x)?, literal(k)),
            T::Pi(..) | T::Row(_) => call!(Unit),
        })
    }
    fn environment(&mut self, env: &Locals<'p>, term: &'p T) -> Result<Expr> {
        // Project only the requested fields of a captured input record. A
        // closure over p.tool must not require the rest of a project lock.
        // None means that the record is used as a whole at least once.
        type Uses = BTreeMap<Id, Option<BTreeSet<String>>>;
        fn visit(t: &T, uses: &mut Uses) {
            match t {
                T::Local(id, _) => {
                    uses.insert(*id, None);
                }
                T::Proj(x, k) => match x.as_ref() {
                    T::Local(id, _) => {
                        if let Some(keys) = uses.entry(*id).or_insert_with(|| Some(BTreeSet::new()))
                        {
                            keys.insert(k.clone());
                        }
                    }
                    other => visit(other, uses),
                },
                T::App(f, xs) => {
                    visit(f, uses);
                    for x in xs {
                        visit(x, uses);
                    }
                }
                T::List(xs) => {
                    for x in xs {
                        visit(x, uses);
                    }
                }
                T::Record(xs) => {
                    for x in xs.values() {
                        visit(x, uses);
                    }
                }
                T::Lam(_, _, b) | T::Ann(b, _) => visit(b, uses),
                _ => (),
            }
        }
        let mut uses = Uses::default();
        visit(term, &mut uses);
        let mut s = call!(Environment);
        for (id, keys) in uses {
            let Some(v) = env.get(&id) else { continue };
            let code = match (v.as_ref(), keys) {
                (Rec(fs), Some(keys)) => {
                    let fields = fs
                        .iter()
                        .filter(|(k, _)| keys.contains(*k))
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect();
                    self.value(&Rec(Rc::new(fields)))?
                }
                _ => self.value(v)?,
            };
            s = call!(Extend, s, Word(id.into()), code);
        }
        Ok(s)
    }
    fn values<'v>(&mut self, xs: impl IntoIterator<Item = &'v Value<'p>>) -> Result<Expr>
    where
        'p: 'v,
    {
        let mut v = call!(Vector);
        for x in xs {
            v = call!(Push, v, self.value(x)?);
        }
        Ok(v)
    }
    fn value(&mut self, v: &Value<'p>) -> Result<Expr> {
        Ok(match v {
            Deferred(cell) => {
                let key = Rc::as_ptr(cell);
                if let Some(&id) = self.shared.get(&key) {
                    return Ok(call!(Global, Word(id as u64)));
                }
                let init = match &*cell.try_borrow().context("recursive native capture")? {
                    Suspension::Ready(v) => self.value(v)?,
                    Suspension::Pending(e, t) => {
                        call!(Delay, self.environment(e, t)?, self.function(t)?)
                    }
                };
                let id = self.functions.len();
                self.functions.push(init);
                self.shared.insert(key, id);
                call!(Global, Word(id as u64))
            }
            Nat(n) => call!(Number, literal(&n.to_string())),
            Str(parts) => {
                let mut s = call!(Vector);
                for p in parts.iter() {
                    let x = match p {
                        Part::Literal(s) => call!(Text, literal(s)),
                        Part::Output(drv) => call!(
                            Render,
                            self.object(Export::Selected {
                                drv: drv.clone(),
                                name: "out".into()
                            })
                        ),
                        Part::Named { drv, name } => call!(
                            Render,
                            self.object(Export::Selected {
                                drv: drv.clone(),
                                name: name.clone()
                            })
                        ),
                        Part::Store(k) => call!(Render, self.object(Export::Store(k.clone()))),
                        Part::Producer(_) => bail!("cannot interpolate a producer"),
                    };
                    s = call!(Push, s, x);
                }
                call!(Concat, s)
            }
            Seq(xs) => call!(List, self.values(xs.iter())?),
            Rec(fs) => {
                let mut r = call!(Record);
                for (k, x) in fs.iter() {
                    r = call!(Insert, r, literal(k), self.value(x)?);
                }
                r
            }
            Closure(e, b, t) => lambda(self.environment(e, t)?, *b, self.function(t)?),
            Implicit(x) => call!(Hidden, self.value(x)?),
            Ctor(k, _, args) => call!(
                Constructor,
                literal(k),
                mask(&self.machine.layouts[k]),
                self.values(args)?
            ),
            Handler(i, args) => self.local(*i, args)?,
            Host(op, slots, args) => {
                self.selects |= matches!(op, HostOp::Output);
                self.rpc |= matches!(
                    op,
                    HostOp::PersistText | HostOp::PersistBytes | HostOp::Node | HostOp::Workspace
                );
                let tag = match op {
                    HostOp::Pure => HostTag::Pure,
                    HostOp::Bind => HostTag::Bind,
                    HostOp::FailBuild => HostTag::FailBuild,
                    HostOp::ReadText => HostTag::ReadText,
                    HostOp::ReadBytes => HostTag::ReadBytes,
                    HostOp::PersistText => HostTag::PersistText,
                    HostOp::PersistBytes => HostTag::PersistBytes,
                    HostOp::Independent => HostTag::Independent,
                    HostOp::Workspace => HostTag::Workspace,
                    HostOp::Utf8Bytes => HostTag::Utf8Bytes,
                    HostOp::DecodeUtf8 => HostTag::DecodeUtf8,
                    HostOp::Concat => HostTag::Concat,
                    HostOp::HasPrefix => HostTag::HasPrefix,
                    HostOp::Node => HostTag::Node,
                    HostOp::Output => HostTag::Output,
                    HostOp::Render => HostTag::Render,
                    HostOp::Replace => HostTag::Replace,
                    HostOp::Transfer => HostTag::Transfer,
                    HostOp::Probe => HostTag::Probe,
                    HostOp::Compile | HostOp::Chunks | HostOp::PublishImage => {
                        bail!("cannot stage a machine image from runtime data")
                    }
                };
                call!(Host, Word(tag as u64), mask(slots), self.values(args)?)
            }
            Integer(op, args) => {
                use compact::Integer::*;
                let tag = match op {
                    Add => 0,
                    Subtract => 1,
                    Multiply => 2,
                    Quotient => 3,
                };
                call!(Arithmetic, Word(tag), self.values(args)?)
            }
            Lists(op, args) => {
                use compact::ListOp::*;
                let (tag, p) = match op {
                    Pairs(p) => (0, p),
                    Lengths(p) => (1, p),
                };
                let bits = p.both_empty as u64
                    | ((p.left_empty as u64) << 1)
                    | ((p.right_empty as u64) << 2)
                    | ((p.mismatch as u64) << 3);
                call!(Comparison, Word(tag), Word(bits), self.values(args)?)
            }
            Eliminator(r, args) => {
                let mut layout = call!(
                    Layout,
                    Word((r.kind == Elimination::Rec) as u64),
                    Word(r.implicit as u64),
                    Word(r.scrutinee() as u64)
                );
                for (k, children) in &r.branches {
                    let children = children
                        .iter()
                        .flat_map(|&i| (i as u64).to_le_bytes())
                        .collect();
                    layout = call!(Branch, layout, literal(k), Expr::Data(children));
                }
                call!(Eliminate, layout, self.values(args)?)
            }
            Transport(n) => call!(Transport, Word(*n as u64)),
            Erased => call!(Unit),
            Object(r) => self.object(r.clone()),
            Build(c) => self.job(c)?,
            RuntimeText(_) | Image(..) => {
                bail!("unsupported staged capture in ordinary Build function")
            }
        })
    }
}
