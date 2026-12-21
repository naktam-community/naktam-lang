//! Closure conversion for the general builder. Code generation is pure: it
//! visits replayed code and captured values, never concrete paths or files.
//! Each lambda becomes a native function with an explicit environment. Only
//! the registration backend invokes the native toolchain.
use super::*;
use std::{collections::BTreeSet, fmt::Write};

#[derive(Debug)]
pub struct Native {
    pub source: String,
    pub captures: Vec<Export>,
    pub generator: bool,
}

struct Compiler<'a, 'p> {
    machine: &'a Machine<'p>,
    functions: String,
    next: usize,
    rpc: bool,
    selects: bool,
    globals: BTreeMap<String, usize>,
    captures: Vec<Export>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Product {
    Exports,
    Text,
    Bytes,
}

pub(super) fn generate<'p>(
    m: &Machine<'p>,
    c: &Computation<'p>,
    product: Product,
) -> Result<Derivation> {
    let mut compiler = Compiler {
        machine: m,
        functions: String::new(),
        next: 0,
        rpc: product == Product::Exports,
        selects: false,
        globals: BTreeMap::new(),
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
    let mut source = include_str!("residual/runtime.rs").to_string();
    source.push_str(include_str!("residual/natural.rs"));
    source.push_str("mod objects {\n");
    source.push_str(include_str!("../../core/src/objects.rs"));
    source.push_str("}\n");
    source.push_str(include_str!("residual/graph.rs"));
    source.push_str(&compiler.functions);
    writeln!(
        source,
        "fn program() -> V {{ {body} }}\nconst PRODUCT: Product = Product::{product:?};"
    )?;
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
        .collect();
    let (name, persistence) = match product {
        Product::Exports => ("naktam-exports", None),
        Product::Text => ("naktam-text-v1", Some("Text/utf8-v1")),
        Product::Bytes => ("naktam-bytes-v1", Some("Bytes/raw-v1")),
    };
    Ok(Derivation {
        native: Some(Native {
            source,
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
    fn object(&mut self, r: Export) -> String {
        let slot = self
            .captures
            .iter()
            .position(|x| x == &r)
            .unwrap_or_else(|| {
                self.captures.push(r);
                self.captures.len() - 1
            });
        format!("capture({slot})")
    }
    fn job(&mut self, c: &Computation<'p>) -> Result<String> {
        use Computation::*;
        Ok(match c {
            Pure(x) => format!("pure({})", self.value(x)?),
            Failed(s) => format!("failed({s:?})"),
            ReadText(r) | ReadBytes(r) => format!(
                "read({}, {})",
                self.object(r.clone()),
                matches!(c, ReadBytes(_))
            ),
            Bind(a, b) => format!("bind({}, {})", self.job(a)?, self.value(b)?),
            Both(a, b) => format!("both({}, {})", self.job(a)?, self.job(b)?),
        })
    }
    fn global(&mut self, name: &str) -> Result<String> {
        if let Some(id) = self.globals.get(name) {
            return Ok(format!("g{id}()"));
        }
        if let Some(v) = self.machine.globals.get(name) {
            let id = self.globals.len();
            self.globals.insert(name.into(), id);
            let x = self.value(v)?;
            writeln!(
                self.functions,
                "fn g{id}() -> V {{ thread_local! {{static X: V = {x};}} X.with(Clone::clone) }}"
            )?;
            return Ok(format!("g{id}()"));
        }
        Ok(if name == compact::ZERO {
            "num(0)".into()
        } else if let Some(mask) = self.machine.layouts.get(name) {
            format!("constructor({name:?}, &{mask:?}, vec![])")
        } else {
            "Unit".into()
        })
    }
    fn function(&mut self, t: &'p T) -> Result<String> {
        let code = self.term(t)?;
        let id = self.next;
        self.next += 1;
        writeln!(self.functions, "fn f{id}(e: &Env) -> V {{ {code} }}")?;
        Ok(format!("f{id}"))
    }
    fn term(&mut self, t: &'p T) -> Result<String> {
        Ok(match t {
            T::Meta(n) | T::Certificate(n) | T::Case(n, _) => match *n {},
            T::Local(i, _) => format!("force(&e[&{i}])"),
            T::Const(n) => self.global(n)?,
            T::Ann(x, _) => self.term(x)?,
            T::Lam(b, _, body) => lambda("e.clone()", *b, &self.function(body)?),
            T::App(f, xs) => {
                let mut s = format!("{{ let f = {};", self.term(f)?);
                for x in xs {
                    write!(s, "let f = apply(f, delayed(e, {}));", self.function(x)?)?;
                }
                s + "f }"
            }
            T::Nat(n) => format!("number(\"{n}\")"),
            T::Text(x) => format!("text({x:?})"),
            T::List(xs) => {
                let mut s = "list(vec![".to_string();
                for x in xs {
                    write!(s, "{},", self.term(x)?)?;
                }
                s + "])"
            }
            T::Record(fs) => {
                let mut s = "record(vec![".to_string();
                for (k, x) in fs {
                    write!(s, "({k:?},delayed(e, {})),", self.function(x)?)?;
                }
                s + "])"
            }
            T::Proj(x, k) => format!("field({}, {k:?})", self.term(x)?),
            T::Pi(..) | T::Row(_) => "Unit".into(),
        })
    }
    fn environment(&mut self, env: &Locals<'p>, term: &'p T) -> Result<String> {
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
        let mut s = "Env::from([".to_string();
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
            write!(s, "({id},{code}),")?;
        }
        Ok(s + "])")
    }
    fn values<'v>(&mut self, xs: impl IntoIterator<Item = &'v Value<'p>>) -> Result<String>
    where
        'p: 'v,
    {
        let mut s = "vec![".to_string();
        for x in xs {
            write!(s, "{},", self.value(x)?)?;
        }
        Ok(s + "]")
    }
    fn value(&mut self, v: &Value<'p>) -> Result<String> {
        Ok(match v {
            Deferred(cell) => match &*cell.try_borrow().context("recursive native capture")? {
                Suspension::Ready(v) => self.value(v)?,
                Suspension::Pending(e, t) => format!(
                    "delayed(&{}, {})",
                    self.environment(e, t)?,
                    self.function(t)?
                ),
            },
            Nat(n) => format!("number(\"{n}\")"),
            Str(parts) => {
                let mut s = "concat(vec![".to_string();
                for p in parts.iter() {
                    let r = match p {
                        Part::Literal(x) => {
                            write!(s, "text({x:?}),")?;
                            continue;
                        }
                        Part::Output(drv) => Export::Selected {
                            drv: drv.clone(),
                            name: "out".into(),
                        },
                        Part::Named { drv, name } => Export::Selected {
                            drv: drv.clone(),
                            name: name.clone(),
                        },
                        Part::Store(k) => Export::Store(k.clone()),
                        Part::Producer(_) => bail!("cannot interpolate a producer"),
                    };
                    write!(s, "render({}),", self.object(r))?;
                }
                s + "])"
            }
            Seq(xs) => format!("list({})", self.values(xs.iter())?),
            Rec(fs) => {
                let mut s = "record(vec![".to_string();
                for (k, x) in fs.iter() {
                    write!(s, "({k:?},{}),", self.value(x)?)?;
                }
                s + "])"
            }
            Closure(env, b, body) => {
                lambda(&self.environment(env, body)?, *b, &self.function(body)?)
            }
            Implicit(x) => format!("Hidden(Rc::new({}))", self.value(x)?),
            Ctor(k, _, args) => format!(
                "constructor({k:?}, &{:?}, {})",
                self.machine.layouts[k],
                self.values(args)?
            ),
            Host(op, slots, args) => {
                self.selects |= matches!(op, HostOp::Output);
                self.rpc |= matches!(
                    op,
                    HostOp::PersistText | HostOp::PersistBytes | HostOp::Node
                );
                ensure!(
                    !matches!(op, HostOp::Compile | HostOp::Chunks),
                    "cannot stage a machine image from runtime data"
                );
                format!("host(Op::{op:?}, &{slots:?}, {})", self.values(args)?)
            }
            Integer(op, args) => format!("arithmetic(Arithmetic::{op:?}, {})", self.values(args)?),
            Lists(op, args) => format!("comparison(OpList::{op:?}, {})", self.values(args)?),
            Eliminator(r, args) => {
                let mut branches = String::new();
                for (k, children) in &r.branches {
                    write!(branches, "({k:?},&{children:?}),")?;
                }
                format!(
                    "eliminator(&Layout {{ rec: {}, implicit:{}, index:{}, branches: &[{branches}] }}, {})",
                    r.kind == Elimination::Rec,
                    r.implicit,
                    r.scrutinee(),
                    self.values(args)?
                )
            }
            Transport(n) => format!("transport({n})"),
            Erased => "Unit".into(),
            Object(r) => self.object(r.clone()),
            Build(c) => self.job(c)?,
            RuntimeText(_) | Image(..) => {
                bail!("unsupported staged capture in ordinary Build function")
            }
        })
    }
}
fn lambda(env: &str, b: Binder, body: &str) -> String {
    let mask = (0..8).fold(0u8, |m, i| m | ((b.discards(i) as u8) << i));
    format!("lambda({env}, {}, {mask}, {body})", b.id)
}
