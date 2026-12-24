//! Reduction of Build values. Only replayed closures (and their shared
//! environments) cross a bind. No path lookup or artifact IO occurs here.
use super::*;

#[derive(Debug, Clone)]
pub(super) enum Computation<'p> {
    Pure(Value<'p>),
    Local(usize, Vec<Value<'p>>),
    Sequence(Vec<Vec<Value<'p>>>, Rc<Self>),
    Failed(String),
    ReadText(Export),
    ReadBytes(Export),
    ReadMember(Export, Vec<String>),
    Bind(Rc<Self>, Value<'p>),
    Both(Rc<Self>, Rc<Self>),
}

/// The visible frontier, not a serialization of executable closures. A
/// continuation may change the whole export collection after this frontier.
#[derive(Debug, Serialize, PartialEq, Eq)]
pub enum Frontier {
    ReadText(Export),
    ReadBytes(Export),
    ReadMember { root: Export, parts: Vec<String> },
    Independent(Vec<Frontier>),
}
impl Frontier {
    pub fn inputs(&self) -> Vec<&Export> {
        match self {
            Self::ReadText(r) | Self::ReadBytes(r) => vec![r],
            Self::ReadMember { root, .. } => vec![root],
            Self::Independent(children) => children.iter().flat_map(Self::inputs).collect(),
        }
    }
}
impl Computation<'_> {
    pub(super) fn frontier(&self) -> Option<Frontier> {
        match self {
            Self::Local(..) | Self::Sequence(..) => None,
            Self::Pure(_) | Self::Failed(_) => None,
            Self::ReadBytes(r) => Some(Frontier::ReadBytes(r.clone())),
            Self::ReadMember(root, parts) => Some(Frontier::ReadMember {
                root: root.clone(),
                parts: parts.clone(),
            }),
            Self::ReadText(r) => Some(Frontier::ReadText(r.clone())),
            Self::Bind(first, _) => first.frontier(),
            Self::Both(a, b) => Some(Frontier::Independent(
                [a, b].into_iter().filter_map(|c| c.frontier()).collect(),
            )),
        }
    }
}

impl<'p> Machine<'p> {
    pub(super) fn chain(
        &mut self,
        first: &Rc<Computation<'p>>,
        k: &Value<'p>,
    ) -> Result<Value<'p>> {
        use Computation::*;
        match first.as_ref() {
            Pure(x) => {
                // A selected Build may keep pure payloads suspended, exactly
                // like ordinary lambda arguments. Strict operations still
                // consume a forced value.
                let x = if matches!(k, Closure(..) | Host(HostOp::Pure, ..)) {
                    x.clone()
                } else {
                    self.force(x)?
                };
                self.apply(k.clone(), x)
            }
            Failed(_) => Ok(Build(first.clone())),
            _ => Ok(Build(Rc::new(Bind(first.clone(), k.clone())))),
        }
    }

    pub(super) fn pair(first: Value<'p>, second: Value<'p>) -> Value<'p> {
        product::pair(
            first,
            second,
            |name, args| Ctor(name.into(), 0, args),
            |x| Implicit(Box::new(x)),
            |key| Str(Rc::new(vec![Part::Literal(key.into())])),
            Erased,
        )
    }

    pub(super) fn both(a: &Rc<Computation<'p>>, b: &Rc<Computation<'p>>) -> Value<'p> {
        use Computation::*;
        Build(match (a.as_ref(), b.as_ref()) {
            (Failed(_), _) => a.clone(),
            (_, Failed(_)) => b.clone(),
            (Pure(x), Pure(y)) => Rc::new(Pure(Self::pair(x.clone(), y.clone()))),
            _ => Rc::new(Both(a.clone(), b.clone())),
        })
    }

    // The legacy adapter is observationally pure. Do not recursively unwrap
    // Build (Build a), nor force siblings when selecting a record field.
    pub(super) fn result(&mut self, program: &'p Verified) -> Result<Value<'p>> {
        let value = self.run(program)?;
        if let Build(c) = &value {
            match c.as_ref() {
                Computation::Pure(x) => return self.force(x),
                Computation::Failed(msg) => bail!("build failed: {msg}"),
                _ => (),
            }
        }
        Ok(value)
    }
}

pub(super) fn exports<'p>(result: Value<'p>) -> Result<Rc<Env<'p>>> {
    if let KnownMap(fields) = result {
        return Ok(fields);
    }
    if let Some(fields) = result.row_fields() {
        return Ok(Rc::new(fields));
    }
    if let Ctor(name, 0, fields) = result
        && name == "Exports"
        && let [Seq(entries)] = fields.as_slice()
    {
        let mut outputs = Env::new();
        for entry in entries.iter() {
            let Ctor(tag, 0, args) = entry else {
                bail!("expected ObjectEntry")
            };
            ensure!(
                matches!(tag.as_str(), "ExportDrv" | "ExportStore"),
                "expected ObjectEntry"
            );
            let [key, object] = args.as_slice() else {
                bail!("invalid ObjectEntry")
            };
            let key = key.plain()?;
            ensure!(
                naktam_core::objects::valid_key(&key),
                "invalid export name {key:?}"
            );
            ensure!(
                outputs
                    .insert(key.clone(), Rc::new(object.clone()))
                    .is_none(),
                "duplicate export `{key}`"
            );
        }
        return Ok(Rc::new(outputs));
    }
    bail!("main must return a record of derivations or store objects, or Objects")
}

pub(super) fn deferred(c: &Computation<'_>) -> Result<Frontier> {
    c.frontier().context("expected a deferred computation")
}
