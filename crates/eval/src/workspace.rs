//! Reduce only the statically known prefix of a scoped Build. A read or
//! capture suspends the continuation, not the enclosing workspace.
use super::*;

#[derive(Debug, Serialize)]
pub struct Description {
    pub result: String,
    pub operations: Vec<Operation>,
    pub deferred: bool,
}
#[derive(Debug, Serialize)]
pub struct Operation {
    pub op: String,
    pub arguments: Vec<ContextText>,
    pub bindings: Vec<ContextText>,
}

impl<'p> Machine<'p> {
    pub(super) fn workspace(&mut self, args: &[Value<'p>]) -> Result<Value<'p>> {
        let [name, system, Seq(keys), search, kind, body] = args else {
            bail!("invalid workspace")
        };
        ensure!(!self.specializing, "workspace needs general lowering");
        ensure!(
            self.active_scope.is_none(),
            "cannot open another workspace with live local state; publish first"
        );
        let id = self.scope_count;
        self.scope_count += 1;
        self.active_scope = Some(id);
        let prefix = self.scope_body(id, body);
        self.active_scope = None;
        let (job, operations, deferred) = prefix?;
        let mut d = residual::generate(self, &job, residual::Product::Workspace(id))?;
        ensure!(
            !d.native.as_ref().unwrap().generator,
            "cannot expand dependencies in an active workspace; publish local state first"
        );
        d.name = name.plain()?;
        d.system = system.plain()?;
        ensure!(
            d.system == "x86_64-linux",
            "unsupported workspace platform {}",
            d.system
        );
        d.outputs = keys.iter().map(Value::plain).collect::<Result<_>>()?;
        ensure!(
            d.outputs.iter().all(|key| !key.starts_with("naktam")),
            "reserved workspace output name"
        );
        d.env.insert("PATH".into(), search.text()?.clone());
        d.env.insert("naktamProduct".into(), kind.text()?.clone());
        d.workspace = Some(Description {
            result: kind.plain()?,
            operations,
            deferred,
        });
        let index = self.nodes.len();
        self.nodes.push(d);
        Ok(Build(Rc::new(Computation::Pure(Object(Export::Drv(
            Ref::Node(index),
        ))))))
    }

    fn scope_body(
        &mut self,
        id: usize,
        body: &Value<'p>,
    ) -> Result<(Computation<'p>, Vec<Operation>, bool)> {
        use Computation::*;
        let Build(mut c) = self.apply(body.clone(), Handler(id, vec![]))? else {
            bail!("expected workspace Build")
        };
        let mut stack = vec![];
        let mut ops = vec![];
        let mut code = vec![];
        let mut deferred = false;
        loop {
            let result = match c.as_ref() {
                Bind(first, k) => {
                    stack.push(k.clone());
                    c = first.clone();
                    continue;
                }
                Failed(_) => break,
                Pure(x) => x.clone(),
                Local(scope, args) => {
                    ensure!(*scope == id, "expired or foreign workspace handle");
                    let [op, Seq(xs), Seq(vars), _] = args.as_slice() else {
                        bail!("invalid workspace effect")
                    };
                    let op = op.plain()?;
                    let texts = |xs: &VecDeque<Value<'_>>| {
                        xs.iter()
                            .map(|v| v.text().cloned())
                            .collect::<Result<Vec<_>>>()
                    };
                    ops.push(Operation {
                        op: op.clone(),
                        arguments: texts(xs)?,
                        bindings: texts(vars)?,
                    });
                    if matches!(op.as_str(), "capture" | "read") {
                        deferred = true;
                        break;
                    }
                    code.push(args.clone());
                    Seq(Rc::default())
                }
                ReadText(_) | ReadBytes(_) => {
                    bail!("load dependencies before opening a workspace; publish local state first")
                }
                Both(..) => {
                    deferred = true;
                    break;
                }
                Sequence(..) => unreachable!(),
            };
            let Some(k) = stack.pop() else {
                c = Rc::new(Pure(self.force(&result)?));
                break;
            };
            let Build(next) = self.apply(k, result)? else {
                bail!("expected workspace continuation")
            };
            c = next;
        }
        if deferred {
            for k in stack.into_iter().rev() {
                c = Rc::new(Bind(c, k));
            }
        }
        Ok((Sequence(code, c), ops, deferred))
    }
}
