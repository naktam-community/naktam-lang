//! Runtime bindings only. Having a checked telescope does not by itself
//! make a primitive executable: schema observations stay type-level.
use super::*;

impl<'p> Machine<'p> {
    pub(super) fn install_hosts(&mut self, verified: &'p Verified) {
        for (name, op, slots) in verified.host_bindings() {
            self.globals
                .insert(name.into(), Rc::new(Host(op, slots, vec![])));
        }
    }

    pub(super) fn host(&mut self, op: HostOp, args: &[Value<'p>]) -> Result<Value<'p>> {
        match (op, args) {
            (HostOp::Workspace, _) => self.workspace(args),
            (HostOp::Pure, [x]) => Ok(Build(Rc::new(Computation::Pure(x.clone())))),
            (HostOp::Bind, [Build(first), k]) => self.chain(first, k),
            (HostOp::Independent, [Build(a), Build(b)]) => Ok(Self::both(a, b)),
            (HostOp::PersistText, [Build(m)]) => self.persist(m, false),
            (HostOp::PersistBytes, [Build(m)]) => self.persist(m, true),
            (HostOp::ReadBytes, [Object(r)]) => {
                if let Export::Selected {
                    drv: Ref::Node(id),
                    name,
                } = r
                    && name == "out"
                    && let Some(value) = self.pure_bytes.get(id).cloned()
                    && let Ok(Seq(xs)) = self.force(&value)
                    && xs.iter().all(|x| matches!(x, Nat(n) if n.bits() <= 8))
                {
                    return Ok(Build(Rc::new(Computation::Pure(Seq(xs)))));
                }
                Ok(Build(Rc::new(Computation::ReadBytes(r.clone()))))
            }
            (HostOp::Utf8Bytes, [s]) => Ok(Seq(Rc::new(
                s.plain_str()?.bytes().map(|b| Nat(b.into())).collect(),
            ))),
            (HostOp::DecodeUtf8, [Seq(xs)]) => {
                let bytes: Option<Vec<u8>> = xs
                    .iter()
                    .map(|v| match v {
                        Nat(n) => n.try_into().ok(),
                        _ => None,
                    })
                    .collect();
                Ok(match bytes.and_then(|b| String::from_utf8(b).ok()) {
                    Some(s) => Ctor(
                        "Just".into(),
                        0,
                        Rc::new(vec![
                            Implicit(Box::new(Erased)),
                            Str(Rc::new(vec![Part::Literal(s)])),
                        ]),
                    ),
                    None => Ctor(
                        "Nothing".into(),
                        0,
                        Rc::new(vec![Implicit(Box::new(Erased))]),
                    ),
                })
            }
            (HostOp::ReadText, [Object(r)]) => Ok(Build(Rc::new(Computation::ReadText(r.clone())))),
            (HostOp::FailBuild, [message]) => {
                Ok(Build(Rc::new(Computation::Failed(message.plain()?))))
            }
            (HostOp::PublishImage, [name, image, argv]) => native::publish(self, name, image, argv),
            (HostOp::Compile, [arity, functions]) => native::compile(self, arity, functions),
            (HostOp::Chunks, [Image(image, _)]) => Ok(native::chunks(image)),
            (HostOp::Output, [Object(Export::Drv(d)), name]) => {
                let name = name.plain().context("output name must be context-free")?;
                Ok(Object(Export::Selected {
                    drv: d.clone(),
                    name,
                }))
            }
            (HostOp::Render, [Object(artifact)]) => {
                let part = match artifact {
                    Export::Store(k) => Part::Store(k.clone()),
                    Export::Selected { drv, name } if name == "out" => Part::Output(drv.clone()),
                    Export::Selected { drv, name } => Part::Named {
                        drv: drv.clone(),
                        name: name.clone(),
                    },
                    Export::Drv(_) => bail!("select an output before rendering a Drv"),
                };
                Ok(Str(Rc::new(vec![part])))
            }
            (HostOp::Node, [name, system, builder, args, vars, hash, outputs]) => {
                ensure!(!self.specializing, "recipe requires general lowering");
                let Seq(vs) = args else {
                    bail!("expected args list")
                };
                let env = vars
                    .row_fields()
                    .context("expected environment product")?
                    .into_iter()
                    .map(|(k, v)| Ok((k, self.force(&v)?.text()?.clone())))
                    .collect::<Result<_>>()?;
                let sha256 = match hash {
                    Ctor(n, 0, _) if n == "Nothing" => None,
                    Ctor(n, 0, fields) if n == "Just" => Some(fields[1].plain()?),
                    _ => bail!("expected optional hash"),
                };
                let Seq(outputs) = outputs else {
                    bail!("expected outputs list")
                };
                let d = Derivation {
                    workspace: None,
                    published: None,
                    native: None,
                    image: None,
                    persistence: None,
                    outputs: outputs.iter().map(Value::plain).collect::<Result<_>>()?,
                    sha256,
                    env,
                    name: name.plain()?,
                    system: system.plain()?,
                    builder: builder.text()?.clone(),
                    args: vs
                        .iter()
                        .map(|v| v.text().cloned())
                        .collect::<Result<_>>()?,
                };
                let index = self.nodes.len();
                self.nodes.push(d);
                Ok(Object(Export::Drv(Ref::Node(index))))
            }
            (HostOp::HasPrefix, [prefix, value]) => Ok(boolean(
                value.plain_str()?.starts_with(prefix.plain_str()?.as_ref()),
            )),
            (HostOp::Concat, [Seq(xs)]) if xs.iter().any(|x| matches!(x, RuntimeText(_))) => {
                let mut parts = vec![];
                for x in xs.iter() {
                    persist::extend(&mut parts, x)?;
                }
                Ok(RuntimeText(Rc::new(parts)))
            }
            (HostOp::Concat, [Seq(xs)]) => {
                let mut parts = vec![];
                for x in xs.iter() {
                    parts.extend(x.text()?.iter().cloned());
                }
                Ok(Str(Rc::new(parts)))
            }
            (HostOp::Probe, [KnownMap(r), k, _, hit, miss]) => {
                match r.get(&k.plain()?) {
                    Some(v) => {
                        let value = self.force(v)?;
                        self.apply(hit.clone(), value)
                    }
                    // No valid membership witness exists on a miss.
                    // The refutation has no executable application;
                    // the empty eliminator rejects Erased as a value.
                    None => self.apply(miss.clone(), Erased),
                }
            }
            (HostOp::Replace, [KnownMap(base), patch]) => {
                let fields = patch.row_fields().context("expected a map patch product")?;
                let mut result = base.clone();
                for (key, value) in fields {
                    *Rc::make_mut(&mut result)
                        .get_mut(&key)
                        .context("missing map binding")? = value;
                }
                Ok(KnownMap(result))
            }
            _ => bail!("invalid operands for {op:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_runtime_primitives_are_installed_and_each_prefix_keeps_explicit_slots() {
        let program = naktam_verify::verify(naktam_core::Program {
            items: vec![],
            export_refs: vec![],
            dictionary_imports: BTreeMap::new(),
            types: BTreeMap::new(),
            constructors: BTreeMap::new(),
            keys: vec![],
            stores: BTreeMap::new(),
        })
        .unwrap();
        let mut m = Machine::default();
        m.install_hosts(&program);
        assert_eq!(m.globals.len(), 21);
        assert!(!m.globals.contains_key("#row.transfer"));
        for (name, mask) in program.host_layouts() {
            if matches!(
                name.as_str(),
                "Build" | "Text" | "KnownMap" | "#identity.Handle" | "NativeImage"
            ) {
                assert!(!m.globals.contains_key(name));
                continue;
            }
            assert!(!mask.is_empty());
            let mut partial = m.globals[name].as_ref().clone();
            let mut expected = vec![];
            for (i, explicit) in mask.iter().enumerate() {
                let Host(_, slots, args) = &partial else {
                    panic!("early dispatch of {name}")
                };
                assert_eq!(*slots, &mask[i..]);
                assert_eq!(
                    args.iter().map(Value::show).collect::<Vec<_>>(),
                    expected,
                    "{name}"
                );
                if i + 1 < mask.len() {
                    if *explicit {
                        expected.push(i.to_string());
                    }
                    partial = m.apply(partial, Nat(i.into())).unwrap();
                }
            }
        }
    }
}
