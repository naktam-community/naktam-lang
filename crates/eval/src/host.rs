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
                let Seq(vs) = args else {
                    bail!("expected args list")
                };
                let Rec(vars) = vars else {
                    bail!("expected environment record")
                };
                let env = vars
                    .iter()
                    .map(|(k, v)| Ok((k.clone(), self.force(v)?.text()?.clone())))
                    .collect::<Result<_>>()?;
                let sha256 = match hash {
                    Ctor(n, 0, _) if n == "None" => None,
                    Ctor(n, 0, fields) if n == "Some" => Some(fields[1].plain()?),
                    _ => bail!("expected optional hash"),
                };
                let Seq(outputs) = outputs else {
                    bail!("expected outputs list")
                };
                let d = Derivation {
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
            (HostOp::Concat, [Seq(xs)]) => {
                let mut parts = vec![];
                for x in xs.iter() {
                    parts.extend(x.text()?.iter().cloned());
                }
                Ok(Str(Rc::new(parts)))
            }
            (HostOp::Probe, [r, k, _, hit, miss]) => {
                match self.optional_field(r, &k.plain()?)? {
                    Some(v) => self.apply(hit.clone(), v),
                    // No valid membership witness exists on a miss.
                    // The refutation has no executable application;
                    // the empty eliminator rejects Erased as a value.
                    None => self.apply(miss.clone(), Erased),
                }
            }
            (HostOp::Transfer, [Seq(src), Seq(dst), Rec(base), Rec(patch)]) => {
                let src = src
                    .iter()
                    .map(Value::plain_str)
                    .collect::<Result<Vec<_>>>()?;
                let dst = dst
                    .iter()
                    .map(Value::plain_str)
                    .collect::<Result<Vec<_>>>()?;
                Ok(Rec(Rc::new(compact::transfer(
                    base,
                    patch,
                    src.iter().map(AsRef::as_ref),
                    dst.iter().map(AsRef::as_ref),
                ))))
            }
            (HostOp::Replace, [Rec(a), Rec(b)]) => {
                let keys = b.keys().map(String::as_str);
                Ok(Rec(Rc::new(compact::transfer(a, b, keys.clone(), keys))))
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
            types: BTreeMap::new(),
            constructors: BTreeMap::new(),
            keys: vec![],
            stores: BTreeMap::new(),
        })
        .unwrap();
        let mut m = Machine::default();
        m.install_hosts(&program);
        assert_eq!(m.globals.len(), 10);
        for (name, mask) in program.host_layouts() {
            if matches!(
                name.as_str(),
                "Text"
                    | "Schema"
                    | "Record"
                    | "KnownMap"
                    | "Drv"
                    | "Store"
                    | "NativeImage"
                    | "#row.schemaKeys"
                    | "#row.write"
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
