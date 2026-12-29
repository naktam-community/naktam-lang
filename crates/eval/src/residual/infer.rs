//! Isolate checked data computations inside a deferred export generator.
use super::*;
mod closure;
mod projection;
mod provenance;
mod reference;
mod wrapper;
pub(super) use closure::Origins;
use closure::{Plan, Scope};
use reference::Wire;

// Describe only data layouts whose interpretation is fixed by kernel replay.
// References require separate evidence about their reader (see reference.rs).
fn shape(ty: &T, out: &mut Vec<u8>, record: bool) -> Option<()> {
    match ty.named() {
        ("Text", []) => out.push(b't'),
        ("Nat", []) => out.push(b'n'),
        ("Bool", []) => out.push(b'b'),
        _ if ty.is_artifact() => out.push(b's'),
        ("List", [a]) => {
            out.push(b'l');
            shape(a, out, false)?;
        }
        ("#product.Row", [T::List(keys), payload]) if record => {
            out.push(b'r');
            out.extend_from_slice(&(keys.len() as u32).to_le_bytes());
            let mut cell = payload;
            for key in keys {
                let T::Text(key) = key else { return None };
                let ("#product.Cell", [T::Text(label), field, tail]) = cell.named() else {
                    return None;
                };
                if label != key {
                    return None;
                }
                cell = tail;
                out.extend_from_slice(&(key.len() as u32).to_le_bytes());
                out.extend_from_slice(key.as_bytes());
                shape(field, out, false)?;
            }
            if !matches!(cell.named(), ("#product.End", [])) {
                return None;
            }
        }
        _ => return None,
    }
    Some(())
}

// For a monomorphic call the generator supplies the arguments. The worker
// runs the function, including any lexical bindings lifted with its code.
fn parameters<'p>(
    plan: &mut Plan<'p>,
    scope: &Scope<'p>,
    mut ty: &'p T,
    mut body: &'p T,
    arguments: &'p [T],
) -> Result<Vec<Option<usize>>> {
    let mut relevant = vec![];
    for arg in arguments {
        let (T::Pi(_, type_id, _, domain, range), T::Lam(binder, _, next)) = (ty, body) else {
            bail!("cannot match worker argument to a function parameter");
        };
        if range.any(&|t| matches!(t, T::Local(i, _) if *i == *type_id)) {
            bail!("dependent worker parameter");
        }
        relevant.push(if binder.discards(0) {
            None
        } else if let Some(slot) = plan.project_parameter(arg, domain, *binder, next, scope)? {
            Some(slot)
        } else {
            Some(plan.argument(arg, domain, true, scope)?)
        });
        ty = range;
        body = next;
    }
    if !matches!(ty.named(), ("Build", [_])) {
        bail!("worker call does not return a Build computation");
    }
    Ok(relevant)
}

impl<'p> Compiler<'_, 'p> {
    // Everything here is speculative. A rejection, including one from child
    // compilation, leaves the checked definition available in the generator.
    fn prepare_worker(&mut self, job: &'p T, wire: &Wire<'p>) -> Result<(Plan<'p>, Program)> {
        let program = self.machine.verified.context("missing checked program")?;
        let (head, arguments) = job.split();
        let scope = self
            .origins
            .scope(program, job)
            .context("missing lexical scope")?;
        let mut plan = Plan::default();
        let (computation, applied) = match head {
            T::Const(name)
                if let Some(ty) = program.definition_types().get(name)
                    && let Some(body) = program.definitions().get(name)
                    && !matches!(ty, T::Pi(naktam_core::Mode::Implicit, ..)) =>
            {
                let applied = parameters(&mut plan, scope, ty, body, arguments)?;
                if plan.captures.iter().any(|c| c.projection.is_some()) {
                    // Specialize this invocation only. Do not install the
                    // projected calling convention in the globals table.
                    ensure!(
                        !body.references_global(name),
                        "cannot specialize recursive record use"
                    );
                    (body, applied)
                } else {
                    (head, applied)
                }
            }
            _ => {
                let root = self.root.context("missing deferred continuation")?;
                let (term, applied) = if let Some((ty, body)) = closure::local_function(scope, head)
                {
                    (head, parameters(&mut plan, scope, ty, body, arguments)?)
                } else {
                    (job, vec![])
                };
                plan.close(self.machine, term, root, scope)?;
                (term, applied)
            }
        };
        if plan
            .captures
            .iter()
            .any(|c| c.projection.as_ref().is_some_and(|p| p.list))
        {
            ensure!(
                program.definitions().contains_key("Std.List.map"),
                "missing checked list projection"
            );
        }
        let mut child = self.worker_compiler();
        let mut job = plan.compile(&mut child, computation)?;
        for slot in applied {
            let value = match slot {
                Some(i) => call!(Lookup, Expr::Env, Word(i as u64)),
                None => call!(Unit),
            };
            job = call!(Apply, job, value);
        }
        let encoded = call!(Apply, child.global("#worker.encodeValue")?, call!(Unit));
        let encoded = call!(Apply, call!(Apply, encoded, wire.compile(&mut child)?), job);
        child.functions[0] = plan.restore(&mut child, encoded)?;
        child.check_isolation()?;
        let program = identity::program(5, child.functions, plan.captures.len());
        Ok((plan, program))
    }

    fn forwarded_call(
        &mut self,
        call: &'p T,
        target: impl Fn(&str) -> bool,
    ) -> Option<wrapper::Call<'p>> {
        let program = self.machine.verified?;
        let (head, args) = call.split();
        let scope = if matches!(head, T::Local(..)) {
            self.origins.scope(program, call)
        } else {
            None
        };
        wrapper::resolve(program, head, args, scope, target)
    }

    // A helper can fix the output name, reorder arguments or forward to
    // another module. Only the actual operands of the replayed host call
    // count; a Store result type alone says nothing about its provenance.
    pub(super) fn output_selection(
        &mut self,
        call: &'p T,
    ) -> Option<(&'p T, &'p str, lexical::Selection)> {
        use lexical::Selection;
        let machine = self.machine;
        let output = |op: &str| {
            matches!(machine.globals.get(op).map(Arc::as_ref),
            Some(Host(HostOp::Output, _, args)) if args.is_empty())
        };
        let selection = |op: &str| {
            if output(op) {
                Some(Selection::Raw)
            } else if op == "Std.Object.select"
                && machine.verified.is_some_and(lexical::selected_ref_adapter)
            {
                Some(Selection::Reference)
            } else {
                None
            }
        };
        let T::App(head, args) = call else {
            return None;
        };
        match head.as_ref() {
            T::Const(op) if let Some(kind) = selection(op) => {
                let [producer, T::Text(name)] = args.as_slice() else {
                    return None;
                };
                return Some((producer, name, kind));
            }
            T::Const(op) => {
                // Don't walk unrelated definitions during capture analysis.
                let mut ty = machine.verified?.definition_types().get(op)?;
                for _ in args {
                    let T::Pi(_, _, _, _, result) = ty else {
                        return None;
                    };
                    ty = result;
                }
                if !ty.is_artifact()
                    && !matches!(ty.named(), ("Ref", [_]) | ("Std.Object.StoreRef", []))
                {
                    return None;
                }
            }
            T::Local(..) => (),
            _ => return None,
        }
        let resolved = self.forwarded_call(call, |op| selection(op).is_some())?;
        let [producer, T::Text(name)] = resolved.args.as_slice() else {
            return None;
        };
        Some((producer, name, selection(resolved.name)?))
    }

    pub(super) fn forwarding_worker(&mut self, call: &'p T) -> Result<Option<Expr>> {
        if self.workers.is_none() {
            return Ok(None);
        }
        let Some(call) = self.forwarded_call(call, |name| {
            matches!(name, "Std.Persist.persist" | "Std.Interface.persist")
        }) else {
            return Ok(None);
        };
        self.inferred_worker(call.name, &call.args, &call.via)
    }

    pub(super) fn inferred_worker(
        &mut self,
        name: &str,
        args: &[&'p T],
        via: &[String],
    ) -> Result<Option<Expr>> {
        if self.workers.is_none() {
            return Ok(None);
        }
        let (job, result, wire, saved) = match (name, args) {
            ("Std.Persist.persist", [ty, result, dictionary, job]) => {
                let wire = Wire::dictionary(dictionary);
                if wire.is_none() && !matches!(ty.named(), ("Build", [_])) {
                    return Ok(None);
                }
                (*job, result.to_string(), wire, None)
            }
            ("Std.Interface.persist", [_, ty, format, _, job]) => (
                *job,
                format!("Std.Interface.Saved ({ty}) ({format})"),
                Wire::from_terms("Std.Interface.wire", [ty, format]),
                Some([*ty, *format]),
            ),
            _ => return Ok(None),
        };
        let site = |execution| {
            let mut site = PersistenceSite::new(job, &result, execution);
            if !via.is_empty() {
                site.job = format!("{} (via {})", site.job, via.join(" -> "));
            }
            site
        };
        let Some(wire) = wire else {
            let reason = if saved.is_some() {
                "expected a closed persistence format"
            } else {
                "expected P.plain or P.using with a closed codec dictionary"
            };
            self.persistence_sites
                .push(site(PersistenceExecution::Checked(reason.into())));
            return Ok(None);
        };
        // A bare pure value already has a writer. Do not introduce a new
        // producer just for passing a value through the capture ABI.
        if let ("monadPure" | "pure" | "Std.Build.pure", [.., value]) = job.named()
            && !matches!(value, T::App(..))
        {
            let execution = match job.named() {
                ("monadPure", [T::Const(m), T::Const(d), _, _])
                    if m == "Build" && d == "buildMonad" =>
                {
                    PersistenceExecution::Writer
                }
                ("monadPure", _) => PersistenceExecution::Checked(
                    "cannot identify the standard Build pure operation".into(),
                ),
                _ => PersistenceExecution::Writer,
            };
            self.persistence_sites.push(site(execution));
            return Ok(None);
        }
        let (plan, worker) = match self.prepare_worker(job, &wire) {
            Ok(prepared) => prepared,
            Err(reason) => {
                self.persistence_sites
                    .push(site(PersistenceExecution::Checked(reason.to_string())));
                return Ok(None);
            }
        };
        let mut values = call!(Vector);
        for capture in &plan.captures {
            let value = call!(Delay, current(), self.function(capture.term)?);
            let value = match &capture.projection {
                Some(projection) => projection.apply(self, value)?,
                None => value,
            };
            let value = match &capture.reader {
                Some(reader) => reader.sources(self, value)?,
                None => value,
            };
            values = call!(Push, values, value);
        }
        let workers = self.workers.as_mut().unwrap();
        let slot = workers.len();
        workers.push(worker);
        self.persistence_sites
            .push(site(PersistenceExecution::Worker {
                slot,
                explicit: false,
                restores_reader: plan.captures.iter().any(|c| c.reader.is_some()),
                captures: plan.captures.into_iter().map(|c| c.ty).collect(),
            }));
        let job = call!(
            InferredWorker,
            Word(slot as u64),
            Expr::Data(plan.shapes),
            values
        );
        // Checked adapters preserve both the exact reader and the Saved index.
        if let Some(args) = saved {
            let mut wrap = self.global("Std.Interface.workerResult")?;
            for arg in args {
                wrap = call!(Apply, wrap, call!(Delay, current(), self.function(arg)?));
            }
            return Ok(Some(call!(Apply, wrap, job)));
        }
        // The checked adapter provides exactly the caller's decoder.
        let wrap = call!(Apply, self.global("#worker.workerResult")?, call!(Unit));
        let wrap = call!(Apply, wrap, wire.compile(self)?);
        let thunk = call!(Apply, wrap, job);
        Ok(Some(call!(
            Apply,
            call!(Apply, self.global("#worker.run")?, call!(Unit)),
            thunk
        )))
    }
}
