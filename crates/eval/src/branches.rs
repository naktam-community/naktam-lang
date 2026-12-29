//! Strict independent jobs share read-only bindings. Each candidate may
//! construct one ordinary producer and return its handle, or return a plain
//! value. No thunk, deferred continuation, cache or workspace is published
//! by a candidate. Unsupported shapes fall back before committing anything.
use super::*;
use naktam_core::parallel;

impl<'p> Machine<'p> {
    pub(super) fn branches(
        &mut self,
        env: &Arc<Locals<'p>>,
        terms: Vec<&'p T>,
    ) -> Option<Vec<Value<'p>>> {
        if self.demand
            || self.specializing
            || self.active_scope.is_some()
            || self.branch_base.is_some()
            || terms.len() < 2
            || parallel::width() < 2
            || !self.pure_bytes.is_empty()
        {
            return None;
        }
        let base = self.nodes.len();
        let results = parallel::map(terms, |term| {
            let mut worker = Machine {
                verified: self.verified,
                globals: self.globals.clone(),
                layouts: self.layouts.clone(),
                branch_base: Some(base),
                ..Machine::default()
            };
            let Build(job) = worker.eval(env, term).ok()? else {
                return None;
            };
            let Computation::Pure(value) = job.as_ref() else {
                return None;
            };
            match value {
                Object(_) => (),
                Str(_) | Nat(_) if worker.nodes.is_empty() => (),
                _ => return None,
            }
            Some((value.clone(), worker.nodes.pop()))
        })
        .into_iter()
        .collect::<Option<Vec<_>>>()?;
        // All incoming edges refer to the shared prefix. A single new
        // producer cannot reference itself. Rebase only its outgoing handle,
        // never the prefix, a named selection, or the order of the branches.
        let mut jobs = Vec::with_capacity(results.len());
        for (mut value, node) in results {
            if let Some(node) = node {
                if let Object(
                    Export::Drv(Ref::Node(i))
                    | Export::Selected {
                        drv: Ref::Node(i), ..
                    },
                ) = &mut value
                    && *i == base
                {
                    *i = self.nodes.len();
                }
                self.nodes.push(node);
            }
            jobs.push(Build(Arc::new(Computation::Pure(value))));
        }
        Some(jobs)
    }

    // A literal collection has a strict, known field order. Evaluate the
    // fields in parallel but keep the checked spine and ordinary dictionary
    // implementation. A computed row or a selected graph stays demand-driven.
    pub(super) fn collected(
        &mut self,
        env: &Arc<Locals<'p>>,
        row: &'p T,
    ) -> Result<Option<Value<'p>>> {
        let Some(fields) = row.product_values() else {
            return Ok(None);
        };
        let Some(jobs) = self.branches(env, fields.into_iter().map(|(_, v)| v).collect()) else {
            return Ok(None);
        };
        let mut jobs = jobs.into_iter();
        let result = self.spine(env, row, &mut jobs)?;
        ensure!(jobs.next().is_none(), "unconsumed collection fields");
        Ok(Some(result))
    }

    fn spine(
        &mut self,
        env: &Arc<Locals<'p>>,
        row: &'p T,
        jobs: &mut impl Iterator<Item = Value<'p>>,
    ) -> Result<Value<'p>> {
        let (head, args) = row.split();
        let mut value = self.eval(env, head)?;
        for (i, x) in args.iter().enumerate() {
            let arg = match product::slot(row.named().0, i) {
                product::Slot::Index => Erased,
                product::Slot::Field => jobs.next().context("missing collection field")?,
                product::Slot::Ordinary if matches!(x, T::Text(_) | T::List(_)) => {
                    self.eval(env, x)?
                }
                product::Slot::Ordinary => self.spine(env, x, jobs)?,
            };
            value = self.apply(value, arg)?;
        }
        Ok(value)
    }
}
