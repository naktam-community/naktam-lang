//! A sequence of runs ending in a capture has a first-order boundary: argv
//! and bindings enter the worker, and only the final stdout leaves it. Keep
//! both checked result adapters in the worker, not a guessed byte conversion.
use super::*;

const ADAPTERS: [&str; 2] = ["Std.Scope.received", "Std.Build.finishBytes"];

impl<'p> Compiler<'_, 'p> {
    fn command_worker(&self) -> Result<Program> {
        let mut worker = self.worker_compiler();
        worker.functions.push(Word(0));
        for (i, name) in ADAPTERS.iter().enumerate() {
            worker.functions[i] = worker.global(name)?;
        }
        worker.check_isolation()?;
        Ok(identity::program(6, worker.functions, 0))
    }

    // A deferred workspace sees these exact closures too. Comparing closure
    // identities avoids assuming an arbitrary byte continuation is transparent.
    pub(super) fn command_worker_args(&mut self, mut args: Expr) -> Result<Expr> {
        if !ADAPTERS
            .iter()
            .all(|k| self.machine.globals.contains_key(*k))
        {
            return Ok(args);
        }
        let program = self.command_worker()?;
        let workers = self.workers.as_mut().unwrap();
        let slot = workers.len();
        workers.push(program);
        args = call!(
            Push,
            args,
            call!(Text, literal(&format!("naktamWorker{slot}")))
        );
        for name in ADAPTERS {
            args = call!(Push, args, self.global(name)?);
        }
        Ok(args)
    }

    pub(super) fn commands(
        &self,
        id: usize,
        job: &Computation<'p>,
    ) -> Result<Option<(Program, Vec<ContextText>)>> {
        use Computation::*;
        let Sequence(prefix, end) = job else {
            return Ok(None);
        };
        let Some(program) = self.machine.verified else {
            return Ok(None);
        };
        let mut tail = end.as_ref();
        for name in ADAPTERS.iter().rev() {
            let Bind(prev, Closure(_, _, body)) = tail else {
                return Ok(None);
            };
            let Some(T::Lam(_, _, expected)) = program.definitions().get(*name) else {
                return Ok(None);
            };
            if !std::ptr::eq(*body, expected.as_ref()) {
                return Ok(None);
            }
            tail = prev;
        }
        let Local(scope, last) = tail else {
            return Ok(None);
        };
        if *scope != id {
            return Ok(None);
        }
        let mut argv = Vec::new();
        for (i, args) in prefix.iter().chain([last]).enumerate() {
            let [op, Seq(xs), Seq(vars), Seq(data)] = args.as_slice() else {
                return Ok(None);
            };
            let expected = if i == prefix.len() { "capture" } else { "run" };
            if op.plain()? != expected || !data.is_empty() {
                return Ok(None);
            }
            argv.push(vec![Part::Literal(format!("{}:{}", xs.len(), vars.len()))]);
            for x in xs.iter().chain(vars.iter()) {
                argv.push(x.text()?.clone());
            }
        }
        Ok(Some((self.command_worker()?, argv)))
    }
}
