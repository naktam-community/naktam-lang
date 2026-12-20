//! Optional residual replay. Neither bootstrap nor reduced checking opens
//! a recursive binding, inverts a pattern or reads a proof slot.
use super::*;

// Residual recursion is a restricted application rule, never an assumption
// in globals. Only the first match after the lambda prefix opens this guard.
pub(super) struct Guard {
    pub(super) name: String,
    pub(super) position: usize,
    pub(super) smaller: Option<BTreeSet<Id>>,
}

impl Kernel {
    pub(crate) fn compat(prelude: &Checker) -> Self {
        Self {
            env: prelude.replay_context(),
            guard: None,
            compat: true,
            entry_type: None,
        }
    }

    pub(super) fn open_recursion(&mut self, n: &str, body: &Term) -> Checked<()> {
        ensure!(self.compat, "residual recursion in `{n}`");
        ensure!(
            self.env.signatures.contains_key(n),
            "missing signature for recursive definition `{n}`"
        );
        let mut position = 0;
        let mut root = body;
        while let Lam(_, _, next) = root {
            position += 1;
            root = next;
        }
        ensure!(
            matches!(root, Case(_)),
            "recursion requires a matching lambda on the decreasing parameter"
        );
        self.guard = Some(Guard {
            name: n.into(),
            position,
            smaller: None,
        });
        Ok(())
    }

    // Consume the submitted layout directly. Inversion may determine hidden
    // arguments, but all field domains and the final result are recovered
    // here from the admitted constructor, in runtime argument order.
    fn pattern(
        &mut self,
        pat: &Pattern,
        domain: &Term,
        mut smaller: Option<&mut BTreeSet<Id>>,
    ) -> Checked<Term> {
        if !pat.constructor {
            ensure!(
                pat.args.is_empty() && pat.name != "_" && pat.name != "#index",
                "incorrect pattern layout"
            );
            let id = self.env.id();
            if let Some(ids) = smaller {
                ids.insert(id);
            }
            let value = Local(id, pat.name.clone());
            self.env
                .bind(&pat.name, domain.clone(), value.clone(), None, false);
            return Ok(value);
        }
        let domain = self.env.nf(domain);
        ensure!(
            self.env
                .families
                .get(domain.named().0)
                .is_some_and(|cs| cs.contains(&pat.name)),
            "wrong pattern family"
        );
        let view = self
            .env
            .view(&pat.name, &domain)
            .filter(|v| v.compatible)
            .context("incompatible pattern indices")?;
        let mut ty = self.env.nf(&self.env.globals[&pat.name].ty);
        let mut value = c(&pat.name);
        let mut substitutions = Vec::new();
        ensure!(
            pat.args.len() == view.fields.len(),
            "incorrect pattern layout"
        );
        for (j, (child, (slot, _))) in pat.args.iter().zip(view.fields).enumerate() {
            use indices::Argument::*;
            let Pi(mode, i, _, field, rest) = ty else {
                bail!("extra pattern field")
            };
            let marker =
                |name: &str| !child.constructor && child.args.is_empty() && child.name == name;
            let arg = match (mode, slot) {
                (Mode::Explicit, Explicit(id)) => {
                    let path = smaller.as_deref_mut().filter(|_| {
                        self.env.constructors[&pat.name].get(j) == Some(&inductive::Slot::Child)
                    });
                    let arg = self.pattern(child, &field, path)?;
                    substitutions.push((id, arg.clone()));
                    arg
                }
                (Mode::Implicit, Bind(x)) if marker("#index") => {
                    self.env.bind("", *field, x.clone(), None, false);
                    x
                }
                (Mode::Implicit, Forced(x)) if marker("_") => {
                    self.env.specialize(x, &substitutions)
                }
                _ => bail!("incorrect pattern layout"),
            };
            ty = self.env.subst(&rest, i, &arg);
            value = value.app(arg);
        }
        ensure!(!matches!(ty, Pi(..)), "missing pattern field");
        for (id, refined) in view.refinements {
            let v = self.env.specialize(refined, &substitutions);
            self.env.let_values.insert(id, v);
        }
        self.convert(&ty, &domain)
            .context("pattern result indices")?;
        Ok(value)
    }

    pub(super) fn cases(
        &mut self,
        arms: &[(Pattern, Term)],
        i: Id,
        a: &Term,
        b: &Term,
    ) -> Checked<()> {
        // The prefix has no other introduction form than lambda, so the
        // first Case is exactly the decreasing argument. Nested matches
        // retain the outer arm's rights and cannot add smaller variables.
        let root = self.guard.as_ref().is_some_and(|g| g.smaller.is_none());
        for (pat, rhs) in arms {
            let mark = self.env.locals.len();
            let lets = self.env.let_values.clone();
            let mut ids = BTreeSet::new();
            let value = self.pattern(pat, a, (root && pat.constructor).then_some(&mut ids))?;
            if root {
                self.guard.as_mut().unwrap().smaller = Some(ids);
            }
            let mut body = rhs.clone();
            for binding in &self.env.locals[mark..] {
                let Lam(id, _, tail) = body else {
                    bail!("missing pattern binder")
                };
                body = self.env.subst(&tail, id, &binding.value);
            }
            let result = self.env.subst(b, i, &value);
            // A constructor can hide a type alongside a value of that type.
            // It cannot turn the small family into a universe by projecting
            // that type back out. Forced arguments introduce no new locals.
            if pat.constructor
                && self.env.locals[mark..]
                    .iter()
                    .any(|b| self.env.large(&b.ty))
            {
                ensure!(
                    !self.env.large(&result),
                    "cannot return a large type from a match that binds a large field"
                );
            }
            self.check(&body, &result)?;
            self.env.locals.truncate(mark);
            self.env.let_values = lets;
        }
        ensure!(self.env.covered(a, arms), "non-exhaustive match");
        Ok(())
    }
}
