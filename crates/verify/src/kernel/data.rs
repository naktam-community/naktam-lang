//! Check an inductive declaration without calling the elaborator's generator.
//! Open the family and constructors at rigid variables, then consume each
//! proposed eliminator as if applying it to those same variables.
use super::*;
use Mode::{Explicit, Implicit};
use inductive::Slot;

struct Binder {
    mode: Mode,
    domain: Term,
    var: Term,
}

struct Constructor<'a> {
    name: &'a str,
    fields: Vec<Binder>,
    result: Term,
}

struct Family<'a> {
    name: &'a str,
    params: Vec<Binder>,
    indices: Vec<Binder>,
    constructors: Vec<Constructor<'a>>,
}

impl Family<'_> {
    // A direct occurrence must have exactly the declared parameter prefix.
    // Neither a result nor a recursive child may hide a nested occurrence
    // in one of its indices.
    fn instance(&self, ty: &Term) -> bool {
        let (name, args) = ty.named();
        name == self.name
            && args.len() == self.params.len() + self.indices.len()
            && self.params.iter().zip(args).all(|(p, x)| p.var == *x)
            && !args.iter().any(|x| x.references_global(self.name))
    }

    fn apply(&self, name: &str, args: &[Binder]) -> Term {
        call(name, self.params.iter().chain(args).map(|p| p.var.clone()))
    }
}

// Only the checked family and constructor types are normalized. Compare the
// submitted eliminator literally after opening binders. Normalizing an
// arbitrary proposal could discard an unchecked annotation or certificate.
fn exact(got: &Term, expected: &Term) -> Checked<()> {
    ensure!(got == expected, "expected {expected}, found {got}");
    Ok(())
}

impl Kernel {
    fn declare(&mut self, name: &str, core: &Submission<'_>) -> Checked<Term> {
        let ty = *core.types.get(name).context("missing declaration")?;
        ensure!(ty.closed(), "open declaration `{name}`");
        self.form(ty)
            .with_context(|| format!("in type of `{name}`"))?;
        if let Some(previous) = self.env.globals.get(name) {
            self.convert(ty, previous)?;
        }
        if let Some(sig) = self.env.signatures.get(name) {
            self.convert(ty, sig)?;
        }
        if !self.env.globals.contains_key(name) {
            self.env.globals.insert(name.into(), ty.clone());
        }
        Ok(self.env.nf(ty))
    }

    fn open(&self, mut ty: Term) -> (Vec<Binder>, Term) {
        let mut args = Vec::new();
        while let Pi(mode, id, name, domain, body) = ty {
            let var = Local(self.env.id(), name);
            ty = self.env.subst(&body, id, &var);
            args.push(Binder {
                mode,
                domain: *domain,
                var,
            });
        }
        (args, ty)
    }

    // Instantiate one proposed binder. A fresh argument is used even for a
    // nondependent arrow: a forged dependency must not survive conversion.
    fn take(&self, ty: &mut Term, mode: &Mode, arg: &Term) -> Checked<Term> {
        let Pi(actual, id, _, domain, body) = ty else {
            bail!("missing binder in {ty}")
        };
        ensure!(actual == mode, "wrong binder mode");
        let domain = *domain.clone();
        *ty = self.env.subst(body, *id, arg);
        Ok(domain)
    }

    fn consume(&self, ty: &mut Term, mode: &Mode, binders: &[Binder]) -> Checked<()> {
        for b in binders {
            exact(&self.take(ty, mode, &b.var)?, &b.domain)?;
        }
        Ok(())
    }

    pub(super) fn data(
        &mut self,
        name: &str,
        nparams: usize,
        ctors: &naktam_core::Fields,
        core: &Submission<'_>,
    ) -> Checked<()> {
        let repeated = self.env.families.get(name);
        if let Some(previous) = repeated {
            ensure!(
                previous.iter().eq(ctors.iter().map(|(k, _)| k)),
                "changed constructors for `{name}`"
            );
        } else {
            ensure!(
                !self.env.globals.contains_key(name),
                "duplicate family `{name}`"
            );
        }
        let repeated = repeated.is_some();
        let signature = self.declare(name, core)?;
        if !self.env.signatures.contains_key(name) {
            let default = (0..nparams).fold(c("Type"), |rest, _| arrow(c("Type"), rest));
            self.convert(&signature, &default)?;
        }
        let (mut params, sort) = self.open(signature);
        ensure!(
            sort == c("Type")
                && params.len() >= nparams
                && params.iter().all(|p| p.mode == Explicit),
            "invalid family type"
        );
        let indices = params.split_off(nparams);
        let mut family = Family {
            name,
            params,
            indices,
            constructors: vec![],
        };
        let mut branches = vec![];
        for (ctor, _) in ctors {
            ensure!(
                repeated || !self.env.globals.contains_key(ctor),
                "duplicate constructor `{ctor}`"
            );
            let mut ty = self.declare(ctor, core)?;
            self.consume(&mut ty, &Implicit, &family.params)
                .with_context(|| format!("invalid parameters of `{ctor}`"))?;
            let (fields, result) = self.open(ty);
            ensure!(
                family.instance(&result),
                "expected `{ctor}` to return {name} with uniform parameters"
            );
            let mut slots = vec![Slot::Hidden; nparams];
            for field in &fields {
                ensure!(
                    field.mode != Mode::Evidence,
                    "unexpected evidence field in `{ctor}`"
                );
                if field.domain.references_global(name) {
                    ensure!(
                        field.mode == Explicit && family.instance(&field.domain),
                        "`{ctor}` requires strictly positive direct fields with uniform parameters"
                    );
                    slots.push(Slot::Child);
                } else if field.mode == Explicit {
                    slots.push(Slot::Plain);
                } else {
                    slots.push(Slot::Hidden);
                }
            }
            branches.push((ctor.clone(), Slot::children(&slots)));
            self.env.constructors.insert(ctor.clone(), slots);
            family.constructors.push(Constructor {
                name: ctor,
                fields,
                result,
            });
        }
        self.env.families.insert(
            name.into(),
            branches.iter().map(|(k, _)| k.clone()).collect(),
        );
        for kind in Elimination::ALL {
            let elim = kind.name(name);
            // A large existential field would let a small package act as a
            // universe. Only a hidden variable literally repeated as a
            // result index is already fixed by the scrutinee's type.
            if kind.is_family()
                && family.constructors.iter().any(|ctor| {
                    ctor.fields.iter().any(|f| {
                        self.env.large(&f.domain)
                            && !(f.mode == Implicit
                                && ctor.result.named().1[nparams..].contains(&f.var))
                    })
                })
            {
                ensure!(
                    !core.types.contains_key(elim.as_str()),
                    "unsafe type elimination for `{name}`"
                );
                continue;
            }
            let ty = *core
                .types
                .get(elim.as_str())
                .context("missing eliminator")?;
            ensure!(ty.closed(), "open eliminator `{elim}`");
            let layout = Recursor {
                branches: branches.clone(),
                implicit: nparams + usize::from(!kind.is_family()),
                indices: family.indices.len(),
                kind,
            };
            ensure!(
                core.recursors.get(&elim) == Some(&layout),
                "incorrect layout for `{elim}`"
            );
            // A normalized field may have a bare stuck Case as its head.
            // Check its provenance at the constructor rather than asking it
            // to synthesize again. The same interface check protects the
            // fused fold ABI, but does not postulate a fold implementation.
            self.interface(&family, kind, ty.clone())
                .with_context(|| format!("invalid eliminator `{elim}`"))?;
            if let Some(old) = self.env.globals.get(&elim) {
                ensure!(
                    repeated && self.env.recursors.get(&elim) == Some(&layout),
                    "duplicate or changed eliminator `{elim}`"
                );
                self.convert(ty, old)?;
                continue;
            }
            if kind == Elimination::Fold {
                // No fold in scope. Its only implementation is a checked
                // specialization of the dependent eliminator admitted above.
                let body = self.env.fold_adapter(name, &layout);
                ensure!(body.closed(), "open fold adapter");
                self.check(&body, ty)
                    .with_context(|| format!("invalid fold adapter `{elim}`"))?;
                self.env.defs.insert(elim.clone(), body);
            }
            self.env.globals.insert(elim.clone(), ty.clone());
            self.env.recursors.insert(elim, layout);
        }
        Ok(())
    }

    fn interface(&self, family: &Family, rule: Elimination, mut ty: Term) -> Checked<()> {
        let fresh = || Local(self.env.id(), String::new());

        let domain = family.apply(family.name, &family.indices);
        self.consume(&mut ty, &Implicit, &family.params)?;
        let motive = fresh();
        let constant = rule == Elimination::Fold;
        if constant {
            exact(&self.take(&mut ty, &Implicit, &motive)?, &c("Type"))?;
        } else if !rule.is_family() {
            let mut kind = self.take(&mut ty, &Explicit, &motive)?;
            self.consume(&mut kind, &Explicit, &family.indices)?;
            exact(&self.take(&mut kind, &Explicit, &fresh())?, &domain)?;
            exact(
                &kind,
                &c(if rule == Elimination::Induct {
                    "Prop"
                } else {
                    "Type"
                }),
            )?;
        }
        // The indices come from the actual field/result, never from the
        // proposed hypothesis. All instances were validated during formation.
        let target = |instance: &Term, value: Term| {
            if rule == Elimination::FamilyTable {
                return arrow(c("Nat"), c("Type"));
            }
            if rule == Elimination::Family {
                return c("Type");
            }
            if constant {
                return motive.clone();
            }
            instance
                .named()
                .1
                .iter()
                .skip(family.params.len())
                .cloned()
                .fold(motive.clone(), Term::app)
                .app(value)
        };
        for ctor in &family.constructors {
            let mut handler = self.take(&mut ty, &Explicit, &fresh())?;
            let mut hypotheses = vec![];
            for field in &ctor.fields {
                let child = field.domain.named().0 == family.name;
                if constant && child {
                    exact(&self.take(&mut handler, &Explicit, &fresh())?, &motive)?;
                    continue;
                }
                exact(
                    &self.take(&mut handler, &field.mode, &field.var)?,
                    &field.domain,
                )?;
                if child {
                    hypotheses.push(target(&field.domain, field.var.clone()));
                }
            }
            for ih in hypotheses {
                exact(&self.take(&mut handler, &Explicit, &fresh())?, &ih)?;
            }
            let built = family.apply(ctor.name, &ctor.fields);
            exact(&handler, &target(&ctor.result, built))?;
        }
        self.consume(&mut ty, &Implicit, &family.indices)?;
        let value = fresh();
        exact(&self.take(&mut ty, &Explicit, &value)?, &domain)?;
        exact(&ty, &target(&domain, value))
    }
}
