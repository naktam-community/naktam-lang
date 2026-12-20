//! Replay closed core judgments in declaration order. The environment starts at
//! the prelude, not at the end of elaboration: no solved metas, pending goals,
//! let substitutions, or unchecked definitions are available to conversion.
use super::*;
use anyhow::{Context, Result as Checked, bail, ensure};
use naktam_core::term::Fields;

mod data;

// A signature is not an axiom. It must precede exactly one declaration in
// this batch, even if a global by the same name already exists. Do not rely
// on the frontend's definition, constructor or type tables for this check.
fn declarations(p: &Program) -> Result<()> {
    let mut pending = BTreeMap::new();
    let mut defined = BTreeSet::new();
    for item in &p.items {
        let error = |msg: &str, n: &str| {
            Diagnostic::new(
                item.name_span.clone(),
                format!("core check failed: {msg} `{n}`"),
            )
        };
        let (name, fields) = match &item.kind {
            ItemKind::Signature(n, _) => {
                if defined.contains(n) || pending.insert(n, &item.name_span).is_some() {
                    return Err(error("duplicate or late signature", n));
                }
                continue;
            }
            ItemKind::Data(n, _, ctors) => (n, ctors.as_slice()),
            ItemKind::Def(n, _) => (n, &[][..]),
        };
        for n in std::iter::once(name).chain(fields.iter().map(|(k, _)| k)) {
            // Qualified names are used by the linker and private libraries.
            // Only checked arithmetic and order have operator names.
            if special(n)
                || (!n.contains('.')
                    && !matches!(n.as_str(), "+" | "-" | "*")
                    && !ORDER.iter().any(|(_, op)| n == op)
                    && !n.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'))
            {
                return Err(error("reserved core name", n));
            }
            if !defined.insert(n) {
                return Err(error("duplicate definition", n));
            }
            pending.remove(n);
        }
    }
    if let Some((n, span)) = pending.first_key_value() {
        return Err(Diagnostic::new(
            (*span).clone(),
            format!("core check failed: missing definition for `{n}`"),
        ));
    }
    Ok(())
}

fn highest(t: &Term) -> Id {
    let mut id = match t {
        Lam(i, ..) | Pi(_, i, ..) | Local(i, _) => *i,
        _ => 0,
    };
    t.children(|child| id = id.max(highest(child)));
    id
}

// Only proposed judgments and layouts cross the replay boundary. In
// particular no unifier, proof search, reductions or branch refinements.
pub(super) struct Submission<'a> {
    types: BTreeMap<&'a str, &'a Term>,
    signatures: &'a BTreeMap<String, Term>,
    defs: &'a BTreeMap<String, Term>,
    recursors: &'a BTreeMap<String, Recursor>,
    entry: Option<&'a Term>,
}

impl Checker {
    pub(super) fn submission(&self) -> Submission<'_> {
        Submission {
            types: self
                .globals
                .iter()
                .map(|(n, b)| (n.as_str(), &b.ty))
                .collect(),
            signatures: &self.signatures,
            defs: &self.defs,
            recursors: &self.recursors,
            entry: self.entry.as_ref(),
        }
    }
}

pub(super) struct Environment {
    pub(super) state: State,
    pub(super) globals: BTreeMap<String, Term>,
    compact: bool,
}
impl std::ops::Deref for Environment {
    type Target = State;
    fn deref(&self) -> &State {
        &self.state
    }
}
impl std::ops::DerefMut for Environment {
    fn deref_mut(&mut self) -> &mut State {
        &mut self.state
    }
}
impl Normalize for Environment {
    fn global_type(&self, name: &str) -> Option<&Term> {
        self.globals.get(name)
    }
    fn compact_enabled(&self) -> bool {
        self.compact
    }
}
pub(super) struct Kernel {
    env: Environment,
    // A replay local needs only its fresh identity and checked domain.
    locals: Vec<(Id, Term)>,
    entry_type: Option<Term>,
}

// Residual type of substitution at checked endpoints x,y : A. In the
// computational fragment A must be small or Type. In erased equality
// derivations A need only be well formed, never passed as a small universe
// argument. The family and both premises still have to check.
pub(super) fn substitution(env: &State, a: &Term, x: &Term, y: &Term, sort: Term) -> Term {
    let i = env.id();
    let family = Local(i, "p".into());
    let equality = call("=", [a.clone(), x.clone(), y.clone()]);
    Pi(
        Mode::Explicit,
        i,
        "p".into(),
        Box::new(arrow(a.clone(), sort)),
        Box::new(arrow(
            equality,
            arrow(family.clone().app(x.clone()), family.app(y.clone())),
        )),
    )
}

#[derive(Debug)]
pub(super) struct Executable {
    pub(super) definitions: BTreeMap<String, Code>,
    pub(super) entry: Option<Code>,
    pub(super) entry_type: Option<Code>,
    pub(super) recursors: BTreeMap<String, Recursor>,
    pub(super) layouts: BTreeMap<String, Vec<bool>>,
    pub(super) host_layouts: BTreeMap<String, Vec<bool>>,
}

impl Kernel {
    pub(super) fn new(prelude: &Checker) -> Self {
        Self {
            env: Environment {
                state: prelude.state.snapshot(),
                globals: prelude
                    .globals
                    .iter()
                    .map(|(k, b)| (k.clone(), b.ty.clone()))
                    .collect(),
                compact: prelude.arithmetic_laws.is_some(),
            },
            locals: Vec::new(),
            entry_type: None,
        }
    }

    // Elaboration probe only. This temporary context can contain proposed
    // globals. No environment, facts or caches from it pass into replay.
    pub(super) fn candidate(context: &Checker, body: &Term, ty: &Term) -> bool {
        Self::new(context).check(body, ty).is_ok()
    }

    // Both host assumptions and sealed definitions need a closed interface
    // that is well formed without unfolding any opaque implementation.
    pub(super) fn opaque(&mut self, name: &str, ty: &Term) -> Checked<Term> {
        ensure!(
            !self.env.globals.contains_key(name),
            "duplicate declaration"
        );
        ensure!(ty.closed(), "open signature");
        self.reserve(highest(ty))?;
        let sort = self.form(ty)?;
        self.env.globals.insert(name.into(), ty.clone());
        Ok(sort)
    }

    fn reserve(&self, largest: Id) -> Checked<()> {
        ensure!(largest <= Id::MAX / 2, "binder identity out of range");
        self.env.fresh.set(self.env.fresh.get().max(largest));
        Ok(())
    }

    fn replay(&mut self, p: &Program, core: &Submission<'_>) -> Result<()> {
        declarations(p)?;
        // Open binders above every ID in the submitted terms, not above an
        // unchecked counter from the elaborator.
        let largest = core
            .types
            .values()
            .copied()
            .chain(core.signatures.values())
            .chain(core.defs.values())
            .chain(core.entry)
            .map(highest)
            .max()
            .unwrap_or_default();
        self.reserve(largest)
            .map_err(|e| Diagnostic::new(None, format!("core check failed: {e}")))?;
        for item in &p.items {
            if let Err(e) = self.declaration(item, core, &p.keys) {
                return Err(Diagnostic::new(
                    item.name_span.clone(),
                    format!("core check failed: {e:#}"),
                ));
            }
        }
        Ok(())
    }

    pub(super) fn recheck_library(
        mut self,
        p: &Program,
        core: &Submission<'_>,
    ) -> Result<Environment> {
        self.replay(p, core)?;
        Ok(self.env)
    }

    pub(super) fn recheck(mut self, p: &Program, core: &Submission<'_>) -> Result<Executable> {
        self.replay(p, core)?;
        // Export only what was admitted here, not the elaborator's maps.
        let mut layouts = BTreeMap::new();
        for (name, slots) in &self.env.constructors {
            let layout = slots
                .iter()
                .map(|s| *s != inductive::Slot::Hidden)
                .collect();
            layouts.insert(name.clone(), layout);
        }
        let export = |t: Term| t.into_code().map_err(|msg| Diagnostic::new(None, msg));
        Ok(Executable {
            definitions: self
                .env
                .state
                .defs
                .into_iter()
                .map(|(k, t)| Ok((k, export(t)?)))
                .collect::<Result<_>>()?,
            entry: self.env.state.entry.map(export).transpose()?,
            entry_type: self.entry_type.map(export).transpose()?,
            recursors: self.env.state.recursors,
            host_layouts: self.env.state.host_layouts,
            layouts,
        })
    }

    fn declaration(&mut self, item: &Item, core: &Submission<'_>, keys: &[String]) -> Checked<()> {
        match &item.kind {
            ItemKind::Signature(n, _) => {
                let ty = core.signatures.get(n).context("missing signature")?;
                ensure!(ty.closed(), "open signature `{n}`");
                self.form(ty)?;
                self.env.signatures.insert(n.clone(), ty.clone());
            }
            ItemKind::Data(n, params, ctors) => self.data(n, params.len(), ctors, core)?,
            ItemKind::Def(n, _) => {
                ensure!(!self.env.globals.contains_key(n), "cannot redefine `{n}`");
                let ty = *core.types.get(n.as_str()).context("missing type")?;
                let body = core.defs.get(n).context("missing definition")?;
                ensure!(ty.closed(), "open type `{n}`");
                ensure!(body.closed(), "open definition `{n}`");
                self.classifier(ty)?;
                if let Some(sig) = self.env.signatures.get(n) {
                    self.convert(ty, sig)?;
                }
                if body.references_global(n) {
                    bail!("residual recursion in `{n}`");
                }
                self.check(body, ty).with_context(|| format!("in `{n}`"))?;
                self.env.globals.insert(n.clone(), ty.clone());
                self.env.defs.insert(n.clone(), body.clone());
                if n == "main" {
                    self.entry_type = Some(self.entry(ty, core.entry, keys)?);
                    self.env.entry = core.entry.cloned();
                }
            }
        }
        Ok(())
    }

    fn entry(&mut self, ty: &Term, entry: Option<&Term>, keys: &[String]) -> Checked<Term> {
        let mut ty = self.env.nf(ty);
        if !matches!(ty, Pi(..)) {
            ensure!(entry.is_none(), "unexpected entry application");
            return Ok(ty);
        }
        let entry = entry.context("missing entry application")?;
        ensure!(entry.closed(), "open entry application");
        let (head, args) = entry.named();
        ensure!(head == "main", "wrong entry function");
        // Check the actual host input representation, not the prelude alias.
        let packages = host::inputs(keys);
        let mut supplied = false;
        for arg in args {
            let Pi(mode, i, _, a, b) = ty else {
                bail!("extra entry argument")
            };
            if mode == Mode::Explicit {
                ensure!(!supplied && arg == &c("#inputs"), "invalid entry argument");
                self.convert(&a, &packages)?;
                supplied = true;
            } else {
                self.check(arg, &a)?;
            }
            ty = self.env.nf(&self.env.subst(&b, i, arg));
        }
        ensure!(
            supplied && !matches!(ty, Pi(Mode::Implicit | Mode::Evidence, ..)),
            "incomplete entry"
        );
        Ok(ty)
    }

    fn convert(&self, got: &Term, want: &Term) -> Checked<()> {
        ensure!(
            self.env.defeq(got, want),
            "expected {}, found {}",
            self.env.nf(want),
            self.env.nf(got)
        );
        Ok(())
    }

    fn form(&mut self, t: &Term) -> Checked<Term> {
        let sort = self.infer(t)?;
        let sort = self.env.nf(&sort);
        ensure!(
            matches!(sort.named(), ("Type" | "Prop" | "#Kind", [])),
            "not a type: {t}"
        );
        Ok(sort)
    }

    // Type itself can be a value or an equality endpoint. Its classifier
    // #Kind is not a first-class constant, and in particular has no type.
    fn classifier(&mut self, ty: &Term) -> Checked<()> {
        if ty != &c("#Kind") {
            self.form(ty)?;
        }
        Ok(())
    }

    fn small(&mut self, t: &Term) -> Checked<()> {
        // Stuck reduction (including a chain of aliases longer than the
        // unfolding budget) is not evidence that a type is small.
        ensure!(
            self.form(t)? != c("#Kind"),
            "expected a small type, found {t}"
        );
        Ok(())
    }

    // Never index a let by a submitted binder: that number could also
    // occur inside a global or the expected type. No proof search roles
    // or inference data are attached to replay locals.
    fn bind(&mut self, name: &str, domain: &Term) -> (Id, Term) {
        let id = self.env.id();
        self.locals.push((id, domain.clone()));
        (id, Local(id, name.into()))
    }

    fn check(&mut self, t: &Term, want: &Term) -> Checked<()> {
        // Only introduction forms need the expected type's outer shape.
        // Conversion and evidence already normalize their own goals. Keep
        // the rest of a visible telescope intact until its arguments arrive.
        let reduced;
        let expose = match t {
            Lam(..) => !matches!(want, Pi(..)),
            List(_) => !matches!(want.named(), ("List", [_])),
            Record(_) => !matches!(want.named(), ("Record", [Row(_)])),
            _ => false,
        };
        let want = if expose {
            reduced = self.env.nf(want);
            &reduced
        } else {
            want
        };
        match (t, want) {
            (Certificate(_), _) => bail!("compressed evidence in reduced replay"),
            (Const(n), _) if n == "#proof" => {
                let goal = self.env.nf(want);
                ensure!(
                    !goal.metas()
                        && matches!(goal.named(), ("=", [_, x, y]) if self.env.defeq(x, y)),
                    "cannot establish evidence: {want}"
                );
                Ok(())
            }
            (Lam(i, name, body), Pi(_, j, _, a, b)) => {
                let (_, x) = self.bind(name, a);
                let result = self.check(&self.env.subst(body, *i, &x), &self.env.subst(b, *j, &x));
                self.locals.pop();
                result
            }
            (Case(..), _) => bail!("residual pattern in reduced replay"),
            (List(xs), _) if let ("List", [a]) = want.named() => {
                for x in xs {
                    self.check(x, a)?;
                }
                Ok(())
            }
            (Record(fs), _) if let ("Record", [Row(types)]) = want.named() => {
                ensure!(
                    fs.keys().eq(types.keys()),
                    "record fields differ from {want}"
                );
                for (k, x) in fs {
                    self.check(x, &types[k])?;
                }
                Ok(())
            }
            (App(f, xs), _)
                if let Lam(i, name, body) = &**f
                    && let [v] = &xs[..] =>
            {
                self.let_body(*i, name, body, v, Some(want))?;
                Ok(())
            }
            _ => {
                let got = self.infer(t)?;
                self.convert(&got, want)
            }
        }
    }

    // Blocks lower to immediate lambda applications. Check the argument before
    // introducing its definition, even if the body ignores it.
    fn let_body(
        &mut self,
        id: Id,
        name: &str,
        body: &Term,
        v: &Term,
        want: Option<&Term>,
    ) -> Checked<Term> {
        let a = self.infer(v)?;
        let (fresh, x) = self.bind(name, &a);
        let body = self.env.subst(body, id, &x);
        // A chain of shared manifest tails should pay the conversion
        // budget per checked let, not unfold the entire chain at every use.
        // Cache only a fully computed literal, never a stuck open reduction.
        let value = if matches!(a.named(), ("List", [Const(n)]) if n == "Text")
            && let list @ List(_) = self.env.nf(v)
            && matches!(&list, List(xs) if xs.iter().all(|x| matches!(x, Text(_))))
        {
            list
        } else {
            v.clone()
        };
        self.env.let_values.insert(fresh, value);
        let result = if let Some(want) = want {
            self.check(&body, want).map(|_| want.clone())
        } else {
            self.infer(&body).map(|ty| self.env.subst(&ty, fresh, v))
        };
        self.env.let_values.remove(&fresh);
        self.locals.pop();
        result
    }

    fn infer(&mut self, t: &Term) -> Checked<Term> {
        Ok(match t {
            Certificate(_) => bail!("proof needs an expected proposition"),
            Nat(_) => c("Nat"),
            Text(_) => c("Text"),
            Local(i, _) => self
                .locals
                .iter()
                .rev()
                .find(|(id, _)| id == i)
                .context("unbound local")?
                .1
                .clone(),
            Const(n) => self
                .env
                .globals
                .get(n)
                .with_context(|| format!("unknown constant `{n}`"))?
                .clone(),
            Ann(x, ty) => {
                self.form(ty)?;
                self.check(x, ty)?;
                *ty.clone()
            }
            Pi(mode, i, name, a, b) => {
                let sort = self.form(a)?;
                ensure!(
                    *mode != Mode::Evidence || sort == c("Prop"),
                    "non-proposition evidence binder"
                );
                let range = if *i == 0 {
                    self.form(b)?
                } else {
                    let (_, x) = self.bind(name, a);
                    let range = self.form(&self.env.subst(b, *i, &x));
                    self.locals.pop();
                    range?
                };
                if sort == c("#Kind") && range != c("Prop") {
                    sort
                } else {
                    range
                }
            }
            Row(fs) => {
                for ty in fs.values() {
                    self.small(ty)?;
                }
                c("Schema")
            }
            Record(fs) => self.record_type(fs)?,
            List(xs) => {
                let a = self.infer(xs.first().context("untyped empty list")?)?;
                self.check(&a, &c("Type"))?;
                for x in &xs[1..] {
                    self.check(x, &a)?;
                }
                call("List", [a])
            }
            Proj(v, k) => {
                let ty = self.infer(v)?;
                match self.env.nf(&ty).named() {
                    ("Record", [Row(fs)]) => fs.get(k).context("missing field")?.clone(),
                    _ => bail!("invalid projection {t}"),
                }
            }
            App(f, xs) => {
                let (ty, args) = match (&**f, xs.as_slice()) {
                    (_, []) => bail!("empty application"),
                    (Lam(i, name, body), [v, rest @ ..]) => {
                        (self.let_body(*i, name, body, v, None)?, rest)
                    }
                    (Const(n), args) if !self.env.globals.contains_key(n) => {
                        return self.primitive(n, args);
                    }
                    _ => (self.infer(f)?, xs.as_slice()),
                };
                self.application(ty, args)?
            }
            Meta(_) | Case(..) | Lam(..) => bail!("cannot synthesize type of {t}"),
        })
    }

    fn application(&mut self, mut ty: Term, args: &[Term]) -> Checked<Term> {
        for arg in args {
            if !matches!(ty, Pi(..)) {
                ty = self.env.nf(&ty);
            }
            let Pi(_, i, _, a, b) = ty else {
                bail!("not a function: {ty}")
            };
            self.check(arg, &a)?;
            ty = if i == 0 {
                *b
            } else {
                self.env.subst(&b, i, arg)
            };
        }
        Ok(ty)
    }

    fn record_type(&mut self, fs: &Fields) -> Checked<Term> {
        let mut types = Fields::new();
        for (key, x) in fs {
            let ty = self.infer(x)?;
            ensure!(!self.env.large(&ty), "large record field `{key}`");
            types.insert(key.clone(), ty);
        }
        Ok(call("Record", [Row(types)]))
    }

    fn primitive(&mut self, n: &str, args: &[Term]) -> Checked<Term> {
        Ok(match (n, args) {
            ("=", [a, x, y]) => {
                self.classifier(a)?;
                self.check(x, a)?;
                self.check(y, a)?;
                c("Prop")
            }
            ("#subst", [a, x, y, sort, _, _, _]) => {
                // Type itself may be the carrier (cast), not the result
                // sort of an arbitrary large family. In particular #Kind
                // cannot be passed as either a carrier or a motive sort.
                if sort == &c("Prop") {
                    self.form(a)?;
                } else if a != &c("Type") {
                    self.check(a, &c("Type"))?;
                }
                self.check(x, a)?;
                self.check(y, a)?;
                ensure!(
                    matches!(sort, Const(s) if s == "Type" || s == "Prop"),
                    "invalid substitution sort"
                );
                self.application(substitution(&self.env, a, x, y, sort.clone()), &args[4..])?
            }
            _ => bail!("unknown or malformed primitive `{n}`"),
        })
    }
}

#[cfg(test)]
mod crosscheck;
#[cfg(test)]
mod tests;
