//! Replay closed core judgments in declaration order. The environment starts at
//! the prelude, not at the end of elaboration: no solved metas, pending goals,
//! let substitutions, or unchecked definitions are available to conversion.
use super::*;
use anyhow::{Context, Result as Checked, bail, ensure};
use naktam_core::term::Fields;

mod data;
use submit::{Declaration, Header, Submission};

// A signature is not an axiom. It must precede exactly one declaration in
// this batch, even if a global by the same name already exists. Do not rely
// on the frontend's definition, constructor or type tables for this check.
fn declarations(core: &Submission<'_>) -> Result<()> {
    let mut keys = BTreeSet::new();
    for key in core.keys {
        if !keys.insert(key) {
            return Err(Diagnostic::new(
                None,
                format!("core check failed: duplicate input `{key}`"),
            ));
        }
    }
    if let Some(k) = core.stores.keys().find(|k| !keys.contains(k)) {
        return Err(Diagnostic::new(
            None,
            format!("core check failed: undeclared store input `{k}`"),
        ));
    }
    let mut pending = BTreeMap::new();
    let mut defined = BTreeSet::new();
    for item in &core.headers {
        let error = |msg: &str, n: &str| {
            Diagnostic::new(
                item.name_span.clone(),
                format!("core check failed: {msg} `{n}`"),
            )
        };
        let (name, fields) = match item.kind {
            Declaration::Signature(n) => {
                if defined.contains(n) || pending.insert(n, &item.name_span).is_some() {
                    return Err(error("duplicate or late signature", n));
                }
                continue;
            }
            Declaration::Data(n, _, ref ctors) => (n, ctors.as_slice()),
            Declaration::Def(n) => (n, &[][..]),
        };
        for n in std::iter::once(name).chain(fields.iter().copied()) {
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
    if core.entry.is_some()
        && !core
            .headers
            .iter()
            .any(|h| matches!(h.kind, Declaration::Def(n) if n == "main"))
    {
        return Err(Diagnostic::new(
            None,
            "core check failed: entry without main",
        ));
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

pub(super) struct Environment {
    pub(super) state: State,
    pub(super) globals: BTreeMap<String, Term>,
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
    pub(super) compact_pairs: bool,
    pub(super) erased_prefixes: BTreeMap<String, usize>,
    pub(super) order: Vec<String>,
    pub(super) keys: Vec<String>,
    pub(super) stores: Stores,
    pub(super) definitions: BTreeMap<String, Code>,
    pub(super) entry: Option<Code>,
    pub(super) entry_type: Option<Code>,
    pub(super) recursors: BTreeMap<String, Recursor>,
    pub(super) layouts: BTreeMap<String, Vec<bool>>,
    pub(super) host_layouts: BTreeMap<String, Vec<bool>>,
}

impl Kernel {
    pub(super) fn new(env: Environment) -> Self {
        Self {
            env,
            locals: Vec::new(),
            entry_type: None,
        }
    }

    // A disposable elaboration probe can check a proposed lowering, never
    // export an executable or update a subsequent replay environment.
    pub(super) fn candidate(mut self, body: &Term, ty: &Term) -> bool {
        self.check(body, ty).is_ok()
    }

    // Both host assumptions and sealed definitions need a closed interface
    // that is well formed without unfolding any opaque implementation.
    fn interface_sort(&mut self, name: &str, ty: &Term) -> Checked<Term> {
        ensure!(
            !self.env.globals.contains_key(name),
            "duplicate declaration"
        );
        ensure!(ty.closed(), "open signature");
        self.reserve(highest(ty))?;
        self.form(ty)
    }

    pub(super) fn opaque(&mut self, name: &str, ty: &Term) -> Checked<Term> {
        let sort = self.interface_sort(name, ty)?;
        self.env.globals.insert(name.into(), ty.clone());
        Ok(sort)
    }

    // Only the host interface uses this entry point. Derive its runtime
    // mask here, from the same closed telescope that was just admitted.
    pub(super) fn host(&mut self, name: &str, ty: &Term) -> Checked<()> {
        let sort = self
            .interface_sort(name, ty)
            .with_context(|| format!("invalid host signature {name}"))?;
        ensure!(sort != c("Prop"), "cannot assume a proof `{name}`");
        self.env.globals.insert(name.into(), ty.clone());
        let mut mask = vec![];
        let mut rest = ty;
        while let Pi(mode, _, _, _, b) = rest {
            mask.push(*mode == Mode::Explicit);
            rest = b;
        }
        if mask.contains(&false) {
            self.env.host_layouts.insert(name.into(), mask);
        }
        Ok(())
    }

    pub(super) fn host_layouts(self) -> BTreeMap<String, Vec<bool>> {
        self.env.state.host_layouts
    }

    fn reserve(&self, largest: Id) -> Checked<()> {
        ensure!(largest <= Id::MAX / 2, "binder identity out of range");
        self.env.fresh.set(self.env.fresh.get().max(largest));
        Ok(())
    }

    fn replay(&mut self, core: &Submission<'_>) -> Result<()> {
        declarations(core)?;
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
        for item in &core.headers {
            if let Err(e) = self.declaration(item, core) {
                return Err(Diagnostic::new(
                    item.name_span.clone(),
                    format!("core check failed: {e:#}"),
                ));
            }
        }
        Ok(())
    }

    pub(super) fn recheck_library(mut self, core: &Submission<'_>) -> Result<Environment> {
        self.replay(core)?;
        Ok(self.env)
    }

    pub(super) fn recheck(mut self, core: &Submission<'_>) -> Result<Executable> {
        self.replay(core)?;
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
            compact_pairs: self.env.state.compact_pairs,
            erased_prefixes: self.env.state.erased_prefixes,
            order: self.env.state.order,
            keys: core.keys.to_vec(),
            stores: core.stores.clone(),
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

    fn declaration(&mut self, item: &Header<'_>, core: &Submission<'_>) -> Checked<()> {
        match item.kind {
            Declaration::Signature(n) => {
                let ty = core.signatures.get(n).context("missing signature")?;
                ensure!(ty.closed(), "open signature `{n}`");
                self.form(ty)?;
                self.env.signatures.insert(n.clone(), ty.clone());
            }
            Declaration::Data(n, params, ref ctors) => self.data(n, params, ctors, core)?,
            Declaration::Def(n) => {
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
                self.env.order.push(n.clone());
                if n == "main" {
                    self.entry_type = Some(self.entry(ty, core.entry, core.keys, core.stores)?);
                    self.env.entry = core.entry.cloned();
                }
            }
        }
        Ok(())
    }

    fn entry(
        &mut self,
        ty: &Term,
        entry: Option<&Term>,
        keys: &[String],
        stores: &Stores,
    ) -> Checked<Term> {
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
        let packages = host::inputs(keys, stores);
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
