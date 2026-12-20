//! Replay closed core judgments in declaration order. The environment starts at
//! the prelude, not at the end of elaboration: no solved metas, pending goals,
//! let substitutions, or unchecked definitions are available to conversion.
use super::*;
use anyhow::{Context, Result as Checked, bail, ensure};
use naktam_core::term::Fields;

mod data;
mod derive;
#[cfg(test)]
mod legacy;

// A shared argument is a judgment already obtained by inversion or by
// checking an earlier node. Its term may be discarded only when the range
// does not depend on it. The input language cannot construct these nodes.
enum Argument<'a> {
    Term(&'a Term),
    Value(&'a Term, Term),
    Fact(Term),
    Derive(&'a proof::Proof),
}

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

// Residual recursion is a restricted application rule, never an assumption
// in globals. Only the first match after the lambda prefix opens this guard.
struct Guard {
    name: String,
    position: usize,
    smaller: Option<BTreeSet<Id>>,
}

pub(super) struct Kernel {
    guard: Option<Guard>,
    reduced: bool,
    env: Checker,
    entry_type: Option<Term>,
}

// Residual type of substitution at checked endpoints x,y : A. In the
// computational fragment A must be small or Type. In erased equality
// derivations A is recovered from an already formed equality, never passed
// as a universe argument. The family and both premises still have to check.
pub(super) fn substitution(env: &Checker, a: &Term, x: &Term, y: &Term, sort: Term) -> Term {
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
    pub(super) definitions: BTreeMap<String, Term>,
    pub(super) entry: Option<Term>,
    pub(super) entry_type: Option<Term>,
    pub(super) recursors: BTreeMap<String, Recursor>,
    pub(super) layouts: BTreeMap<String, Vec<bool>>,
    pub(super) host_layouts: BTreeMap<String, Vec<bool>>,
}

impl Kernel {
    pub(super) fn new(prelude: &Checker) -> Self {
        Self {
            env: prelude.replay_context(),
            guard: None,
            reduced: false,
            entry_type: None,
        }
    }

    // Retain compact computation (including successor offsets), but no
    // theorem shortcuts or cached results obtained using them. Bootstrap
    // also uses this conversion boundary, before we trust the prelude.
    pub(super) fn computational(mut self) -> Self {
        if let Some(rules) = &mut self.env.arithmetic_laws {
            rules.clear();
        }
        self
    }

    pub(super) fn reduced(mut self) -> Self {
        self.reduced = true;
        self.computational()
    }

    // Elaboration probe only. This temporary context can contain proposed
    // globals. No environment, facts or caches from it pass into replay.
    pub(super) fn candidate(context: &Checker, body: &Term, ty: &Term) -> bool {
        let mut probe = Self::new(context);
        probe.env.certificates.clone_from(&context.certificates);
        probe.check(body, ty).is_ok()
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
        self.env.global(name, ty.clone(), None);
        Ok(sort)
    }

    fn reserve(&self, largest: Id) -> Checked<()> {
        ensure!(largest <= Id::MAX / 2, "binder identity out of range");
        self.env.fresh.set(self.env.fresh.get().max(largest));
        Ok(())
    }

    fn replay(&mut self, p: &Program, core: &Checker) -> Result<()> {
        declarations(p)?;
        // These are untrusted proof trees, not facts. Check every reference
        // against its reconstructed goal in the scope in which it occurs.
        self.env.certificates.clone_from(&core.certificates);
        // Open binders above every ID in the submitted terms, not above an
        // unchecked counter from the elaborator. Proof slots are a separate
        // namespace and never participate in substitution.
        let largest = core
            .globals
            .values()
            .map(|b| &b.ty)
            .chain(core.signatures.values())
            .chain(core.defs.values())
            .chain(&core.entry)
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
        // Library bodies may be reused, but their proof slots are not
        // premises or certificates for the next program.
        self.env.certificates.clear();
        Ok(())
    }

    pub(super) fn recheck_library(mut self, p: &Program, core: &Checker) -> Result<Checker> {
        self.replay(p, core)?;
        Ok(self.env)
    }

    pub(super) fn recheck(mut self, p: &Program, core: &Checker) -> Result<Executable> {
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
        Ok(Executable {
            definitions: self.env.defs,
            entry: self.env.entry,
            entry_type: self.entry_type,
            recursors: self.env.recursors,
            host_layouts: self.env.host_layouts,
            layouts,
        })
    }

    fn declaration(&mut self, item: &Item, core: &Checker, keys: &[String]) -> Checked<()> {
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
                let ty = &core.globals.get(n).context("missing type")?.ty;
                let body = core.defs.get(n).context("missing definition")?;
                ensure!(ty.closed(), "open type `{n}`");
                ensure!(body.closed(), "open definition `{n}`");
                self.classifier(ty)?;
                if let Some(sig) = self.env.signatures.get(n) {
                    self.convert(ty, sig)?;
                }
                // Rediscover self-calls in the executable term, without
                // trusting the elaborator's decreasing-argument table.
                if body.references_global(n) {
                    ensure!(!self.reduced, "residual recursion in `{n}`");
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
                        name: n.clone(),
                        position,
                        smaller: None,
                    });
                }
                self.check(body, ty).with_context(|| format!("in `{n}`"))?;
                if let Some(guard) = self.guard.take() {
                    self.env.recursive.insert(n.clone(), guard.position);
                }
                self.env.global(n, ty.clone(), None);
                self.env.defs.insert(n.clone(), body.clone());
                if n == "main" {
                    self.entry_type = Some(self.entry(ty, core.entry.as_ref(), keys)?);
                    self.env.entry = core.entry.clone();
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
            self.env.compatible(got, want),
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

    fn local(&self, id: Id) -> Option<&Binding> {
        self.env
            .locals
            .iter()
            .rev()
            .find(|b| matches!(b.value, Local(i, _) if i == id))
    }

    // Let definitions and pattern refinements are looked up by identity
    // during reduction. Never index them by a submitted binder: the same
    // number could occur inside a global or the expected type.
    fn bind(&mut self, name: &str, domain: &Term, evidence: bool) -> (Id, Term) {
        let id = self.env.id();
        let x = Local(id, name.into());
        self.env
            .bind(name, domain.clone(), x.clone(), None, evidence);
        (id, x)
    }

    fn check(&mut self, t: &Term, want: &Term) -> Checked<()> {
        // Only introduction forms need the expected type's outer shape.
        // Conversion and evidence already normalize their own goals. Keep
        // the rest of a visible telescope intact until its arguments arrive.
        let reduced;
        let expose = match t {
            Lam(..) | Case(_) => !matches!(want, Pi(..)),
            List(_) => !matches!(want.named(), ("List", [_])),
            Record(_) => !matches!(want.named(), ("Record", [Row(_)])),
            _ => false,
        };
        let want = if expose {
            // A compatibility law can expose the head of a type family,
            // e.g. Result (n - n) may reduce to a function type.
            reduced = self.env.simplify(want);
            &reduced
        } else {
            want
        };
        match (t, want) {
            (Certificate(id), _) => {
                let Some(cert) = self.env.certificates.remove(id) else {
                    bail!("cannot establish evidence: {want}")
                };
                let ok = if self.reduced {
                    ensure!(
                        matches!(cert, proof::Proof::Refl),
                        "compressed evidence in reduced replay"
                    );
                    self.check(&c("#proof"), want).is_ok()
                } else {
                    self.proves(&cert, want)
                };
                self.env.certificates.insert(*id, cert);
                ensure!(ok, "cannot establish evidence: {want}");
                Ok(())
            }
            (Const(n), _) if n == "#proof" => {
                let goal = self.env.simplify(want);
                ensure!(
                    !goal.metas()
                        && matches!(goal.named(), ("=", [_, x, y]) if self.env.compatible(x, y)),
                    "cannot establish evidence: {want}"
                );
                Ok(())
            }
            (Lam(i, name, body), Pi(mode, j, _, a, b)) => {
                let (_, x) = self.bind(name, a, *mode == Mode::Evidence);
                self.check(&self.env.subst(body, *i, &x), &self.env.subst(b, *j, &x))?;
                self.env.locals.pop();
                Ok(())
            }
            (Case(arms), Pi(Mode::Explicit, i, _, a, b)) => self.cases(arms, *i, a, b),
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
        let (fresh, x) = self.bind(name, &a, false);
        let body = self.env.subst(body, id, &x);
        self.env.let_values.insert(fresh, v.clone());
        let ty = if let Some(want) = want {
            self.check(&body, want)?;
            want.clone()
        } else {
            let ty = self.infer(&body)?;
            self.env.subst(&ty, fresh, v)
        };
        self.env.let_values.remove(&fresh);
        self.env.locals.pop();
        Ok(ty)
    }

    fn infer(&mut self, t: &Term) -> Checked<Term> {
        Ok(match t {
            Certificate(_) => bail!("proof needs an expected proposition"),
            Nat(_) => c("Nat"),
            Text(_) => c("Text"),
            Local(i, _) => self.local(*i).context("unbound local")?.ty.clone(),
            Const(n) => self
                .env
                .globals
                .get(n)
                .with_context(|| format!("unknown constant `{n}`"))?
                .ty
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
                    let (_, x) = self.bind(name, a, *mode == Mode::Evidence);
                    let range = self.form(&self.env.subst(b, *i, &x))?;
                    self.env.locals.pop();
                    range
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
                match self.env.simplify(&ty).named() {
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
                    (Const(n), args)
                        if let Some(g) = &self.guard
                            && g.name == *n =>
                    {
                        ensure!(
                            matches!(args.get(g.position), Some(Local(i, _))
                            if g.smaller.as_ref().is_some_and(|ids| ids.contains(i))),
                            "recursive call does not decrease structurally"
                        );
                        (self.env.signatures[n].clone(), args)
                    }
                    (Const(n), args) if !self.env.globals.contains_key(n) => {
                        return self.primitive(n, args);
                    }
                    _ => (self.infer(f)?, xs.as_slice()),
                };
                self.application(ty, args)?
            }
            Meta(_) | Case(_) | Lam(..) => bail!("cannot synthesize type of {t}"),
        })
    }

    fn application(&mut self, ty: Term, args: &[Term]) -> Checked<Term> {
        self.spine(ty, args.iter().map(Argument::Term))
    }

    fn spine<'a>(
        &mut self,
        mut ty: Term,
        args: impl IntoIterator<Item = Argument<'a>>,
    ) -> Checked<Term> {
        for arg in args {
            // Shared derivations consume only the declared telescope. Do not
            // unfold a theorem's conclusion to invent additional premises.
            if !matches!(ty, Pi(..)) && matches!(arg, Argument::Term(_)) {
                ty = self.env.simplify(&ty);
            }
            let Pi(_, i, _, a, b) = ty else {
                bail!("not a function: {ty}")
            };
            let value = match arg {
                Argument::Term(x) => {
                    self.check(x, &a)?;
                    Some(x)
                }
                Argument::Value(x, ty) => {
                    self.convert(&ty, &a)?;
                    Some(x)
                }
                Argument::Fact(ty) => {
                    self.convert(&ty, &a)?;
                    None
                }
                Argument::Derive(p) => {
                    ensure!(self.proves(p, &a), "invalid premise");
                    None
                }
            };
            ty = match value {
                Some(x) if i != 0 => self.env.subst(&b, i, x),
                None if b.free(i) => bail!("dependent use of erased proof"),
                _ => *b,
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
                if a != &c("Type") {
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

    fn cases(&mut self, arms: &[(Pattern, Term)], i: Id, a: &Term, b: &Term) -> Checked<()> {
        ensure!(!self.reduced, "residual pattern in reduced replay");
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

#[cfg(test)]
mod crosscheck;
#[cfg(test)]
mod tests;
