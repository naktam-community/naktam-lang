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
            // Unqualified operators and internal markers are not globals.
            if special(n)
                || (!n.contains('.')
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

pub(super) struct Kernel {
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
}

impl Kernel {
    pub(super) fn new(prelude: &Checker) -> Self {
        Self {
            env: prelude.prelude_context(),
            entry_type: None,
        }
    }

    // Both host assumptions and sealed definitions need a closed interface
    // that is well formed without unfolding any opaque implementation.
    pub(super) fn opaque(&mut self, name: &str, ty: &Term) -> Checked<Term> {
        ensure!(
            !self.env.globals.contains_key(name),
            "duplicate declaration"
        );
        ensure!(!ty.metas() && ty.scoped(0), "open signature");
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
        for name in self.env.arities.keys() {
            let mut ty = self.env.nf(&self.env.globals[name].ty);
            let mut layout = vec![];
            while let Pi(mode, _, _, _, body) = ty {
                layout.push(mode == Mode::Explicit);
                ty = *body;
            }
            layouts.insert(name.clone(), layout);
        }
        Ok(Executable {
            definitions: self.env.defs,
            entry: self.env.entry,
            entry_type: self.entry_type,
            recursors: self.env.recursors,
            layouts,
        })
    }

    fn declaration(&mut self, item: &Item, core: &Checker, keys: &[String]) -> Checked<()> {
        match &item.kind {
            ItemKind::Signature(n, _) => {
                let ty = core.signatures.get(n).context("missing signature")?;
                ensure!(ty.scoped(0) && !ty.metas(), "open signature `{n}`");
                self.form(ty)?;
                self.env.signatures.insert(n.clone(), ty.clone());
            }
            ItemKind::Data(n, params, ctors) => self.data(n, params.len(), ctors, core)?,
            ItemKind::Def(n, _) => {
                ensure!(!self.env.globals.contains_key(n), "cannot redefine `{n}`");
                let ty = &core.globals.get(n).context("missing type")?.ty;
                let body = core.defs.get(n).context("missing definition")?;
                ensure!(ty.scoped(0) && !ty.metas(), "open type `{n}`");
                ensure!(!body.metas() && body.scoped(0), "open definition `{n}`");
                self.classifier(ty)?;
                if let Some(sig) = self.env.signatures.get(n) {
                    self.convert(ty, sig)?;
                }
                // Rediscover self-calls in the executable term, without
                // trusting the elaborator's decreasing-argument table.
                let recursive = body.references_global(n);
                if recursive {
                    ensure!(
                        self.env.signatures.contains_key(n),
                        "missing signature for recursive definition `{n}`"
                    );
                    self.env.global(n, ty.clone(), None);
                }
                self.check(body, ty).with_context(|| format!("in `{n}`"))?;
                if recursive {
                    let index = self.env.structural(n, None, body, ty)?;
                    self.env.recursive.insert(n.clone(), index);
                } else {
                    self.env.global(n, ty.clone(), None);
                }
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
        let (head, args) = entry.context("missing entry application")?.named();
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
            ty = self.env.nf(&b.subst(i, arg));
        }
        ensure!(
            supplied && !matches!(ty, Pi(Mode::Implicit | Mode::Evidence, ..)),
            "incomplete entry"
        );
        Ok(ty)
    }

    fn convert(&self, got: &Term, want: &Term) -> Checked<()> {
        ensure!(self.env.defeq(got, want), "expected {want}, found {got}");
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
        self.form(t)?;
        ensure!(!self.env.large(t), "expected a small type, found {t}");
        Ok(())
    }

    fn local(&self, id: Id) -> Option<&Binding> {
        self.env
            .locals
            .iter()
            .rev()
            .find(|b| matches!(b.value, Local(i, _) if i == id))
    }

    fn bind(&mut self, id: Id, name: &str, domain: &Term, evidence: bool) -> Checked<Term> {
        ensure!(
            id != 0 && self.local(id).is_none(),
            "invalid binder identity {id}"
        );
        let x = Local(id, name.into());
        self.env
            .bind(name, domain.clone(), x.clone(), None, evidence);
        Ok(x)
    }

    fn prove(&self, goal: &Term, guards: &mut std::slice::Iter<'_, Id>) -> Checked<()> {
        ensure!(
            guards
                .next()
                .and_then(|id| self.env.certificates.get(id))
                .is_some_and(|p| p.checks(&self.env, goal)),
            "cannot establish evidence: {goal}"
        );
        Ok(())
    }

    fn check(&mut self, t: &Term, want: &Term) -> Checked<()> {
        let want = self.env.nf(want);
        match (t, &want) {
            (Guard(inner, ids), _) if **inner == c("#proof") => {
                ensure!(ids.len() == 1, "expected one proof certificate");
                self.prove(&want, &mut ids.iter())
            }
            (Const(n), _) if n == "#proof" => {
                ensure!(
                    proof::Proof::Refl.checks(&self.env, &want),
                    "cannot establish evidence: {want}"
                );
                Ok(())
            }
            (Lam(i, name, body), Pi(mode, j, _, a, b)) => {
                let x = self.bind(*i, name, a, *mode == Mode::Evidence)?;
                self.check(body, &b.subst(*j, &x))?;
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
                self.let_body(*i, name, body, v, Some(&want))?;
                Ok(())
            }
            _ => {
                let got = self.infer(t)?;
                self.convert(&got, &want)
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
        self.bind(id, name, &a, false)?;
        self.env.let_values.insert(id, v.clone());
        let ty = if let Some(want) = want {
            self.check(body, want)?;
            want.clone()
        } else {
            self.infer(body)?.subst(id, v)
        };
        self.env.let_values.remove(&id);
        self.env.locals.pop();
        Ok(ty)
    }

    fn infer(&mut self, t: &Term) -> Checked<Term> {
        let (node, mut guards) = match t {
            Guard(node, ids) => (&**node, ids.iter()),
            _ => (t, [].iter()),
        };
        let ty = self.infer_node(node, &mut guards)?;
        ensure!(guards.len() == 0, "unused proof certificate");
        Ok(ty)
    }

    fn infer_node(&mut self, t: &Term, guards: &mut std::slice::Iter<'_, Id>) -> Checked<Term> {
        Ok(match t {
            Guard(..) => bail!("nested proof guards"),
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
                if *i != 0 {
                    self.bind(*i, name, a, *mode == Mode::Evidence)?;
                }
                let range = self.form(b)?;
                if *i != 0 {
                    self.env.locals.pop();
                }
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
                    ("Record", [row]) => self
                        .env
                        .field_type(row, k, |tail| {
                            let proof::Proof::Local(slot) =
                                self.env.certificates.get(guards.next()?)?
                            else {
                                return None;
                            };
                            self.env.field_at(*slot, tail, k)
                        })
                        .context("missing field or invalid field certificate")?,
                    ("KnownMap", [item, keys]) => {
                        self.prove(&call("Member", [Text(k.clone()), keys.clone()]), guards)?;
                        item.clone()
                    }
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
                        return self.primitive(n, args, guards);
                    }
                    _ => (self.infer(f)?, xs.as_slice()),
                };
                self.application(ty, args)?
            }
            Meta(_) | Case(_) | Lam(..) => bail!("cannot synthesize type of {t}"),
        })
    }

    fn application(&mut self, mut ty: Term, args: &[Term]) -> Checked<Term> {
        for arg in args {
            let Pi(_, i, _, a, b) = self.env.nf(&ty) else {
                bail!("not a function: {ty}")
            };
            self.check(arg, &a)?;
            ty = b.subst(i, arg);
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

    fn primitive(
        &mut self,
        n: &str,
        args: &[Term],
        guards: &mut std::slice::Iter<'_, Id>,
    ) -> Checked<Term> {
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
            ("==" | "!=", [x, y]) => {
                let a = self.infer(x)?;
                ensure!(self.env.comparable(&self.env.nf(&a)), "not comparable: {a}");
                self.check(y, &a)?;
                c("Bool")
            }
            ("+" | "-" | "*" | "/" | "<" | "<=" | ">" | ">=", [x, y]) => {
                self.check(x, &c("Nat"))?;
                self.check(y, &c("Nat"))?;
                if n == "/" {
                    self.prove(&call(">", [y.clone(), Nat(0u8.into())]), guards)?;
                }
                c(if matches!(n, "+" | "-" | "*" | "/") {
                    "Nat"
                } else {
                    "Prop"
                })
            }
            ("#concat", xs) => {
                for x in xs {
                    self.check(x, &c("Text"))?;
                }
                c("Text")
            }
            ("#lookup", [r, k]) => {
                self.check(k, &c("Text"))?;
                let ty = self.infer(r)?;
                let ty = self.env.nf(&ty);
                let ("KnownMap", [item, _]) = ty.named() else {
                    bail!("expected package set or known map")
                };
                call("Option", [item.clone()])
            }
            ("insert", [key, x, r]) => {
                self.check(key, &c("Text"))?;
                let a = self.infer(x)?;
                ensure!(!self.env.large(&a), "large inserted field");
                let ty = self.infer(r)?;
                let ty = self.env.nf(&ty);
                let ("Record", [s]) = ty.named() else {
                    bail!("expected a record")
                };
                self.prove(&call("Missing", [s.clone(), key.clone()]), guards)?;
                call("Record", [call("extend", [key.clone(), a, s.clone()])])
            }
            ("merge" | "overlay" | "override", [l, r]) => {
                let lt = self.infer(l)?;
                let rt = self.infer(r)?;
                let (lt, rt) = (self.env.nf(&lt), self.env.nf(&rt));
                let ("Record", [Row(right)]) = rt.named() else {
                    bail!("expected a record")
                };
                match lt.named() {
                    ("KnownMap", [item, keys]) if n == "override" => {
                        for (key, ty) in right {
                            self.convert(ty, item)?;
                            self.prove(&call("Member", [Text(key.clone()), keys.clone()]), guards)?;
                        }
                        lt
                    }
                    ("Record", [Row(left)]) => {
                        let mut fields = left.clone();
                        for (key, ty) in right {
                            match n {
                                "merge" => {
                                    ensure!(!left.contains_key(key), "duplicate field `{key}`")
                                }
                                "override" => {
                                    self.convert(ty, left.get(key).context("missing field")?)?
                                }
                                _ => (),
                            }
                            fields.insert(key.clone(), ty.clone());
                        }
                        call("Record", [Row(fields)])
                    }
                    _ => bail!("invalid {n} operand"),
                }
            }
            _ => bail!("unknown or malformed primitive `{n}`"),
        })
    }

    // Consume the submitted layout directly. Inversion may determine hidden
    // arguments, but all field domains and the final result are recovered
    // here from the admitted constructor, in runtime argument order.
    fn pattern(&mut self, pat: &Pattern, domain: &Term) -> Checked<(Term, Pattern)> {
        let mut explicit = pat.clone();
        if !pat.constructor {
            ensure!(
                pat.args.is_empty() && pat.name != "_" && pat.name != "#index",
                "incorrect pattern layout"
            );
            let value = Local(self.env.id(), pat.name.clone());
            self.env
                .bind(&pat.name, domain.clone(), value.clone(), None, false);
            return Ok((value, explicit));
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
        explicit.args.clear();
        for (pos, child) in pat.args.iter().enumerate() {
            let Pi(mode, i, _, field, rest) = ty else {
                bail!("extra pattern field")
            };
            let arg = if mode == Mode::Explicit {
                let (arg, p) = self.pattern(child, &field)?;
                let (slot, _) = view.fields[explicit.args.len()];
                substitutions.push((slot, arg.clone()));
                explicit.args.push(p);
                arg
            } else {
                let (slot, _) = view.hidden[&pos];
                let arg = &view.value.named().1[pos];
                let bind = matches!(arg, Local(j, _) if *j == slot);
                ensure!(
                    !child.constructor
                        && child.args.is_empty()
                        && child.name == if bind { "#index" } else { "_" },
                    "incorrect pattern layout"
                );
                if bind {
                    self.env.bind("", *field, arg.clone(), None, false);
                }
                substitutions
                    .iter()
                    .fold(arg.clone(), |v, (j, x)| v.subst(*j, x))
            };
            ty = rest.subst(i, &arg);
            value = value.app(arg);
        }
        ensure!(!matches!(ty, Pi(..)), "missing pattern field");
        for (id, refined) in view.refinements {
            let v = substitutions
                .iter()
                .fold(refined, |v, (j, x)| v.subst(*j, x));
            self.env.let_values.insert(id, v);
        }
        self.convert(&ty, &domain)
            .context("pattern result indices")?;
        Ok((value, explicit))
    }

    fn cases(&mut self, arms: &[(Pattern, Term)], i: Id, a: &Term, b: &Term) -> Checked<()> {
        let mut patterns = vec![];
        for (pat, rhs) in arms {
            let mark = self.env.locals.len();
            let lets = self.env.let_values.clone();
            let (value, p) = self.pattern(pat, a)?;
            let mut body = rhs.clone();
            let mut ids = BTreeSet::new();
            for binding in &self.env.locals[mark..] {
                let Lam(id, _, tail) = body else {
                    bail!("missing pattern binder")
                };
                ensure!(
                    id != 0 && self.local(id).is_none() && ids.insert(id),
                    "invalid pattern binder"
                );
                // Opening this binder must not hide a reused identity from
                // the structural recursion check on the original branch.
                ensure!(
                    !tail.any(&|t| matches!(t, Lam(j, ..) | Pi(_, j, ..) if *j == id)),
                    "shadowed pattern identity"
                );
                body = tail.subst(id, &binding.value);
            }
            self.check(&body, &b.subst(i, &value))?;
            self.env.locals.truncate(mark);
            self.env.let_values = lets;
            patterns.push(p);
        }
        let rows = patterns.iter().map(|p| vec![Some(p)]).collect();
        ensure!(
            self.env.covered(&[self.env.nf(a)], rows, &mut 10000),
            "non-exhaustive match"
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests;
