//! Replay closed core judgments in declaration order. The environment starts at
//! the prelude, not at the end of elaboration: no solved metas, pending goals,
//! let substitutions, or unchecked definitions are available to conversion.
//! The supplied bootstrap prefix is trusted. An Executable alone is not a
//! capability to run code: the verifier owns the sealed Verified wrapper.
#![forbid(unsafe_code)]

use Term::*;
use anyhow::{Context, Result as Checked, bail, ensure};
use naktam_core::{
    Diagnostic, Mode, Pattern, Span, Stores,
    compact::ListOp,
    product,
    term::{Code, Fields, Id, Term, arrow, c, call},
};
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
};
mod data;
mod eliminate;
mod integer;
pub mod interface;
mod normalize;
mod representation;
pub use eliminate::{Eliminate, Elimination, Recursor, Slot, lambdas};
pub use integer::Steps;
pub use interface::HostOp;
pub use normalize::Normalize;
type Result<T> = std::result::Result<T, Diagnostic>;

pub enum Declaration<'a> {
    Signature(&'a String),
    Def(&'a String),
    Data(&'a String, usize, Vec<&'a String>),
}
pub struct Header<'a> {
    pub name_span: Span,
    pub kind: Declaration<'a>,
}
pub struct Submission<'a> {
    pub headers: Vec<Header<'a>>,
    pub keys: &'a [String],
    pub stores: &'a Stores,
    pub types: BTreeMap<&'a str, &'a Term>,
    pub signatures: &'a BTreeMap<String, Term>,
    pub defs: &'a BTreeMap<String, Term>,
    pub recursors: &'a BTreeMap<String, Recursor>,
    pub entry: Option<&'a Term>,
}

/// A sealed signature is inseparable from a replay of its definition. The
/// body is available for elaboration templates, never installed by sealing.
pub struct Sealed {
    pub name: String,
    pub ty: Term,
    pub body: Term,
    pub theorem: bool,
}

pub struct SealedBatch {
    pub exports: Vec<Sealed>,
    pub fresh: Id,
}

// Preserve indexed map membership for derivation-only collections. A
// mixed collection has the type of an ordinary sorted product literal.
pub fn inputs(keys: &[String], stores: &Stores) -> Term {
    if !stores.is_empty() {
        let fields = keys
            .iter()
            .map(|key| {
                (
                    key.clone(),
                    c(naktam_core::objects::field_type(stores, key)),
                )
            })
            .collect();
        return product::row_type(fields, |_| false);
    }
    call(
        "KnownMap",
        [c("Drv"), List(keys.iter().cloned().map(Text).collect())],
    )
}

// Only the predicate spellings are part of linking. No proof names here.
pub const ORDER: [(&str, &str); 4] = [
    ("Greater", ">"),
    ("Less", "<"),
    ("AtLeast", ">="),
    ("AtMost", "<="),
];

pub const SPECIAL: &[&str] = &[
    "Refl", "evidence", "drv", "package", "override", "insert", "merge", "overlay", "Sigma",
    "Pair", "certify", "fst", "snd",
];
pub fn special(n: &str) -> bool {
    SPECIAL.contains(&n)
}

// Computational declarations and per-pass local reductions. No binding
// roles, unifier state, proof hints or theorem rewrites live here.
#[derive(Default)]
pub struct State {
    pub steps: Option<std::sync::Arc<Steps>>,
    pub list_operations: BTreeMap<String, ListOp>,
    pub erased_prefixes: BTreeMap<String, usize>,
    pub fresh: Cell<Id>,
    pub defs: BTreeMap<String, Term>,
    // Only replay appends to this order. Generated fold adapters are
    // conversion definitions; execution uses the admitted fused layout.
    pub order: Vec<String>,
    pub text_lists: RefCell<BTreeMap<String, Term>>,
    pub signatures: BTreeMap<String, Term>,
    pub families: BTreeMap<String, Vec<String>>,
    pub constructors: BTreeMap<String, Vec<Slot>>,
    pub host_layouts: BTreeMap<String, Vec<bool>>,
    pub recursors: BTreeMap<String, Recursor>,
    pub entry: Option<Term>,
    pub let_values: BTreeMap<Id, Term>,
}
impl State {
    pub fn snapshot(&self) -> Self {
        Self {
            steps: self.steps.clone(),
            list_operations: self.list_operations.clone(),
            erased_prefixes: self.erased_prefixes.clone(),
            defs: self.defs.clone(),
            order: self.order.clone(),
            recursors: self.recursors.clone(),
            families: self.families.clone(),
            constructors: self.constructors.clone(),
            host_layouts: self.host_layouts.clone(),
            fresh: self.fresh.clone(),
            ..Self::default()
        }
    }

    pub fn id(&self) -> Id {
        let id = self.fresh.get() + 1;
        self.fresh.set(id);
        id
    }
}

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

pub struct Environment {
    pub state: State,
    pub globals: BTreeMap<String, Term>,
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
pub struct Kernel {
    env: Environment,
    // A replay local needs only its fresh identity and checked domain.
    locals: Vec<(Id, Term)>,
    entry_type: Option<Term>,
}

// Residual type of substitution at checked endpoints x,y : A. In the
// computational fragment A must be small or Type. In erased equality
// derivations A need only be well formed, never passed as a small universe
// argument. The family and both premises still have to check.
fn substitution(env: &State, a: &Term, x: &Term, y: &Term, sort: Term) -> Term {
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
pub struct Executable {
    pub integers: BTreeMap<&'static str, naktam_core::compact::Integer>,
    pub list_operations: BTreeMap<String, ListOp>,
    pub erased_prefixes: BTreeMap<String, usize>,
    pub order: Vec<String>,
    pub keys: Vec<String>,
    pub stores: Stores,
    pub definitions: BTreeMap<String, Code>,
    pub entry: Option<Code>,
    pub entry_type: Option<Code>,
    pub recursors: BTreeMap<String, Recursor>,
    pub layouts: BTreeMap<String, Vec<bool>>,
    pub host_layouts: BTreeMap<String, Vec<bool>>,
}

impl Kernel {
    /// The seed is a trusted, replayed prefix, never a proposed submission.
    /// Drop transient scopes, entries, signatures and cached computations.
    pub fn new(seed: &State, globals: BTreeMap<String, Term>) -> Self {
        let env = Environment {
            state: seed.snapshot(),
            globals,
        };
        Self {
            env,
            locals: Vec::new(),
            entry_type: None,
        }
    }

    // A disposable elaboration probe can check a proposed lowering, never
    // export an executable or update a subsequent replay environment.
    pub fn candidate(mut self, body: &Term, ty: &Term) -> bool {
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

    // Only the host interface uses this entry point. Derive its runtime
    // mask here, from the same closed telescope that was just admitted.
    pub fn host(&mut self, name: &str, ty: &Term) -> Checked<()> {
        let sort = self
            .interface_sort(name, ty)
            .with_context(|| format!("invalid host signature {name}"))?;
        ensure!(sort != c("Prop"), "cannot assume a proof `{name}`");
        ensure!(
            interface::primitive(name).is_some(),
            "unclassified primitive `{name}`"
        );
        self.env.globals.insert(name.into(), ty.clone());
        let mut mask = vec![];
        let mut rest = ty;
        while let Pi(mode, _, _, _, b) = rest {
            mask.push(*mode == Mode::Explicit);
            rest = b;
        }
        // Capture even all-explicit telescopes: their length determines
        // saturation. A layout by itself does not authorize execution.
        self.env.host_layouts.insert(name.into(), mask);
        Ok(())
    }

    pub fn host_layouts(self) -> BTreeMap<String, Vec<bool>> {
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

    pub fn recheck_library(mut self, core: &Submission<'_>) -> Result<Environment> {
        self.replay(core)?;
        Ok(self.env)
    }

    // First replay the transparent batch. Then check each signed interface
    // against only the original prefix and earlier *opaque* interfaces. No
    // caller can request admission of a detached proposition or partial batch.
    pub fn recheck_sealed(mut self, core: &Submission<'_>) -> Checked<SealedBatch> {
        let mut opaque = Self::new(&self.env, self.env.globals.clone());
        self.replay(core)?;
        let mut exports = Vec::new();
        for header in &core.headers {
            let name = match &header.kind {
                Declaration::Signature(_) => continue,
                Declaration::Data(..) => bail!("cannot seal a data declaration"),
                Declaration::Def(name) => *name,
            };
            let ty = self
                .env
                .signatures
                .remove(name)
                .with_context(|| format!("missing sealed signature `{name}`"))?;
            let theorem = opaque.interface_sort(name, &ty)? == c("Prop");
            let mut result = &ty;
            while let Pi(_, _, _, _, range) = result {
                result = range;
            }
            ensure!(
                theorem || result == &c("Prop"),
                "{name} is not a proof or predicate"
            );
            opaque.env.globals.insert(name.clone(), ty.clone());
            let body = self
                .env
                .defs
                .remove(name)
                .context("missing sealed definition")?;
            exports.push(Sealed {
                name: name.clone(),
                ty,
                body,
                theorem,
            });
        }
        Ok(SealedBatch {
            exports,
            fresh: self.env.fresh.get().max(opaque.env.fresh.get()),
        })
    }

    pub fn recheck(mut self, core: &Submission<'_>) -> Result<Executable> {
        self.replay(core)?;
        // Export only what was admitted here, not the elaborator's maps.
        let mut layouts = BTreeMap::new();
        for (name, slots) in &self.env.constructors {
            let layout = slots.iter().map(|s| *s != Slot::Hidden).collect();
            layouts.insert(name.clone(), layout);
        }
        let export = |t: Term| t.into_code().map_err(|msg| Diagnostic::new(None, msg));
        Ok(Executable {
            integers: self.env.integer_operations(),
            list_operations: self.env.state.list_operations,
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
        let packages = inputs(keys, stores);
        let mut supplied = false;
        for arg in args {
            let Pi(mode, i, _, a, b) = ty else {
                bail!("extra entry argument")
            };
            if mode == Mode::Explicit {
                ensure!(!supplied, "invalid entry argument");
                if arg == &c("#objects") {
                    self.convert(&a, &c("Objects"))?;
                } else if stores.is_empty() {
                    ensure!(arg == &c("#inputs"), "invalid entry argument");
                    self.convert(&a, &packages)?;
                } else {
                    // Check the exact wiring as well as the types: a swap of
                    // two Store slots would otherwise be well typed.
                    self.convert(&a, &packages)?;
                    let expected = product::input_argument(keys, packages.clone())
                        .context("invalid mixed input layout")?;
                    ensure!(arg == &expected, "invalid mixed input argument");
                    // Give the opaque leaves their actual kinds only while
                    // checking this argument. No declaration or hidden
                    // argument can name them. All constructors check normally.
                    let slots: Vec<_> = (0..keys.len()).map(product::input_slot).collect();
                    ensure!(
                        slots.iter().all(|s| !self.env.globals.contains_key(s)),
                        "reserved input slot"
                    );
                    for (slot, key) in slots.iter().zip(keys) {
                        self.env.globals.insert(
                            slot.clone(),
                            c(naktam_core::objects::field_type(stores, key)),
                        );
                    }
                    let checked = self.check(arg, &a);
                    for slot in slots {
                        self.env.globals.remove(&slot);
                    }
                    checked?;
                }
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

#[cfg(feature = "test-support")]
pub mod testing;

#[cfg(test)]
mod tests;
