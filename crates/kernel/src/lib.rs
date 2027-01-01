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
    term::{Code, Id, Term, arrow, c, call},
    timings,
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
mod session;
pub use eliminate::{Eliminate, Elimination, Recursor, Slot, lambdas};
pub use integer::Steps;
pub use interface::HostOp;
pub use normalize::{Normalize, Reductions};
pub use session::ReplaySession;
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

// Reconstruct the actual indexed host type, not a surface alias. The two
// indices are ordinary constructors admitted before the host signatures.
fn input_handle(artifact: bool) -> Term {
    call(
        "#identity.Handle",
        [c(if artifact {
            "#identity.Artifact"
        } else {
            "#identity.Producer"
        })],
    )
}

// Preserve indexed map membership for derivation-only collections. A
// mixed collection has the type of an ordinary sorted product literal.
pub fn inputs(keys: &[String], stores: &Stores) -> Term {
    if !stores.is_empty() {
        let fields = keys
            .iter()
            .map(|key| (key.clone(), input_handle(stores.contains_key(key))))
            .collect();
        return product::row_type(fields, |_| false);
    }
    call(
        "KnownMap",
        [
            input_handle(false),
            List(keys.iter().cloned().map(Text).collect()),
        ],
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
    pub header_reductions: Option<Reductions>,
}
impl State {
    /// End both reduction histories even when a binding is overwritten
    /// in place or a branch restores a map of exactly the same size.
    pub fn invalidate_reductions(&mut self) {
        if let Some(scope) = &mut self.header_reductions {
            *scope = Reductions::default();
        }
    }

    pub fn bind_let(&mut self, id: Id, value: Term) {
        self.invalidate_reductions();
        self.let_values.insert(id, value);
    }

    pub fn restore_lets(&mut self, values: BTreeMap<Id, Term>) {
        self.invalidate_reductions();
        self.let_values = values;
    }

    fn pop_let(&mut self, id: Id) {
        self.invalidate_reductions();
        self.let_values.remove(&id);
    }

    fn lookup_constructor(&self, name: &str) -> Option<&[Slot]> {
        session::observe(name);
        // A miss matters too: a new constructor can make a head inert.
        #[cfg(feature = "test-support")]
        testing::read_layout(name);
        self.constructors.get(name).map(Vec::as_slice)
    }

    fn lookup_recursor(&self, name: &str) -> Option<&Recursor> {
        session::observe(name);
        // The probe still requires an identical set of eliminator names.
        let layout = self.recursors.get(name)?;
        #[cfg(feature = "test-support")]
        testing::read_layout(name);
        Some(layout)
    }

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
        // A wrapped ID could alias a submitted binder in release builds.
        let id = self
            .fresh
            .get()
            .checked_add(1)
            .expect("binder identity exhausted");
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
        session::observe(name);
        #[cfg(feature = "test-support")]
        testing::read_type(name);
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
    pub definition_types: BTreeMap<String, Code>,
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

    fn replay(
        &mut self,
        core: &Submission<'_>,
        mut trial: Option<&mut session::Trial<'_>>,
    ) -> Result<()> {
        #[cfg(feature = "test-support")]
        let _validation = testing::Clock::work(testing::WorkKind::Validation);
        declarations(core)?;
        #[cfg(feature = "test-support")]
        drop(_validation);
        // Open binders above every ID in the submitted terms, not above an
        // unchecked counter from the elaborator.
        #[cfg(feature = "test-support")]
        let _scan = testing::Clock::work(testing::WorkKind::ScopeScan);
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
        #[cfg(feature = "test-support")]
        drop(_scan);
        self.reserve(largest)
            .map_err(|e| Diagnostic::new(None, format!("core check failed: {e}")))?;
        if let Some(log) = trial.as_deref_mut() {
            log.begin(self.env.fresh.get());
        }
        for item in &core.headers {
            let (kind, name) = match &item.kind {
                Declaration::Signature(n) => (timings::SIGNATURE, n),
                Declaration::Def(n) => (timings::DEFINITION, n),
                Declaration::Data(n, ..) => (timings::DATA, n),
            };
            let before = self.env.fresh.get();
            let mut time = timings::header(timings::REPLAY, kind, name);
            if let Some(log) = trial.as_deref_mut()
                && log.restore(self, item, core)
            {
                if let Some(clock) = &mut time {
                    clock.reinstated();
                }
                continue;
            }
            #[cfg(feature = "test-support")]
            let _timer = testing::header();
            let recording = trial.as_deref().and_then(session::Trial::recording);
            if let Err(e) = self.declaration(item, core) {
                return Err(Diagnostic::new(
                    item.name_span.clone(),
                    format!("core check failed: {e:#}"),
                ));
            }
            if let (Some(log), Some(recording)) = (trial.as_deref_mut(), recording) {
                log.record(self, item, core, before, recording);
            }
        }
        Ok(())
    }

    pub fn recheck_library(mut self, core: &Submission<'_>) -> Result<Environment> {
        self.replay(core, None)?;
        Ok(self.env)
    }

    // First replay the transparent batch. Then check each signed interface
    // against only the original prefix and earlier *opaque* interfaces. No
    // caller can request admission of a detached proposition or partial batch.
    pub fn recheck_sealed(mut self, core: &Submission<'_>) -> Checked<SealedBatch> {
        let mut opaque = Self::new(&self.env, self.env.globals.clone());
        self.replay(core, None)?;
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

    pub fn recheck(self, core: &Submission<'_>) -> Result<Executable> {
        self.recheck_with(core, None, Self::export)
    }

    /// Replay and check exportability without returning executable code.
    pub fn validate(self, core: &Submission<'_>) -> Result<()> {
        self.recheck_with(core, None, Self::validate_export)
    }

    fn recheck_with<T>(
        mut self,
        core: &Submission<'_>,
        trial: Option<&mut session::Trial<'_>>,
        finish: fn(Self, &Submission<'_>) -> Result<T>,
    ) -> Result<T> {
        {
            let _time = timings::phase(timings::REPLAY);
            #[cfg(feature = "test-support")]
            let _clock = testing::Clock::phase();
            self.replay(core, trial)?;
        }
        let _time = timings::phase(timings::EXPORT);
        #[cfg(feature = "test-support")]
        let _clock = testing::Clock::phase();
        finish(self, core)
    }

    fn validate_export(self, core: &Submission<'_>) -> Result<()> {
        // `into_code` fails only on these three draft nodes. Check even
        // erased operands. Compute-mode normalization of ordered types
        // cannot introduce them from clean inputs (docs/CHECK-EXPORT.md).
        fn clean(t: &Term) -> bool {
            match t {
                Meta(_) | Certificate(_) | Case(..) => false,
                Const(_) | Local(..) | Nat(_) | Text(_) => true,
                Lam(_, _, body) => clean(body),
                Pi(_, _, _, a, b) | Ann(a, b) => clean(a) && clean(b),
                App(f, xs) => clean(f) && xs.iter().all(clean),
                List(xs) => xs.iter().all(clean),
            }
        }
        if self.env.let_values.is_empty()
            && self.env.fresh.get() <= Id::MAX / 2
            && self
                .env
                .order
                .iter()
                .all(|n| self.env.globals.contains_key(n))
            && self.env.globals.values().all(clean)
            && self.env.defs.values().all(clean)
            && self.env.text_lists.borrow().values().all(clean)
            && self.env.entry.as_ref().is_none_or(clean)
            && self.entry_type.as_ref().is_none_or(clean)
        {
            return Ok(());
        }
        // The scan is sufficient, not necessary: a raw type can reduce
        // away a residual, or a seed binding may not be exported at all.
        self.export(core).map(drop)
    }

    fn export(self, core: &Submission<'_>) -> Result<Executable> {
        #[cfg(feature = "test-support")]
        let _materialize = timings::phase("materialize");
        // Export only what was admitted here, not the elaborator's maps.
        let mut layouts = BTreeMap::new();
        for (name, slots) in &self.env.constructors {
            let layout = slots.iter().map(|s| *s != Slot::Hidden).collect();
            layouts.insert(name.clone(), layout);
        }
        let export = |t: Term| {
            #[cfg(feature = "test-support")]
            let _clock = testing::Clock::work(testing::WorkKind::Serialization);
            t.into_code().map_err(|msg| Diagnostic::new(None, msg))
        };
        let definition_types = self
            .env
            .state
            .order
            .iter()
            .map(|name| Ok((name.clone(), export(self.env.nf(&self.env.globals[name]))?)))
            .collect::<Result<_>>()?;
        Ok(Executable {
            definition_types,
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

    // Only this header's frozen prefix. Never retain across a definition
    // write, even for the subsequent entry check, or on failed checking.
    fn in_declaration<T>(&mut self, check: impl FnOnce(&mut Self) -> Checked<T>) -> Checked<T> {
        self.env.header_reductions = Some(Reductions::default());
        let result = check(self);
        self.env.header_reductions = None;
        result
    }

    fn declaration(&mut self, item: &Header<'_>, core: &Submission<'_>) -> Checked<()> {
        match item.kind {
            Declaration::Signature(n) => {
                let ty = core.signatures.get(n).context("missing signature")?;
                ensure!(ty.closed(), "open signature `{n}`");
                self.in_declaration(|s| s.form(ty))?;
                self.env.signatures.insert(n.clone(), ty.clone());
            }
            Declaration::Data(n, params, ref ctors) => {
                #[cfg(feature = "test-support")]
                let _clock = testing::Clock::work(testing::WorkKind::Data);
                self.data(n, params, ctors, core)?
            }
            Declaration::Def(n) => {
                #[cfg(feature = "test-support")]
                let _preflight = testing::Clock::work(testing::WorkKind::Preflight);
                ensure!(!self.env.globals.contains_key(n), "cannot redefine `{n}`");
                let ty = *core.types.get(n.as_str()).context("missing type")?;
                let body = core.defs.get(n).context("missing definition")?;
                ensure!(ty.closed(), "open type `{n}`");
                let recursive = body
                    .closed_references_global(n)
                    .with_context(|| format!("open definition `{n}`"))?;
                self.in_declaration(|s| {
                    s.classifier(ty)?;
                    if let Some(sig) = s.env.signatures.get(n) {
                        s.convert(ty, sig)?;
                    }
                    if recursive {
                        bail!("residual recursion in `{n}`");
                    }
                    #[cfg(feature = "test-support")]
                    drop(_preflight);
                    #[cfg(feature = "test-support")]
                    let _checking = testing::Clock::work(testing::WorkKind::Checking);
                    s.check(body, ty).with_context(|| format!("in `{n}`"))
                })?;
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
                if stores.is_empty() {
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
                        self.env
                            .globals
                            .insert(slot.clone(), input_handle(stores.contains_key(key)));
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
            ty = self.env.nf(&normalize::subst_owned(&self.env, *b, i, arg));
        }
        ensure!(
            supplied && !matches!(ty, Pi(Mode::Implicit | Mode::Evidence, ..)),
            "incomplete entry"
        );
        Ok(ty)
    }

    fn convert(&self, got: &Term, want: &Term) -> Checked<()> {
        #[cfg(feature = "test-support")]
        let _clock = testing::Clock::call(testing::CallKind::Convert);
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

    // Never index a let by a submitted binder: that number could also
    // occur inside a global or the expected type. No proof search roles
    // or inference data are attached to replay locals.
    fn bind(&mut self, name: &str, domain: &Term) -> (Id, Term) {
        let id = self.env.id();
        self.locals.push((id, domain.clone()));
        (id, Local(id, name.into()))
    }

    fn check(&mut self, t: &Term, want: &Term) -> Checked<()> {
        #[cfg(feature = "test-support")]
        let _clock = testing::Clock::call(testing::CallKind::Check);
        // Only introduction forms need the expected type's outer shape.
        // Conversion and evidence already normalize their own goals. Keep
        // the rest of a visible telescope intact until its arguments arrive.
        let reduced;
        let expose = match t {
            Lam(..) => !matches!(want, Pi(..)),
            List(_) => !matches!(want.named(), ("List", [_])),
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
        #[cfg(feature = "test-support")]
        let _clock = testing::Clock::call(testing::CallKind::LetBody);
        // Open a run of lets one RHS at a time. Substituting into the whole
        // suffix at every level keeps all those copies alive during replay.
        // The replacements are distinct fresh locals above the entire body,
        // so we can defer each substitution until we reach its uses.
        fn open(env: &Environment, t: &Term, names: &BTreeMap<Id, Term>) -> Term {
            match t {
                Local(i, _) => names.get(i).unwrap_or(t).clone(),
                // A nested binder can shadow a name in an open probe. Use
                // ordinary capture-avoiding substitution in that case.
                Lam(i, ..) | Pi(_, i, ..) if names.contains_key(i) => names
                    .iter()
                    .fold(t.clone(), |t, (id, x)| env.subst(&t, *id, x)),
                _ => t.map_children(|x| open(env, x, names)),
            }
        }
        self.reserve(highest(body))?;
        let mut names = BTreeMap::new();
        let mut frames = Vec::new();
        let mut result = (|| {
            let mut current = (id, name, body, v.clone());
            let tail = loop {
                let (id, name, body, arg) = current;
                let a = self.infer(&arg)?;
                let (fresh, x) = self.bind(name, &a);
                // Checked results never restore an RHS after removing its
                // temporary local. Keep every inferred RHS as before: testing
                // each nested suffix for occurrence would itself be quadratic.
                let restore = want.is_none();
                // Only the grouped manifest proof needs a fresh conversion
                // budget per shared tail. A runtime List Text (e.g. generated
                // names) may be expensive to normalize and never used in a type.
                let manifest = if matches!(arg.named(), ("#list.blocks", [_, _, _]))
                    && matches!(a.named(), ("List", [Const(n)]) if n == "Text")
                {
                    match self.env.nf(&arg) {
                        list @ List(_) if matches!(&list, List(xs) if xs.iter().all(|x| matches!(x, Text(_)))) => {
                            Some(list)
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let (value, saved) = match (manifest, restore) {
                    (Some(value), true) => (value, Some(arg)),
                    (Some(value), false) => (value, None),
                    (None, true) => (arg.clone(), Some(arg)),
                    (None, false) => (arg, None),
                };
                self.env.bind_let(fresh, value);
                frames.push((fresh, saved));
                if id != 0 {
                    names.insert(id, x);
                }
                let (Lam(next, label, tail), [rhs]) = body.split() else {
                    break open(&self.env, body, &names);
                };
                current = (*next, label, tail, open(&self.env, rhs, &names));
            };
            match want {
                Some(want) => self.check(&tail, want).map(|_| want.clone()),
                None => self.infer(&tail),
            }
        })();
        for (fresh, arg) in frames.into_iter().rev() {
            if want.is_none()
                && let Ok(ty) = &mut result
                && ty.free(fresh)
                && let Some(arg) = arg
            {
                *ty = self.env.subst(ty, fresh, &arg);
            }
            self.env.pop_let(fresh);
            self.locals.pop();
        }
        result
    }

    fn infer(&mut self, t: &Term) -> Checked<Term> {
        #[cfg(feature = "test-support")]
        let _clock = testing::Clock::call(testing::CallKind::Infer);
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
                .global_type(n)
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
            List(xs) => {
                let a = self.infer(xs.first().context("untyped empty list")?)?;
                self.check(&a, &c("Type"))?;
                for x in &xs[1..] {
                    self.check(x, &a)?;
                }
                call("List", [a])
            }
            App(f, xs) => {
                let (ty, args) = match (&**f, xs.as_slice()) {
                    (_, []) => bail!("empty application"),
                    (Lam(i, name, body), [v, rest @ ..]) => {
                        (self.let_body(*i, name, body, v, None)?, rest)
                    }
                    (Const(n), args) if self.env.global_type(n).is_none() => {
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
        #[cfg(feature = "test-support")]
        let _clock = testing::Clock::call(testing::CallKind::Application);
        for arg in args {
            #[cfg(feature = "test-support")]
            let normalized = !matches!(ty, Pi(..));
            if !matches!(ty, Pi(..)) {
                ty = self.env.nf(&ty);
            }
            let Pi(_, i, _, a, b) = ty else {
                bail!("not a function: {ty}")
            };
            #[cfg(feature = "test-support")]
            testing::application_argument(i != 0, normalized);
            self.check(arg, &a)?;
            ty = if i == 0 {
                *b
            } else {
                normalize::subst_owned(&self.env, *b, i, arg)
            };
        }
        Ok(ty)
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
