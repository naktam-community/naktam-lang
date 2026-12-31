//! Private module admission logs. Never constructed from a deserialized
//! proposal or a compiler checkpoint. See docs/MODULE-REPLAY.md and
//! docs/BINDER-REPLAY.md.
use super::*;
use std::sync::Arc;

type History = BTreeMap<String, Vec<Arc<Admission>>>;
type Version = Arc<()>;
type Reads = BTreeSet<String>;

// Normalization is shared by both passes. Only synchronous, independent
// kernel judgments enter this private recording scope. No callbacks, disk
// state, compiler traces or user-supplied read sets participate.
thread_local! {
    static READS: RefCell<Option<Reads>> = const { RefCell::new(None) };
}

pub(super) fn observe(name: &str) {
    READS.with_borrow_mut(|slot| {
        if let Some(keys) = slot
            && !keys.contains(name)
        {
            keys.insert(name.to_owned());
        }
    });
}

pub(super) struct Recording;
impl Recording {
    fn start() -> Self {
        READS.with_borrow_mut(|slot| {
            assert!(slot.is_none());
            *slot = Some(Reads::new());
        });
        Self
    }
    fn finish(self) -> Reads {
        READS.take().expect("missing replay observations")
    }
}
impl Drop for Recording {
    fn drop(&mut self) {
        READS.take();
    }
}

/// One fixed trusted bootstrap seed and the effects of a successful replay.
/// A caller can shorten the eligible prefix but cannot supply an admission.
pub struct ReplaySession {
    seed: Kernel,
    seed_max: Id,
    base: Id,
    keys: Vec<String>,
    stores: Stores,
    prior: History,
    reused: usize,
}

impl ReplaySession {
    pub fn new(seed: Kernel) -> Self {
        // A low-level caller may supply a seed with a cursor below a
        // binding in its snapshot. Never translate across that binding.
        let seed_max = seed
            .env
            .globals
            .values()
            .chain(seed.env.defs.values())
            .map(highest)
            .max()
            .unwrap_or_default();
        Self {
            seed,
            seed_max,
            base: 0,
            keys: Vec::new(),
            stores: Stores::new(),
            prior: History::new(),
            reused: 0,
        }
    }

    pub fn reused_headers(&self) -> usize {
        self.reused
    }

    pub fn recheck(&mut self, core: &Submission<'_>, imports: usize) -> Result<Executable> {
        self.run(core, imports, Kernel::export)
    }

    /// Use the identical replay transaction, but return no executable.
    pub fn validate(&mut self, core: &Submission<'_>, imports: usize) -> Result<()> {
        self.run(core, imports, Kernel::validate_export)
    }

    fn run<T>(
        &mut self,
        core: &Submission<'_>,
        imports: usize,
        finish: fn(Kernel, &Submission<'_>) -> Result<T>,
    ) -> Result<T> {
        self.reused = 0;
        let compatible = self.keys == core.keys && &self.stores == core.stores;
        let mut trial = Trial {
            prior: compatible.then_some(&self.prior),
            prior_base: self.base,
            seed_max: self.seed_max,
            base: 0,
            remaining: imports.min(core.headers.len()),
            next: History::new(),
            blocked: BTreeSet::new(),
            writers: BTreeMap::new(),
            reused: 0,
        };
        let kernel = Kernel::new(&self.seed.env, self.seed.env.globals.clone());
        let output = kernel.recheck_with(core, Some(&mut trial), finish)?;
        // Publish only after both replay and export checks have succeeded.
        self.keys = core.keys.to_vec();
        self.stores = core.stores.clone();
        self.reused = trial.reused;
        self.base = trial.base;
        self.prior = trial.next;
        Ok(output)
    }
}

struct Admission {
    version: Version,
    reads: Vec<(String, Option<Version>)>,
    // Both endpoints count private allocations, not absolute binder IDs.
    // Even data versions are interpreted relative to this history's base.
    before: Id,
    after: Id,
    effect: Effect,
}

#[derive(PartialEq, Eq)]
enum Effect {
    Signature(String, Term),
    Definition(String, Term, Term),
    // Data is not reinstated. Compare all inputs of the independently
    // regenerated family (including absent private eliminators) to decide
    // whether subsequent declarations still have the identical context.
    Data {
        name: String,
        parameters: usize,
        ty: Term,
        branches: Vec<(String, Term)>,
        eliminators: Vec<(Option<Term>, Option<Recursor>)>,
    },
}

impl Effect {
    // Only called immediately after Kernel::declaration succeeded. No probe
    // can ever reach this path. Take ordinary effects from the admitted maps.
    fn capture(kernel: &Kernel, header: &Header<'_>, core: &Submission<'_>) -> Self {
        match &header.kind {
            Declaration::Signature(n) => {
                Self::Signature(n.to_string(), kernel.env.signatures[*n].clone())
            }
            Declaration::Def(n) => Self::Definition(
                n.to_string(),
                kernel.env.globals[*n].clone(),
                kernel.env.defs[*n].clone(),
            ),
            Declaration::Data(n, parameters, ctors) => Self::Data {
                name: n.to_string(),
                parameters: *parameters,
                ty: core.types[n.as_str()].clone(),
                branches: ctors
                    .iter()
                    .map(|c| (c.to_string(), core.types[c.as_str()].clone()))
                    .collect(),
                eliminators: Elimination::ALL
                    .into_iter()
                    .map(|kind| {
                        let name = kind.name(n);
                        (
                            core.types.get(name.as_str()).copied().cloned(),
                            core.recursors.get(&name).cloned(),
                        )
                    })
                    .collect(),
            },
        }
    }
}

// Module names only narrow eligibility. Cross-module observations always
// use full, exact names, even for malformed or adversarial partitions.
fn module<'a>(header: &'a Header<'_>) -> &'a str {
    let (Declaration::Def(n) | Declaration::Signature(n) | Declaration::Data(n, ..)) = &header.kind;
    n.rsplit_once('.').map_or("", |(ns, _)| ns)
}

// Include the previous contents of every possible write. This covers the
// direct absence/signature tests, repeated data declarations, and omitted
// private eliminators. Conservatively version all maps at a name together.
fn writes(header: &Header<'_>, mut visit: impl FnMut(&str)) {
    match &header.kind {
        Declaration::Signature(n) | Declaration::Def(n) => visit(n),
        Declaration::Data(n, _, ctors) => {
            visit(n);
            for ctor in ctors {
                visit(ctor);
            }
            for kind in Elimination::ALL {
                visit(&kind.name(n));
            }
        }
    }
}

pub(super) struct Trial<'a> {
    prior: Option<&'a History>,
    prior_base: Id,
    seed_max: Id,
    base: Id,
    remaining: usize,
    next: History,
    blocked: BTreeSet<String>,
    writers: BTreeMap<String, Version>,
    reused: usize,
}

impl Trial<'_> {
    // Called after preflight and reserve, never from a compiler-supplied
    // count. Outside the bounded range run every remaining judgment.
    pub(super) fn begin(&mut self, base: Id) {
        self.base = base;
        if base < self.seed_max || base > Id::MAX / 2 {
            self.remaining = 0;
        }
    }

    fn matching(&self, header: &Header<'_>, before: Id) -> Option<Arc<Admission>> {
        let ns = module(header);
        if self.blocked.contains(ns) || (ns.is_empty() && self.prior_base != self.base) {
            return None;
        }
        let index = self.next.get(ns).map_or(0, Vec::len);
        let old = self.prior?.get(ns)?.get(index)?;
        // Do not mix relative and absolute hits. Equal absolute cursors
        // can hide a different position of an earlier generated fold.
        if old.before != before.checked_sub(self.base)?
            || self.base.checked_add(old.after)? > Id::MAX / 2
        {
            return None;
        }
        for (name, then) in &old.reads {
            match (then, self.writers.get(name)) {
                (None, None) => (), // The same fixed seed (possibly absent).
                (Some(a), Some(b)) if Arc::ptr_eq(a, b) => (),
                _ => return None,
            }
        }
        Some(Arc::clone(old))
    }

    fn append(&mut self, header: &Header<'_>, record: Arc<Admission>) {
        writes(header, |name| {
            self.writers
                .insert(name.into(), Arc::clone(&record.version));
        });
        self.next
            .entry(module(header).into())
            .or_default()
            .push(record);
        self.remaining -= 1;
    }

    pub(super) fn recording(&self) -> Option<Recording> {
        (self.remaining > 0).then(Recording::start)
    }

    /// Structural equality, including binder IDs, annotations and proof terms.
    /// No source hash, equality conversion or elaborator match is sufficient.
    pub(super) fn restore(
        &mut self,
        kernel: &mut Kernel,
        header: &Header<'_>,
        core: &Submission<'_>,
    ) -> bool {
        if self.remaining == 0 {
            return false;
        }
        if matches!(&header.kind, Declaration::Def(n) | Declaration::Signature(n) if *n == "main") {
            self.remaining = 0;
            return false;
        }
        let Some(record) = self.matching(header, kernel.env.fresh.get()) else {
            return false;
        };
        match (&record.effect, &header.kind) {
            (Effect::Signature(name, ty), Declaration::Signature(n))
                if name == *n && core.signatures.get(name) == Some(ty) =>
            {
                kernel.env.signatures.insert(name.clone(), ty.clone());
            }
            (Effect::Definition(name, ty, body), Declaration::Def(n))
                if name == *n
                    && name != "main"
                    && core.types.get(name.as_str()) == Some(&ty)
                    && core.defs.get(name) == Some(body) =>
            {
                kernel.env.globals.insert(name.clone(), ty.clone());
                kernel.env.defs.insert(name.clone(), body.clone());
                kernel.env.order.push(name.clone());
            }
            _ => return false,
        }
        // matching checked this sum. No old private ID enters this run.
        kernel.env.fresh.set(self.base + record.after);
        self.append(header, record);
        self.reused += 1;
        true
    }

    pub(super) fn record(
        &mut self,
        kernel: &Kernel,
        header: &Header<'_>,
        core: &Submission<'_>,
        before: Id,
        recording: Recording,
    ) {
        let mut reads = recording.finish();
        if kernel.env.fresh.get() > Id::MAX / 2
            || !kernel.locals.is_empty()
            || !kernel.env.let_values.is_empty()
            || !kernel.env.text_lists.borrow().is_empty()
        {
            self.remaining = 0;
            return;
        }
        let after = kernel.env.fresh.get() - self.base;
        let effect = Effect::capture(kernel, header, core);
        // Only data can have identical inputs and still require fresh replay.
        // Keep its token only if replay saw exactly the same observations.
        writes(header, |name| {
            reads.insert(name.into());
        });
        if matches!(effect, Effect::Data { .. })
            && let Some(old) = self.matching(header, before)
            && old.after == after
            && old.effect == effect
            && old.reads.iter().map(|(k, _)| k).eq(&reads)
        {
            self.append(header, old);
            return;
        }
        self.blocked.insert(module(header).into());
        let reads = reads
            .into_iter()
            .map(|k| {
                let writer = self.writers.get(&k).cloned();
                (k, writer)
            })
            .collect();
        self.append(
            header,
            Arc::new(Admission {
                version: Arc::new(()),
                reads,
                before: before - self.base,
                after,
                effect,
            }),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failed_validation_does_not_publish_admissions() {
        let name = "Lib.value".to_owned();
        let ty = c("Nat");
        let core = Submission {
            headers: vec![Header {
                name_span: 0..1,
                kind: Declaration::Def(&name),
            }],
            keys: &[],
            stores: &Stores::new(),
            types: BTreeMap::from([(name.as_str(), &ty)]),
            signatures: &BTreeMap::new(),
            defs: &BTreeMap::from([(name.clone(), Nat(1u8.into()))]),
            recursors: &BTreeMap::new(),
            entry: None,
        };
        let mut state = State::default();
        let seed = |s: &State| {
            Kernel::new(
                s,
                BTreeMap::from([("Type".into(), c("#Kind")), ("Nat".into(), c("Type"))]),
            )
        };
        let mut good = ReplaySession::new(seed(&state));
        good.validate(&core, 1).unwrap();
        good.recheck(&core, 1).unwrap();
        assert_eq!(good.reused_headers(), 1);
        state.defs.insert("broken".into(), Meta(1));
        let mut bad = ReplaySession::new(seed(&state));
        assert_eq!(
            bad.validate(&core, 1).unwrap_err().message,
            "residual elaboration term"
        );
        assert!(bad.prior.is_empty());
        assert_eq!(bad.reused_headers(), 0);
    }

    #[test]
    fn recording_observes_missing_bindings_and_discards_interrupted_scopes() {
        let env = Kernel::new(&State::default(), BTreeMap::new()).env;
        {
            let _abandoned = Recording::start();
            assert!(env.global_type("Earlier.fail").is_none());
        }
        let trace = Recording::start();
        assert!(env.global_type("T.missing").is_none());
        assert!(env.lookup_constructor("C.missing").is_none());
        assert!(env.lookup_recursor("R.missing").is_none());
        assert!(env.lookup_body("D.missing").is_none());
        env.nf(&c("Body.inert"));
        env.nf(&call("Family.inert", [c("Type")]));
        let seen = trace.finish();
        for key in [
            "T.missing",
            "C.missing",
            "R.missing",
            "D.missing",
            "Body.inert",
            "Family.inert",
        ] {
            assert!(seen.contains(key), "unobserved miss: {key}");
        }
        assert!(!seen.contains("Earlier.fail"));
    }
}
