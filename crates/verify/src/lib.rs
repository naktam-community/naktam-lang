//! Bidirectional elaboration followed by core rechecking. Only after both passes
//! succeed can we mint the capability consumed by the evaluator and Nix backends.
mod arithmetic;
#[cfg(test)]
mod audit;
mod bodies;
use bodies::Bodies;
mod contracts;
mod defaults;
mod diagnostics;
mod dictionary;
mod evidence;
#[cfg(test)]
mod global_reads;
mod host;
mod indices;
mod inductive;
mod infer;
mod info_rows;
pub use info_rows::InfoRows;
use naktam_kernel::{
    Eliminate, Kernel, Normalize, ORDER, ReplaySession, SPECIAL, State, Submission, interface,
    special,
};
pub use naktam_kernel::{Elimination, HostOp, Recursor};
#[cfg(test)]
mod kernel;
mod lower;
mod modules;
mod normalize;
mod proof;
mod records;
mod session;
mod submit;
pub use session::CheckSession;

use Term::*;
pub use diagnostics::diagnostics;
pub use dictionary::{Dictionary, DictionaryScope, Resolution, ResolutionSite};
use naktam_core::{
    Diagnostic, Expr, ExprKind as E, Item, ItemKind, Mode, Pattern, Program, Span, Stores,
    compact::ListOp,
    spine,
    term::{Code, Id, Term, arrow, c, call},
    timings,
};
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    sync::LazyLock,
};

type Result<T> = std::result::Result<T, Diagnostic>;
type Judgment = (Term, Term); // value, type

// One declaration stream, even when a test resumes it in fragments. Input
// shapes are shared, and a failed signature suppresses its body across cuts.
struct Batch<'a> {
    program: &'a Program,
    inputs: Term,
    failed: BTreeSet<String>,
}

impl<'a> Batch<'a> {
    fn new(program: &'a Program) -> Self {
        let inputs = if program.stores.is_empty() {
            call(
                "Packages",
                [List(program.keys.iter().cloned().map(Text).collect())],
            )
        } else {
            naktam_kernel::inputs(&program.keys, &program.stores)
        };
        Self {
            program,
            inputs,
            failed: BTreeSet::new(),
        }
    }
}

// Aliases of checked prelude bindings, not additional kernel declarations.
const PRELUDE_ALIASES: &[(&str, &str)] = &[
    ("_+_", "+"),
    ("_-_", "-"),
    ("_*_", "*"),
    ("_/_", "divide"),
    ("_<_", "<"),
    ("_<=_", "<="),
    ("_>_", ">"),
    ("_>=_", ">="),
];
const EQUALITIES: &[&str] = &["_===_", "_==_", "_!=_"];

fn bundled(source: &str) -> anyhow::Result<Program> {
    let mut file = naktam_syntax::parse(source)?;
    naktam_elab::resolve::Resolver::new(0, identity_bindings(), BTreeMap::new())
        .items(&mut file)?;
    Ok(naktam_elab::elaborate(&file, vec![])?)
}

#[cfg(test)]
fn linked_fixture(source: &str) -> Program {
    let mut p = bundled(source).unwrap();
    for item in &mut p.items {
        if let ItemKind::Def(n, body) = &mut item.kind
            && n == "main"
        {
            *body = E::Lambda(
                Mode::Explicit,
                naktam_syntax::LambdaBinder::Name("#inputs".into()),
                None,
                Box::new(body.clone()),
            )
            .into();
        }
    }
    p
}

// Forward wrappers precede the proof of symmetry. The private inverse
// wrappers depend on that theorem, so they are checked in a later batch.
fn foundation(source: &str, namespace: Option<&str>) -> anyhow::Result<Program> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut file = naktam_syntax::parse(source)?;
    let mut names = declarations(&file, namespace);
    names.extend(identity_bindings());
    names.insert("subst".into(), "#subst".into());
    Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
    Ok(naktam_elab::elaborate(&file, vec![])?)
}
static EQUALITY: LazyLock<Program> = LazyLock::new(|| {
    foundation(include_str!("equality.nk"), None).expect("bundled equality wrappers")
});
static LIST_PREFIX: LazyLock<Program> = LazyLock::new(|| {
    foundation(include_str!("list-prefix.nk"), Some("#list")).expect("bundled list prefixes")
});
static PULL: LazyLock<Program> = LazyLock::new(|| {
    foundation(include_str!("pull.nk"), Some("#index")).expect("bundled inverse wrappers")
});

// Only embedded declarations can name the identity family or its indices.
static IDENTITY_KIND: LazyLock<Program> = LazyLock::new(|| {
    foundation(include_str!("identity.nk"), Some("#identity")).expect("identity kind")
});
fn identity_bindings() -> BTreeMap<String, String> {
    ["Kind", "Artifact", "Producer", "Handle"]
        .into_iter()
        .map(|name| (name.into(), format!("#identity.{name}")))
        .collect()
}

// Sorts are not first-class universe parameters. Link the same ordinary
// declarations at each supported sort, then check every instance in full.
fn library() -> anyhow::Result<Program> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut prelude = naktam_syntax::parse(include_str!("prelude.nk"))?;
    let mut names = BTreeMap::from([("quotient".into(), naktam_core::compact::QUOTIENT.into())]);
    names.insert("nonzero".into(), "#order.nonzero".into());
    names.extend(identity_bindings());
    Resolver::new(0, names, BTreeMap::new()).items(&mut prelude)?;
    let mut index = naktam_syntax::parse(include_str!("index.nk"))?;
    let mut names = declarations(&index, Some("#index"));
    names.insert(
        "successorPositive".into(),
        "#order.successorPositive".into(),
    );
    names.insert("nonzero".into(), "#order.nonzero".into());
    Resolver::new(0, names, BTreeMap::new()).items(&mut index)?;
    prelude.items.extend(index.items);
    let mut history = naktam_syntax::parse(include_str!("history.nk"))?;
    Resolver::new(0, declarations(&history, Some("#history")), BTreeMap::new())
        .items(&mut history)?;
    prelude.items.extend(history.items);
    let pairs = naktam_syntax::parse(include_str!("pairs.nk"))?;
    let certify = naktam_syntax::parse(include_str!("certify.nk"))?;
    for domain in ["Type", "Prop"] {
        for range in ["Type", "Prop"] {
            let mut file = pairs.clone();
            if range == "Prop" {
                file.items.extend(certify.items.clone());
            }
            let namespace = format!("#sort.{domain}.{range}");
            let mut names = declarations(&file, Some(&namespace));
            names.insert("Domain".into(), domain.into());
            names.insert("Range".into(), range.into());
            Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
            prelude.items.extend(file.items);
        }
    }
    prelude.items.extend(host::BUILD.policy.items.clone());
    Ok(naktam_elab::elaborate(&prelude, vec![])?)
}

static LIBRARY: LazyLock<Program> = LazyLock::new(|| library().expect("bundled prelude"));
fn comparison_file(source: &str) -> anyhow::Result<naktam_syntax::File> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut file = naktam_syntax::parse(source)?;
    Resolver::new(0, declarations(&file, Some("#cmp")), BTreeMap::new()).items(&mut file)?;
    Ok(file)
}
// Don't elaborate and recheck the bundled library on every editor change.
// Each pass still gets its own fresh-ID counter and isolated solver state.
thread_local! {
    static PRELUDE: Checker = timings::suspend(|| {
        let mut base = Checker::default();
        base.prelude();
        base
    });
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Info {
    pub span: Span,
    pub ty: String,
    pub definition: Option<Span>,
    pub suggestions: Vec<String>,
    pub resolution: bool,
    pub fields: Vec<String>,
}
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Analysis {
    pub errors: Vec<Diagnostic>,
    pub info: InfoRows,
    pub types: BTreeMap<String, String>,
    /// Absent configuration fields at a partial literal, even before the
    /// user has supplied all required fields. Kept separate from hole fixes.
    pub configurations: Vec<(Span, BTreeMap<String, String>)>,
    pub resolutions: Vec<ResolutionSite>,
}
#[derive(Default, Clone, Copy)]
pub struct VerifyOptions {
    pub verbose: bool,
    /// Retain successful dictionary searches for inspection, not execution.
    pub explain: bool,
}
#[derive(Debug)]
pub struct Verified {
    program: Program,
    core: naktam_kernel::Executable,
    pub types: BTreeMap<String, String>,
    pub resolutions: Vec<ResolutionSite>,
}
impl Verified {
    /// Source for inspection only; not consulted by execution or lowering.
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn recursors(&self) -> &BTreeMap<String, Recursor> {
        &self.core.recursors
    }
    pub fn entry(&self) -> Option<&Code> {
        self.core.entry.as_ref()
    }
    /// Result type after the kernel checked the entry application, if any.
    pub fn entry_type(&self) -> Option<&Code> {
        self.core.entry_type.as_ref()
    }
    pub fn definitions(&self) -> &BTreeMap<String, Code> {
        &self.core.definitions
    }
    /// Normalized signatures from successful kernel replay.
    pub fn definition_types(&self) -> &BTreeMap<String, Code> {
        &self.core.definition_types
    }
    /// Input names in the exact order used to check the entry application.
    pub fn input_keys(&self) -> &[String] {
        &self.core.keys
    }
    pub fn stores(&self) -> &Stores {
        &self.core.stores
    }
    /// Bind checked bodies in replay order, including the admitted libraries.
    pub fn ordered_definitions(&self) -> impl Iterator<Item = (&str, &Code)> {
        self.core
            .order
            .iter()
            .map(|name| (name.as_str(), &self.core.definitions[name]))
    }
    /// Only bootstrap operations with checked layouts and exhaustive equations.
    pub fn integer_operation(&self, name: &str) -> Option<naktam_core::compact::Integer> {
        self.core.integers.get(name).copied()
    }
    /// Replay authorized both the list worker and its length specialization.
    pub fn compact_pairs(&self) -> bool {
        !self.core.list_operations.is_empty()
    }
    pub fn list_operation(&self, name: &str) -> Option<ListOp> {
        self.core.list_operations.get(name).copied()
    }
    /// Number of erased arguments before a checked equality wrapper's payload.
    pub fn erased_prefix(&self, name: &str) -> Option<usize> {
        self.core.erased_prefixes.get(name).copied()
    }
    pub fn layouts(&self) -> &BTreeMap<String, Vec<bool>> {
        &self.core.layouts
    }
    /// Explicit positions of all assumed telescopes, including type-only
    /// signatures. Not used for user code, whose implicits can be relevant.
    pub fn host_layouts(&self) -> &BTreeMap<String, Vec<bool>> {
        &self.core.host_layouts
    }
    pub fn host_bindings(&self) -> impl Iterator<Item = (&'static str, HostOp, &[bool])> {
        self.core.host_bindings()
    }
}
// Erased theorem application and local evidence are different authorities.
// In particular, an opaque host signature is never a checked theorem.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Ordinary,
    Hypothesis,
    Theorem,
    Predicate,
    Primitive,
}

#[derive(Clone)]
struct Binding {
    name: String,
    ty: Term,
    value: Term,
    span: Option<Span>,
    role: Role,
}
#[derive(Clone, Default)]
struct Hints {
    equality_bodies: BTreeMap<String, Term>,
    introductions: BTreeMap<String, Vec<proof::Rule>>,
    adapters: BTreeMap<BTreeSet<String>, host::Adapter>,
    comparators: BTreeMap<(String, usize), String>,
}
#[cfg(not(test))]
type Globals = BTreeMap<String, Binding>;
#[cfg(test)]
type Globals = global_reads::Globals;

#[cfg(test)]
thread_local! {
    static SIGNATURE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Default)]
struct Checker {
    // Only sessions record the fresh counter and cache boundary per header.
    header_marks: Option<Vec<(Id, usize)>>,
    list_origins: [BTreeMap<String, usize>; 2],
    editor_marks: Vec<(usize, usize)>,
    // First matching rows in this report only, for unlinking restored ranges.
    signature_rows: Vec<usize>,
    state: State,
    globals: Globals,
    locals: Vec<Binding>,
    input_fields: BTreeMap<String, Judgment>,
    // Preserve local predicate arities for match lowering after judge pops
    // the lexical context, including unannotated block bindings.
    local_predicates: BTreeMap<Id, usize>,
    simplified_text_lists: RefCell<BTreeMap<String, Term>>,
    solutions: normalize::Solutions,
    small: BTreeSet<Id>,
    collect_info: bool,
    verbose_diagnostics: bool,
    implicit_origins: BTreeMap<Id, (String, Term)>,
    deferred_info: Vec<(usize, Term)>,
    pending: Vec<evidence::Obligation>,
    dictionaries: dictionary::Scope,
    constructors_inferred: BTreeSet<Id>,
    predicate_metas: BTreeSet<Id>,
    comparison_binders: Vec<Id>,
    proof_terms: BTreeMap<Id, Term>,
    hints: Hints,
    scopes: BTreeMap<Id, Id>,
    proof_signatures: BTreeSet<String>,
    report: Analysis,
    builtin: bool,
    arithmetic_laws: Vec<arithmetic::Law>,
}
impl std::ops::Deref for Checker {
    type Target = State;
    fn deref(&self) -> &State {
        &self.state
    }
}
impl std::ops::DerefMut for Checker {
    fn deref_mut(&mut self) -> &mut State {
        &mut self.state
    }
}
impl Checker {
    fn meta(&mut self) -> Term {
        Meta(self.id())
    }
    fn implicit(&mut self, ty: &Term) -> Term {
        let id = self.id();
        if dictionary::unary(ty) {
            self.constructors_inferred.insert(id);
        }
        let ty = self.nf(ty);
        if matches!(&ty, Pi(Mode::Explicit, _, _, _, range) if **range == c("Prop")) {
            self.predicate_metas.insert(id);
        }
        if ty == c("Type") {
            self.small.insert(id);
        }
        Meta(id)
    }
    fn find(&self, n: &str) -> Option<&Binding> {
        if let Some(local) = self.locals.iter().rev().find(|b| b.name == n) {
            return Some(local);
        }
        let n = n.strip_prefix("#prelude.").unwrap_or(n);
        self.globals.get(n).or_else(|| {
            let (_, target) = PRELUDE_ALIASES.iter().find(|(alias, _)| *alias == n)?;
            self.globals.get(*target)
        })
    }
    fn global(&mut self, n: &str, ty: Term, span: Option<Span>) {
        self.install(n, ty, span, Role::Ordinary);
    }
    fn install(&mut self, n: &str, ty: Term, span: Option<Span>, role: Role) {
        if !self.builtin && !n.starts_with("#family.") && !n.starts_with("#familyTable.") {
            self.report.types.insert(
                naktam_core::surface_name(n).into(),
                self.dictionaries.display(&ty),
            );
            if let Some(s) = &span {
                self.record(s.clone(), &ty, span.clone());
            }
        }
        self.globals.insert(
            n.into(),
            Binding {
                name: n.into(),
                ty,
                value: c(n),
                span,
                role,
            },
        );
    }
    // A fully applied predicate yields Prop. Inspect only the checked
    // signature: a partial application, or a function returning Type,
    // cannot justify erasing a local as a proof.
    fn predicate(&self, ty: &Term) -> bool {
        let (name, args) = ty.named();
        if name == "=" {
            return args.len() == 3;
        }
        let Some(binding) = self.globals.get(name) else {
            return false;
        };
        let mut result = &binding.ty;
        for _ in args {
            let Pi(_, _, _, _, body) = result else {
                return false;
            };
            result = body;
        }
        matches!(result, Const(sort) if sort == "Prop")
    }
    fn bind(&mut self, n: &str, ty: Term, value: Term, span: Option<Span>, evidence: bool) {
        if n == "_===_" {
            self.report.errors.push(Diagnostic::new(
                span,
                "cannot replace logical equality `_===_`",
            ));
            return;
        }
        if !n.is_empty()
            && !self.builtin
            && let Some(s) = &span
        {
            self.record(s.clone(), &ty, span.clone());
        }
        if let Local(id, _) = &value
            && let Some(arity) = lower::predicate_arity(&ty)
        {
            self.local_predicates.insert(*id, arity);
        }
        let role = if evidence || self.predicate(&self.nf(&ty)) {
            Role::Hypothesis
        } else {
            Role::Ordinary
        };
        let binding = Binding {
            name: n.into(),
            ty,
            value,
            span,
            role,
        };
        self.dictionaries.push(self.locals.len(), &binding);
        self.locals.push(binding);
    }
    fn truncate_locals(&mut self, mark: usize) {
        self.dictionaries.truncate(mark);
        self.locals.truncate(mark);
    }
    fn record(&mut self, span: Span, ty: &Term, definition: Option<Span>) {
        // Only editor analysis consumes hover text and completion fields.
        // Verification still records public types and all diagnostics.
        if !self.collect_info {
            return;
        }
        let ty = self.zonk(ty);
        if ty.metas() {
            self.deferred_info
                .push((self.report.info.len(), ty.clone()))
        }
        // Keep the alias on hover, but expose its fields for completion.
        let head = ty.named().0;
        let shape = (Bodies::new(self).contains(head)
            || matches!(head, "KnownMap" | records::GADT_ROW))
        .then(|| self.nf(&ty));
        let family;
        let shape = if matches!(ty, Pi(..)) && dictionary::key(&ty).is_some() {
            family = self.nf(&inductive::peel(ty.clone()).1);
            &family
        } else {
            shape.as_ref().unwrap_or(&ty)
        };
        let labels = |xs: &[Term]| {
            xs.iter()
                .filter_map(|x| match x {
                    Text(s) => Some(s.clone()),
                    _ => None,
                })
                .collect()
        };
        let fields = match shape.named() {
            ("KnownMap", [_, List(xs)]) => labels(xs),
            (records::GADT_ROW, [List(xs), _]) => labels(xs),
            _ if shape.is_producer() => vec!["out".into()],
            _ if shape.is_artifact() => vec!["path".into()],
            _ => vec![],
        };
        self.report.info.push(Info {
            span,
            ty: self.dictionaries.display(&ty),
            resolution: false,
            definition,
            suggestions: vec![],
            fields,
        });
    }
    fn error(&self, e: &Expr, message: impl Into<String>) -> Diagnostic {
        Diagnostic::new(e.span.clone(), message)
    }
    // Only elaboration needs search hints. Do not pass templates or indexes
    // to the kernel, even while bootstrapping a library.
    fn prelude_context(&self) -> Self {
        Self {
            hints: self.hints.clone(),
            arithmetic_laws: self.arithmetic_laws.clone(),
            globals: self.globals.clone(),
            state: self.state.snapshot(),
            dictionaries: self.dictionaries.prelude(),
            builtin: true,
            ..Self::default()
        }
    }
    fn prelude(&mut self) {
        self.builtin = true;
        self.global("Type", c("#Kind"), None);
        self.global("Prop", c("Type"), None);
        let data = bundled(include_str!("data.nk")).expect("bundled data declarations");
        assert!(
            data.items
                .iter()
                .all(|item| matches!(item.kind, ItemKind::Data(..))),
            "data.nk must contain only data declarations"
        );
        *self = self.checked_library(&data).expect("invalid bundled data");
        self.check_host_layouts()
            .expect("incompatible host representation");
        self.arithmetic()
            .unwrap_or_else(|e| panic!("invalid natural arithmetic: {e:#}"));
        *self = self
            .checked_library(&IDENTITY_KIND)
            .expect("invalid identity kind");
        let mut primitives =
            naktam_syntax::parse(include_str!("primitives.nk")).expect("bundled signatures");
        naktam_elab::resolve::Resolver::new(0, identity_bindings(), BTreeMap::new())
            .items(&mut primitives)
            .expect("private identity names");
        self.assume(&primitives)
            .expect("invalid primitive signatures");
        self.assume(&comparison_file(include_str!("scalars.nk")).expect("scalar operations"))
            .expect("invalid scalar operations");
        *self = self
            .comparators()
            .unwrap_or_else(|e| panic!("invalid comparators: {e:#}"));
        self.order()
            .unwrap_or_else(|e| panic!("invalid order library: {e:#}"));
        *self = self
            .equality_library(&EQUALITY)
            .and_then(|checked| checked.checked_library(&LIST_PREFIX))
            .unwrap_or_else(|e| panic!("invalid proof dependencies: {e:#}"));
        self.list_proofs()
            .unwrap_or_else(|e| panic!("invalid bundled list proofs: {e:#}"));
        self.lemmas()
            .unwrap_or_else(|e| panic!("invalid bundled lemma: {e:#}"));
        *self = self
            .equality_library(&PULL)
            .and_then(|checked| checked.checked_library(&LIBRARY))
            .unwrap_or_else(|e| panic!("invalid bundled prelude: {e:#}"));
        // Optional optimization only: on a mismatch both consumers keep
        // the admitted definition. No contract declarations are installed.
        self.list_operations = self.check_pairs(contracts::PAIRS).unwrap_or_default();
        *self = self
            .checked_library(&foundation(PRODUCTS, Some("#product")).expect("product syntax"))
            .unwrap_or_else(|e| panic!("invalid checked record products: {e:#}"));
        self.assume(
            &naktam_syntax::parse(include_str!("product-host.nk")).expect("product signatures"),
        )
        .expect("invalid product operations");
        self.assume(&host::BUILD.operations)
            .expect("invalid build operations");
        self.build_adapters(&host::BUILD.adapters)
            .unwrap_or_else(|e| panic!("invalid build adapters: {e:#}"));
        *self = self
            .checked_library(&records::MAPS.policy)
            .unwrap_or_else(|e| panic!("invalid map policy: {e:#}"));
        self.assume(&records::MAPS.operations)
            .expect("invalid map operations");
        interface::validate(&self.host_layouts).expect("invalid primitive interface");
        *self = self
            .checked_library(&records::MAPS.reads)
            .unwrap_or_else(|e| panic!("invalid map reads: {e:#}"));
        self.offset_lemmas()
            .unwrap_or_else(|e| panic!("invalid index lemma: {e:#}"));
        // Dictionary bodies use the same products as source modules, even
        // though their declarations belong to the checked prelude.
        let monad = bundled(include_str!("monad.nk")).expect("monad syntax");
        let workers =
            foundation(include_str!("worker.nk"), Some("#worker")).expect("worker syntax");
        *self = self
            .checked_library(&monad)
            .and_then(|checked| checked.checked_library(&workers))
            .unwrap_or_else(|e| panic!("invalid checked computation library: {e:#}"));
        self.builtin = false;
    }
    fn assume(&mut self, signatures: &naktam_syntax::File) -> anyhow::Result<()> {
        use anyhow::Context;
        // Signatures may refer to previous declarations in this batch.
        // Stage them together: a late error must not leak any assumptions.
        let mut staged = self.prelude_context();
        let mut kernel = self.kernel();
        for item in &signatures.items {
            let ItemKind::Signature(n, t) = &item.kind else {
                anyhow::bail!("expected a primitive signature");
            };
            let ty = staged
                .form(t)
                .with_context(|| format!("invalid built-in {n}"))?;
            kernel.host(n, &ty)?;
            staged.install(n, ty, None, Role::Primitive);
        }
        self.host_layouts = kernel.host_layouts();
        self.fresh.set(staged.fresh.get());
        self.globals = staged.globals;
        Ok(())
    }
    // Literal storage, iterative elimination, comparison and optional hashes
    // assume these constructors. Check this interface once at bootstrap.
    fn check_host_layouts(&self) -> anyhow::Result<()> {
        use naktam_core::compact::*;
        for (family, ctors) in [
            ("Nat", [ZERO, SUCC]),
            ("List", [NIL, CONS]),
            ("Bool", ["True", "False"]),
            ("Maybe", ["Nothing", "Just"]),
        ] {
            anyhow::ensure!(
                self.families.get(family).is_some_and(|cs| cs == &ctors),
                "invalid {family} layout"
            );
        }
        self.check_layouts(
            &naktam_syntax::parse(include_str!("literal-layouts.nk"))?,
            &[ZERO, SUCC, NIL, CONS, "True", "False", "Nothing", "Just"],
        )
    }

    // An ABI contract describes existing declarations. It cannot introduce
    // a global, even temporarily, or silently skip an expected operation.
    fn check_layouts(&self, file: &naktam_syntax::File, names: &[&str]) -> anyhow::Result<()> {
        let mut context = self.prelude_context();
        let mut remaining: BTreeSet<_> = names.iter().copied().collect();
        for item in &file.items {
            let ItemKind::Signature(name, expr) = &item.kind else {
                anyhow::bail!("expected a layout signature");
            };
            let ty = context.form(expr)?;
            anyhow::ensure!(
                remaining.remove(name.as_str())
                    && self
                        .globals
                        .get(name)
                        .is_some_and(|b| context.defeq(&b.ty, &ty)),
                "invalid `{name}` layout"
            );
        }
        anyhow::ensure!(remaining.is_empty(), "missing layouts: {remaining:?}");
        Ok(())
    }
    fn propose_library(&self, p: &Program) -> anyhow::Result<Self> {
        self.prelude_context().elaborated(p)
    }
    fn elaborated(mut self, p: &Program) -> anyhow::Result<Self> {
        self.elaborate(p);
        if !self.report.errors.is_empty() {
            return Err(diagnostics::Errors(self.report.errors).into());
        }
        Ok(self)
    }
    fn checked_library(&self, p: &Program) -> anyhow::Result<Self> {
        self.replay_library(self.propose_library(p)?, p)
    }
    fn replay_library(&self, lib: Self, p: &Program) -> anyhow::Result<Self> {
        // Keep only the replayed environment, never elaborator state or spans.
        let checked = self.kernel().recheck_library(&lib.submission(p))?;
        let mut next = Self {
            hints: self.hints.clone(),
            arithmetic_laws: self.arithmetic_laws.clone(),
            state: checked.state,
            dictionaries: lib.dictionaries.prelude(),
            builtin: true,
            ..Self::default()
        };
        for (name, ty) in checked.globals {
            let role = self.globals.get(&name).map_or(Role::Ordinary, |b| b.role);
            next.install(&name, ty, None, role);
        }
        Ok(next)
    }
    // Check the definitions while transparent, then seal them together with
    // their theorems. This keeps symbolic goals and long manifests compact.
    fn list_proofs(&mut self) -> anyhow::Result<()> {
        use naktam_elab::resolve::{Resolver, declarations};
        let mut file = naktam_syntax::parse(include_str!("list-proofs.nk"))?;
        let mut names = declarations(&file, Some("#list"));
        names.insert("prefix".into(), "#list.prefix".into());
        names.insert("blocks".into(), "#list.blocks".into());
        for name in ["All", "Member"] {
            names.remove(name);
        }
        Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
        self.seal(&naktam_elab::elaborate(&file, vec![])?)?;
        Ok(())
    }
    fn order(&mut self) -> anyhow::Result<()> {
        use naktam_elab::resolve::{Resolver, declarations};
        let mut file = naktam_syntax::parse(include_str!("order.nk"))?;
        let mut names = declarations(&file, Some("#order"));
        names.insert("subtractSelf".into(), "#law.subtractSelf".into());
        names.insert("subtractZero".into(), "#law.subtractZero".into());
        names.insert("subst".into(), "#subst".into());
        for (name, op) in ORDER {
            names.insert(name.into(), op.into());
        }
        Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
        self.seal(&naktam_elab::elaborate(&file, vec![])?)?;
        let binary = arrow(c("Nat"), arrow(c("Nat"), c("Prop")));
        for (_, op) in ORDER {
            anyhow::ensure!(
                self.defeq(&self.globals[op].ty, &binary),
                "invalid {op} interface"
            );
        }
        Ok(())
    }
    fn sealed_batch(&self, p: &Program) -> anyhow::Result<naktam_kernel::SealedBatch> {
        let lib = self.propose_library(p)?;
        self.kernel().recheck_sealed(&lib.submission(p))
    }
    fn seal(&mut self, p: &Program) -> anyhow::Result<BTreeMap<String, Term>> {
        let batch = self.sealed_batch(p)?;
        self.fresh.set(batch.fresh);
        let mut templates = BTreeMap::new();
        for naktam_kernel::Sealed {
            name,
            ty,
            body,
            theorem,
        } in batch.exports
        {
            let role = if theorem {
                Role::Theorem
            } else {
                Role::Predicate
            };
            self.install(&name, ty.clone(), None, role);
            if theorem {
                self.index_introduction(&name, &ty);
            }
            templates.insert(name, body);
        }
        Ok(templates)
    }
    fn validate(
        p: &Program,
        collect_info: bool,
        options: VerifyOptions,
        session: Option<&mut CheckSession>,
    ) -> (Analysis, Option<()>) {
        Self::run_with(
            p,
            collect_info,
            options,
            session,
            Kernel::validate,
            ReplaySession::validate,
        )
    }
    fn run_with<T>(
        p: &Program,
        collect_info: bool,
        options: VerifyOptions,
        mut session: Option<&mut CheckSession>,
        fresh: fn(Kernel, &Submission<'_>) -> Result<T>,
        resume: fn(&mut ReplaySession, &Submission<'_>, usize) -> Result<T>,
    ) -> (Analysis, Option<T>) {
        // Traces include unsuccessful candidates and require a complete run.
        if options.explain
            && let Some(old) = session.take()
        {
            old.reset_reuse();
        }
        let (mut s, kernel) = {
            let _time = timings::phase("prelude");
            PRELUDE.with(|base| (base.prelude_context(), base.kernel()))
        };
        s.builtin = false;
        s.collect_info = collect_info;
        s.verbose_diagnostics = options.verbose;
        s.dictionaries.traced_declaration = options.explain.then(String::new);
        let elaboration = timings::phase(timings::ELABORATE);
        if let Some(session) = session.as_deref_mut() {
            session.elaborate(&mut s, p);
        } else if collect_info || options.explain || p.dictionary_imports.is_empty() {
            s.elaborate(p);
        } else {
            s.elaborate_modules(p, naktam_core::parallel::width());
        }
        drop(elaboration);
        if s.report.errors.is_empty() {
            let submission = {
                let _time = timings::phase("submission");
                s.submission(p)
            };
            let replay = match session.as_deref_mut() {
                Some(session) => session.recheck(kernel, p, &submission, resume),
                None => fresh(kernel, &submission),
            };
            match replay {
                Ok(core) => {
                    let report = std::mem::take(&mut s.report);
                    if let Some(session) = session {
                        session.save(p, s, &report);
                    }
                    return (report, Some(core));
                }
                Err(d) => s.report.errors.push(d),
            }
        }
        if !options.verbose {
            for error in &mut s.report.errors {
                error.limit();
            }
        }
        (s.report, None)
    }
    fn elaborate(&mut self, p: &Program) {
        self.elaborate_range(&mut Batch::new(p), 0..p.items.len());
        self.finish_info(p);
    }
    fn elaborate_range(&mut self, batch: &mut Batch<'_>, range: std::ops::Range<usize>) {
        let p = batch.program;
        for item in &p.items[range] {
            if let ItemKind::Def(n, _) = &item.kind
                && batch.failed.contains(n)
            {
                continue;
            }
            #[cfg(test)]
            let _timer = naktam_kernel::testing::header();
            let (kind, name) = match &item.kind {
                ItemKind::Signature(n, _) => (timings::SIGNATURE, n),
                ItemKind::Def(n, _) => (timings::DEFINITION, n),
                ItemKind::Data(n, ..) => (timings::DATA, n),
            };
            let _time = timings::header(timings::ELABORATE, kind, name);
            #[cfg(test)]
            if self.header_marks.is_some() {
                self.globals.begin();
            }
            self.dictionaries.enter(item, p);
            let before = self.report.errors.len();
            let result = self.item(item, &batch.inputs, &p.keys).and_then(|()| {
                self.finish_proofs();
                self.expand_item(&item.kind)
            });
            if result.is_err() {
                // An interrupted application can leave Refl waiting for
                // arguments. Don't obscure the actual type error with metas.
                self.pending.clear();
            }
            // Evidence slots belong to this item's telescope. Only
            // the expanded terms can be used by later declarations.
            self.dictionaries.reset();
            self.constructors_inferred.clear();
            self.predicate_metas.clear();
            self.implicit_origins.clear();
            self.proof_terms.clear();
            self.locals.clear();
            self.local_predicates.clear();
            self.restore_lets(BTreeMap::new());
            #[cfg(test)]
            if self.header_marks.is_some() {
                self.globals.end();
            }
            if let Some(marks) = &mut self.header_marks {
                if self.collect_info {
                    self.editor_marks
                        .push((self.report.info.len(), self.report.configurations.len()));
                }
                let caches = [
                    self.state.text_lists.borrow(),
                    self.simplified_text_lists.borrow(),
                ];
                for (origins, cache) in self.list_origins.iter_mut().zip(&caches) {
                    // Only closed text lists are cached. Record the first
                    // header to populate each key, separately for each mode.
                    if origins.len() != cache.len() {
                        for key in cache.keys() {
                            if !origins.contains_key(key) {
                                origins.insert(key.clone(), marks.len());
                            }
                        }
                    }
                }
                marks.push((self.state.fresh.get(), caches.iter().map(|c| c.len()).sum()));
            }
            if let Err(mut d) = result {
                if d.span.is_none() {
                    d.span = Some(item.name_span.clone())
                }
                if before == self.report.errors.len() {
                    self.report.errors.push(d);
                }
                if let ItemKind::Signature(n, _) = &item.kind {
                    batch.failed.insert(n.clone());
                }
            }
        }
    }
    fn finish_info(&mut self, p: &Program) {
        for (span, name) in &p.export_refs {
            if let Some(binding) = self.find(name).cloned() {
                self.record(span.clone(), &binding.ty, binding.span);
            }
        }
        for (index, ty) in std::mem::take(&mut self.deferred_info) {
            self.report.info[index].ty = self.dictionaries.display(&self.zonk(&ty));
        }
        if self.report.info.is_empty() {
            return;
        }
        // A missing binding leaves an earlier link intact; a binding with
        // no span clears it. Preserve declaration order for shared spans.
        let mut links = std::collections::HashMap::new();
        for item in &p.items {
            if let ItemKind::Signature(n, _) = &item.kind {
                let link = links.entry(&item.name_span).or_insert(None);
                if let Some(binding) = self.globals.get(n) {
                    *link = Some(&binding.span);
                }
            }
        }
        let prefix = self.editor_marks.last().map_or(0, |m| m.0);
        for (index, row) in self.report.info.iter_mut().enumerate() {
            if links.is_empty() {
                break;
            }
            #[cfg(test)]
            SIGNATURE_VISITS.set(SIGNATURE_VISITS.get() + 1);
            // As with the original linear search, only the first row wins.
            if let Some(link) = links.remove(&row.span) {
                if let Some(span) = link {
                    row.definition = span.clone();
                }
                if index < prefix {
                    self.signature_rows.push(index);
                }
            }
        }
    }
    fn item(&mut self, item: &Item, inputs: &Term, keys: &[String]) -> Result<()> {
        let span = Some(item.name_span.clone());
        let bad = |msg: String| Diagnostic::new(span.clone(), msg);
        let reserved = |n: &str| n == "_===_" || n.ends_with("._===_");
        if match &item.kind {
            ItemKind::Signature(n, _) | ItemKind::Def(n, _) => reserved(n),
            ItemKind::Data(n, _, cs) => reserved(n) || cs.iter().any(|(k, _)| reserved(k)),
        } {
            return Err(bad("cannot replace logical equality `_===_`".into()));
        }
        match &item.kind {
            ItemKind::Signature(n, e) => {
                let (ty, sort) = self.in_declaration(|s| s.formation(e))?;
                let ty = self.zonk(&ty);
                if sort == c("Prop") {
                    self.proof_signatures.insert(n.clone());
                }
                if ty.metas() {
                    return Err(self.error(e, "ambiguous signature"));
                }
                self.signatures.insert(n.clone(), ty.clone());
                self.record(item.name_span.clone(), &ty, None);
            }
            ItemKind::Data(n, params, ctors) => {
                self.inductive(n, params, ctors, &item.name_span)?
            }
            ItemKind::Def(n, e) => {
                if self.globals.contains_key(n) || special(n) {
                    return Err(bad(format!("reserved or duplicate name `{n}`")));
                }
                let mut sig = self.signatures.get(n).cloned();
                // Bring a signed name into scope at its definition, not at
                // its signature: this permits self-calls but not forward calls.
                if let Some(ty) = &sig {
                    self.global(n, ty.clone(), span.clone());
                }
                let imported = naktam_elab::imported_body(e).filter(|_| n == "main");
                let function_entry = || {
                    bad(
                        "`main` cannot be a function; use typed imports and `main = computation`"
                            .into(),
                    )
                };
                if n == "main" {
                    let mut body = imported.unwrap_or(e);
                    while let E::Block(_, result) = &body.kind {
                        body = result;
                    }
                    if matches!(body.kind, E::Lambda(..) | E::Match(_)) {
                        return Err(function_entry());
                    }
                    if imported.is_some() && sig.is_none() {
                        sig = Some(arrow(inputs.clone(), self.meta()));
                    }
                }
                let info_start = self.deferred_info.len();
                let (v, inferred) = self.in_declaration(|s| s.judge(e, sig.as_ref()))?;
                // Keep a declared signature intact for replay. Normalizing a
                // dependent result may unfold a named function to a stuck
                // case whose domain can no longer be synthesized in isolation.
                let ty = self.signatures.get(n).unwrap_or(&inferred);
                let (mut v, mut ty) = (self.zonk(&v), self.zonk(ty));
                if sig.is_none() && n != "main" && ty.metas() {
                    (v, ty) = self.generalize(e, v, ty, info_start);
                }
                if !v.scoped(0) || !ty.scoped(0) {
                    return Err(self.error(e, "a local escapes the checked definition"));
                }
                if v.metas() || ty.metas() {
                    let mut details = self.implicit_details(&[&v, &ty]);
                    if details.is_empty() {
                        details.push_str("; add a signature or local annotation");
                    }
                    let shown = self.diagnostic_term(&ty);
                    return Err(self.error(
                        e,
                        format!("ambiguous implicit argument in {n} : {shown}{details}"),
                    ));
                }
                let decreasing = v
                    .references_global(n)
                    .then(|| self.structural(n, e, &v))
                    .transpose()?;
                if let Some(lowered) = self.lower_match(n, &v, &ty, decreasing.as_ref()) {
                    v = lowered;
                } else if decreasing.is_some() {
                    // Never make an unlowered recursive body available to
                    // conversion while checking later declarations.
                    return Err(bad(format!("residual recursion in `{n}`")));
                }
                if imported.is_some() {
                    // Apply only the private import binder, never instantiate
                    // or pass a manifest to a source-level function.
                    let Pi(Mode::Explicit, _, _, a, b) = self.nf(&ty) else {
                        return Err(bad("invalid artifact import binder".into()));
                    };
                    if matches!(*b, Pi(..)) {
                        return Err(function_entry());
                    }
                    if !self.unify(&a, inputs) {
                        return Err(bad(format!("main expects {a}, provided {inputs}")));
                    }
                    let argument = if inputs.named().0 == records::GADT_ROW {
                        naktam_core::product::input_argument(keys, inputs.clone())
                            .ok_or_else(|| bad("invalid mixed input layout".into()))?
                    } else {
                        c("#inputs")
                    };
                    self.entry = Some(c(n).app(argument));
                } else if n == "main" && matches!(self.nf(&ty), Pi(..)) {
                    return Err(function_entry());
                }
                if !self.signatures.contains_key(n) {
                    self.global(n, ty, span);
                }
                self.define(n.clone(), v);
                if let Some(ty) = self.state.signatures.get(n) {
                    self.dictionaries.register(
                        &self.globals[n],
                        ty,
                        Bodies::new(&self.state),
                        self.builtin,
                    );
                }
            }
        }
        Ok(())
    }
}
const PRODUCTS: &str = concat!(include_str!("product.nk"), "\n", include_str!("layout.nk"));

// Only the private host interfaces see the layout language. In particular
// its Field constructor must not shadow Std.RecordGadt.Field.
fn product_host_bindings() -> BTreeMap<String, String> {
    naktam_elab::resolve::declarations(
        &naktam_syntax::parse(PRODUCTS).expect("product syntax"),
        Some("#product"),
    )
}

/// The bundled row library shares the private product constructors used
/// by literal elaboration. These names are not user prelude bindings.
pub fn product_bindings() -> BTreeMap<String, String> {
    naktam_elab::resolve::declarations(
        &naktam_syntax::parse(include_str!("product.nk")).expect("product syntax"),
        Some("#product"),
    )
}

/// Only actual globals can be re-exported by reference, not special forms.
pub fn is_prelude_global(name: &str) -> bool {
    EQUALITIES.contains(&name) || PRELUDE.with(|p| p.find(name).is_some())
}

/// Completion names come from the same checked prelude as verification.
pub fn prelude_names() -> Vec<String> {
    PRELUDE.with(|p| {
        p.globals
            .keys()
            .filter(|n| n.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'))
            .cloned()
            .chain(PRELUDE_ALIASES.iter().map(|(n, _)| n.to_string()))
            .chain(EQUALITIES.iter().map(|n| n.to_string()))
            .chain(SPECIAL.iter().map(|s| s.to_string()))
            .collect()
    })
}

pub fn analyze(p: &Program) -> Analysis {
    Checker::validate(p, true, VerifyOptions::default(), None).0
}

/// Check all judgments and exportability, without constructing a Verified.
pub fn check_using(
    p: &Program,
    options: VerifyOptions,
    session: Option<&mut CheckSession>,
) -> anyhow::Result<()> {
    let (report, checked) = Checker::validate(p, false, options, session);
    Ok(checked.ok_or(diagnostics::Errors(report.errors))?)
}
/// Replay user declarations without recursive applications, pattern
/// judgments, certificates or theorem-directed conversion. No retry.
pub fn verify(program: Program) -> anyhow::Result<Verified> {
    verify_with_diagnostics(program, false)
}
/// The detail level affects error rendering only, never replay.
pub fn verify_with_diagnostics(program: Program, verbose: bool) -> anyhow::Result<Verified> {
    verify_with_options(
        program,
        VerifyOptions {
            verbose,
            explain: false,
        },
    )
}
pub fn verify_with_options(program: Program, options: VerifyOptions) -> anyhow::Result<Verified> {
    verify_using(program, options, None)
}

fn verify_using(
    program: Program,
    options: VerifyOptions,
    session: Option<&mut CheckSession>,
) -> anyhow::Result<Verified> {
    let (report, core) = Checker::run_with(
        &program,
        false,
        options,
        session,
        Kernel::recheck,
        ReplaySession::recheck,
    );
    Ok(Verified {
        program,
        core: core.ok_or(diagnostics::Errors(report.errors))?,
        types: report.types,
        resolutions: report.resolutions,
    })
}

/// Explicit spelling retained for callers of the original reduced API.
pub use verify as verify_reduced;
