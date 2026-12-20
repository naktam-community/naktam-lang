//! Bidirectional elaboration followed by core rechecking. Only after both passes
//! succeed can we mint the capability consumed by the evaluator and Nix backends.
mod arithmetic;
#[cfg(test)]
mod audit;
mod diagnostics;
mod evidence;
mod host;
mod indices;
mod inductive;
mod infer;
mod kernel;
mod lower;
mod normalize;
mod proof;
mod records;

use Term::*;
pub use diagnostics::diagnostics;
use naktam_core::{
    Diagnostic, Expr, ExprKind as E, Item, ItemKind, Mode, Pattern, Program, Span, spine,
    term::{Id, Term, arrow, c, call},
};
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
    sync::LazyLock,
};

type Result<T> = std::result::Result<T, Diagnostic>;
type Judgment = (Term, Term); // value, type

fn bundled(source: &str) -> anyhow::Result<Program> {
    let file = naktam_syntax::parse(source)?;
    Ok(naktam_elab::elaborate(&file, vec![])?)
}

// Transparent dependencies of the sealed proofs. Keep these definitions
// in evaluation order too: transport is used by the row library.
fn foundation() -> anyhow::Result<Program> {
    use naktam_elab::resolve::Resolver;
    let mut file = naktam_syntax::parse(include_str!("equality.nk"))?;
    file.items
        .extend(naktam_syntax::parse(include_str!("list-prefix.nk"))?.items);
    let names = BTreeMap::from([
        ("subst".into(), "#subst".into()),
        ("prefix".into(), "#list.prefix".into()),
    ]);
    Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
    Ok(naktam_elab::elaborate(&file, vec![])?)
}
static FOUNDATION: LazyLock<Program> =
    LazyLock::new(|| foundation().expect("bundled proof dependencies"));

// Sorts are not first-class universe parameters. Link the same ordinary
// declarations at each supported sort, then check every instance in full.
fn library() -> anyhow::Result<Program> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut prelude = naktam_syntax::parse(include_str!("prelude.nk"))?;
    let mut names = BTreeMap::from([("quotient".into(), naktam_core::compact::QUOTIENT.into())]);
    names.insert("nonzero".into(), "#order.nonzero".into());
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
    prelude
        .items
        .extend(comparison_file(include_str!("compare.nk"))?.items);
    prelude.items.extend(records::ROWS.library.items.clone());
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
// Only the predicate spellings are part of linking. No proof names here.
const ORDER: [(&str, &str); 4] = [
    ("Greater", ">"),
    ("Less", "<"),
    ("AtLeast", ">="),
    ("AtMost", "<="),
];

// Don't elaborate and recheck the bundled library on every editor change.
// Each pass still gets its own fresh-ID counter and isolated solver state.
thread_local! {
    static PRELUDE: Checker = {
        let mut base = Checker::default();
        base.prelude();
        base
    };
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Info {
    pub span: Span,
    pub ty: String,
    pub definition: Option<Span>,
    pub suggestions: Vec<String>,
    pub fields: Vec<String>,
}
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct Analysis {
    pub errors: Vec<Diagnostic>,
    pub info: Vec<Info>,
    pub types: BTreeMap<String, String>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Elimination {
    Fold,
    Rec,
    Induct,
    /// Private constant result Type. There is no motive argument.
    Family,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Recursor {
    pub branches: Vec<(String, Vec<usize>)>,
    pub implicit: usize,
    pub indices: usize,
    pub kind: Elimination,
}
impl Recursor {
    fn parameters(&self) -> usize {
        self.implicit - usize::from(self.kind != Elimination::Family)
    }
}
#[derive(Debug)]
pub struct Verified {
    program: Program,
    core: kernel::Executable,
    pub types: BTreeMap<String, String>,
}
impl Verified {
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn recursors(&self) -> &BTreeMap<String, Recursor> {
        &self.core.recursors
    }
    pub fn entry(&self) -> Option<&Term> {
        self.core.entry.as_ref()
    }
    /// Result type after the kernel checked the entry application, if any.
    pub fn entry_type(&self) -> Option<&Term> {
        self.core.entry_type.as_ref()
    }
    pub fn definitions(&self) -> &BTreeMap<String, Term> {
        &self.core.definitions
    }
    /// Bind checked bodies in source order, including the implicit prelude.
    pub fn ordered_definitions(&self) -> impl Iterator<Item = (&str, &Term)> {
        arithmetic::NATURALS
            .items
            .iter()
            .chain(&FOUNDATION.items)
            .chain(&LIBRARY.items)
            .chain(&host::BUILD.adapters.items)
            .chain(&self.program.items)
            .filter_map(|item| {
                if let ItemKind::Def(name, _) = &item.kind {
                    Some((name.as_str(), &self.core.definitions[name]))
                } else {
                    None
                }
            })
    }
    pub fn layouts(&self) -> &BTreeMap<String, Vec<bool>> {
        &self.core.layouts
    }
    /// Explicit argument positions of primitive operations with erased
    /// parameters. Not used for user code, whose implicits can be relevant.
    pub fn host_layouts(&self) -> &BTreeMap<String, Vec<bool>> {
        &self.core.host_layouts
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
    equality_steps: BTreeMap<String, Term>,
    introductions: BTreeMap<String, Vec<proof::Rule>>,
    adapters: BTreeMap<BTreeSet<String>, String>,
}
#[derive(Default)]
struct Checker {
    fresh: Cell<Id>,
    globals: BTreeMap<String, Binding>,
    locals: Vec<Binding>,
    defs: BTreeMap<String, Term>,
    // Per pass: the kernel never imports the elaborator's reductions.
    text_lists: RefCell<BTreeMap<String, Term>>,
    simplified_text_lists: RefCell<BTreeMap<String, Term>>,
    signatures: BTreeMap<String, Term>,
    solutions: BTreeMap<Id, Term>,
    small: BTreeSet<Id>,
    collect_info: bool,
    deferred_info: Vec<(usize, Term)>,
    pending: Vec<evidence::Obligation>,
    certificates: BTreeMap<Id, proof::Proof>,
    expand_evidence: bool,
    proof_terms: Option<BTreeMap<Id, Term>>,
    hints: Hints,
    scopes: BTreeMap<Id, Id>,
    families: BTreeMap<String, Vec<String>>,
    constructors: BTreeMap<String, Vec<inductive::Slot>>,
    host_layouts: BTreeMap<String, Vec<bool>>,
    recursors: BTreeMap<String, Recursor>,
    recursive: BTreeMap<String, usize>,
    proof_signatures: BTreeSet<String>,
    #[cfg(test)]
    keep_matches: bool,
    report: Analysis,
    entry: Option<Term>,
    let_values: BTreeMap<Id, Term>,
    builtin: bool,
    arithmetic_laws: Option<Vec<arithmetic::Law>>,
}
impl Checker {
    fn id(&self) -> Id {
        let id = self.fresh.get() + 1;
        self.fresh.set(id);
        id
    }
    fn meta(&mut self) -> Term {
        Meta(self.id())
    }
    fn implicit(&mut self, ty: &Term) -> Term {
        let id = self.id();
        if self.nf(ty) == c("Type") {
            self.small.insert(id);
        }
        Meta(id)
    }
    fn find(&self, n: &str) -> Option<&Binding> {
        self.locals
            .iter()
            .rev()
            .find(|b| b.name == n)
            .or_else(|| self.globals.get(n))
    }
    fn global(&mut self, n: &str, ty: Term, span: Option<Span>) {
        self.install(n, ty, span, Role::Ordinary);
    }
    fn install(&mut self, n: &str, ty: Term, span: Option<Span>, role: Role) {
        if !self.builtin && !n.starts_with("#family.") {
            self.report.types.insert(n.into(), ty.to_string());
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
        if !n.is_empty()
            && !self.builtin
            && let Some(s) = &span
        {
            self.record(s.clone(), &ty, span.clone());
        }
        let role = if evidence || self.predicate(&self.nf(&ty)) {
            Role::Hypothesis
        } else {
            Role::Ordinary
        };
        self.locals.push(Binding {
            name: n.into(),
            ty,
            value,
            span,
            role,
        });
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
        let shape = (self.defs.contains_key(head) || matches!(head, "Record" | "KnownMap"))
            .then(|| self.nf(&ty));
        let fields = match shape.as_ref().unwrap_or(&ty).named() {
            ("Record", [Row(fs)]) => fs.keys().cloned().collect(),
            ("KnownMap", [_, List(xs)]) => xs
                .iter()
                .filter_map(|x| {
                    if let Text(s) = x {
                        Some(s.clone())
                    } else {
                        None
                    }
                })
                .collect(),
            ("Drv", []) => vec!["out".into()],
            _ => vec![],
        };
        self.report.info.push(Info {
            span,
            ty: ty.to_string(),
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
            ..self.replay_context()
        }
    }
    fn replay_context(&self) -> Self {
        Self {
            globals: self.globals.clone(),
            defs: self.defs.clone(),
            recursive: self.recursive.clone(),
            recursors: self.recursors.clone(),
            families: self.families.clone(),
            constructors: self.constructors.clone(),
            host_layouts: self.host_layouts.clone(),
            fresh: self.fresh.clone(),
            builtin: true,
            arithmetic_laws: self.arithmetic_laws.clone(),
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
        self.assume(
            &naktam_syntax::parse(include_str!("primitives.nk")).expect("bundled signatures"),
        )
        .expect("invalid primitive signatures");
        self.assume(&records::ROWS.operations)
            .expect("invalid row operations");
        self.assume(&comparison_file(include_str!("scalars.nk")).expect("scalar operations"))
            .expect("invalid scalar operations");
        self.order()
            .unwrap_or_else(|e| panic!("invalid order library: {e:#}"));
        *self = self
            .checked_library(&FOUNDATION)
            .unwrap_or_else(|e| panic!("invalid proof dependencies: {e:#}"));
        self.list_proofs()
            .unwrap_or_else(|e| panic!("invalid bundled list proofs: {e:#}"));
        self.lemmas()
            .unwrap_or_else(|e| panic!("invalid bundled lemma: {e:#}"));
        *self = self
            .checked_library(&LIBRARY)
            .unwrap_or_else(|e| panic!("invalid bundled prelude: {e:#}"));
        self.assume(&host::BUILD.operations)
            .expect("invalid build operations");
        self.build_adapters(&host::BUILD.adapters)
            .unwrap_or_else(|e| panic!("invalid build adapters: {e:#}"));
        self.assume(&records::ROWS.maps)
            .expect("invalid map operations");
        self.offset_lemmas()
            .unwrap_or_else(|e| panic!("invalid index lemma: {e:#}"));
        self.builtin = false;
    }
    fn assume(&mut self, signatures: &naktam_syntax::File) -> anyhow::Result<()> {
        use anyhow::Context;
        let mut kernel = kernel::Kernel::new(self);
        for item in &signatures.items {
            let ItemKind::Signature(n, t) = &item.kind else {
                anyhow::bail!("expected a primitive signature");
            };
            let ty = self
                .form(t)
                .with_context(|| format!("invalid built-in {n}"))?;
            let sort = kernel
                .opaque(n, &ty)
                .with_context(|| format!("invalid host signature {n}"))?;
            anyhow::ensure!(sort != c("Prop"), "cannot assume a proof `{n}`");
            // Host implementations consume only explicit operands. Record
            // the checked interface's erasure mask, never one from user code.
            let (args, _) = inductive::peel(ty.clone());
            if args.iter().any(|(m, ..)| *m != Mode::Explicit) {
                self.host_layouts.insert(
                    n.clone(),
                    args.into_iter()
                        .map(|(m, ..)| m == Mode::Explicit)
                        .collect(),
                );
            }
            self.install(n, ty, None, Role::Primitive);
        }
        Ok(())
    }
    // Literal storage, iterative elimination, comparison and optional hashes
    // assume these constructors. Check this interface once at bootstrap.
    fn check_host_layouts(&self) -> anyhow::Result<()> {
        use naktam_core::compact::*;
        let nat = c("Nat");
        let id = self.id();
        let a = Local(id, "a".into());
        let list = call("List", [a.clone()]);
        let option = call("Option", [a.clone()]);
        let generic = |ty: Term| {
            Pi(
                Mode::Implicit,
                id,
                "a".into(),
                Box::new(c("Type")),
                Box::new(ty),
            )
        };
        for (family, ctors) in [
            ("Nat", [ZERO, SUCC]),
            ("List", [NIL, CONS]),
            ("Bool", ["True", "False"]),
            ("Option", ["None", "Some"]),
        ] {
            anyhow::ensure!(
                self.families.get(family).is_some_and(|cs| cs == &ctors),
                "invalid {family} layout"
            );
        }
        for (name, expected) in [
            (ZERO, nat.clone()),
            (SUCC, arrow(nat.clone(), nat)),
            (NIL, generic(list.clone())),
            (CONS, generic(arrow(a.clone(), arrow(list.clone(), list)))),
            ("True", c("Bool")),
            ("False", c("Bool")),
            ("None", generic(option.clone())),
            ("Some", generic(arrow(a, option))),
        ] {
            anyhow::ensure!(
                self.defeq(&self.globals[name].ty, &expected),
                "invalid `{name}` layout"
            );
        }
        Ok(())
    }
    fn checked_library(&self, p: &Program) -> anyhow::Result<Self> {
        let mut lib = self.prelude_context();
        lib.expand_evidence = true;
        lib.elaborate(p);
        if !lib.report.errors.is_empty() {
            return Err(diagnostics::Errors(lib.report.errors).into());
        }
        // Keep only the replayed environment, never elaborator state or spans.
        Ok(Self {
            hints: self.hints.clone(),
            arithmetic_laws: self.arithmetic_laws.clone(),
            ..kernel::Kernel::new(self).recheck_library(p, &lib)?
        })
    }
    // Check the definitions while transparent, then seal them together with
    // their theorems. This keeps symbolic goals and long manifests compact.
    fn list_proofs(&mut self) -> anyhow::Result<()> {
        use naktam_elab::resolve::{Resolver, declarations};
        let mut file = naktam_syntax::parse(include_str!("list-proofs.nk"))?;
        let mut names = declarations(&file, Some("#list"));
        names.insert("prefix".into(), "#list.prefix".into());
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
    fn seal(&mut self, p: &Program) -> anyhow::Result<Self> {
        let checked = self.checked_library(p)?;
        let mut interface = kernel::Kernel::new(self);
        self.fresh.set(checked.fresh.get());
        for item in &p.items {
            let ItemKind::Def(name, _) = &item.kind else {
                continue;
            };
            let ty = &checked.signatures[name];
            let sort = interface.opaque(name, ty)?;
            anyhow::ensure!(
                sort == c("Prop") || inductive::peel(ty.clone()).1 == c("Prop"),
                "{name} is not a proof or predicate"
            );
            let role = if sort == c("Prop") {
                Role::Theorem
            } else {
                Role::Predicate
            };
            self.install(name, ty.clone(), None, role);
            if role == Role::Theorem {
                self.index_introduction(name, ty);
            }
        }
        Ok(checked)
    }
    fn run(
        p: &Program,
        collect_info: bool,
        reduced: bool,
    ) -> (Analysis, Option<kernel::Executable>) {
        let mut s = PRELUDE.with(Self::prelude_context);
        s.builtin = false;
        s.collect_info = collect_info;
        s.expand_evidence = reduced;
        let kernel = match reduced {
            #[cfg(feature = "compat")]
            false => kernel::Kernel::compat(&s),
            _ => kernel::Kernel::new(&s),
        };
        s.elaborate(p);
        if s.report.errors.is_empty() {
            match kernel.recheck(p, &s) {
                Ok(core) => return (s.report, Some(core)),
                Err(d) => s.report.errors.push(d),
            }
        }
        (s.report, None)
    }
    fn elaborate(&mut self, p: &Program) {
        let mut failed = BTreeSet::new();
        let keys = List(p.keys.iter().cloned().map(Text).collect());
        for item in &p.items {
            if let ItemKind::Def(n, _) = &item.kind
                && failed.contains(n)
            {
                continue;
            }
            let before = self.report.errors.len();
            if self.expand_evidence {
                self.proof_terms = Some(BTreeMap::new());
            }
            let result = self.item(item, &keys);
            if result.is_ok() {
                self.finish_proofs();
                if self.expand_evidence {
                    self.expand_item(&item.kind);
                }
            } else {
                // An interrupted application can leave Refl waiting for
                // arguments. Don't obscure the actual type error with metas.
                self.pending.clear();
            }
            if self.expand_evidence {
                // Evidence slots belong to this item's telescope. Only
                // the expanded terms can be used by later declarations.
                self.certificates.clear();
            }
            self.proof_terms = None;
            self.locals.clear();
            self.let_values.clear();
            if let Err(mut d) = result {
                if d.span.is_none() {
                    d.span = Some(item.name_span.clone())
                }
                if before == self.report.errors.len() {
                    self.report.errors.push(d);
                }
                if let ItemKind::Signature(n, _) = &item.kind {
                    failed.insert(n.clone());
                }
            }
        }
        for (span, name) in &p.export_refs {
            if let Some(binding) = self.globals.get(name).cloned() {
                self.record(span.clone(), &binding.ty, binding.span);
            }
        }
        for (index, ty) in std::mem::take(&mut self.deferred_info) {
            self.report.info[index].ty = self.zonk(&ty).to_string();
        }
        for item in &p.items {
            if let ItemKind::Signature(n, _) = &item.kind
                && let Some(binding) = self.globals.get(n)
                && let Some(info) = self
                    .report
                    .info
                    .iter_mut()
                    .find(|i| i.span == item.name_span)
            {
                info.definition = binding.span.clone()
            }
        }
    }
    fn item(&mut self, item: &Item, keys: &Term) -> Result<()> {
        let span = Some(item.name_span.clone());
        let bad = |msg: String| Diagnostic::new(span.clone(), msg);
        match &item.kind {
            ItemKind::Signature(n, e) => {
                let (ty, sort) = self.formation(e)?;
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
                if n == "main"
                    && sig.is_none()
                    && matches!(e.kind, E::Lambda(_, None, _) | E::Match(_))
                {
                    sig = Some(arrow(call("Packages", [keys.clone()]), self.meta()));
                }
                let info_start = self.deferred_info.len();
                // Compatibility replay still needs expansion for proof
                // matches whose binders will move.
                let mut body = e;
                while let E::Lambda(_, _, next) = &body.kind {
                    body = next;
                }
                if self.proof_signatures.contains(n) && matches!(body.kind, E::Match(_)) {
                    self.proof_terms = Some(BTreeMap::new());
                }
                let (v, inferred) = self.judge(e, sig.as_ref())?;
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
                    return Err(self.error(
                        e,
                        format!("ambiguous implicit argument in {n} : {ty}; add a signature or local annotation"),
                    ));
                }
                let decreasing = v
                    .references_global(n)
                    .then(|| self.structural(n, e, &v))
                    .transpose()?;
                if let Some(lowered) = self.lower_match(n, &v, &ty, decreasing.as_ref()) {
                    v = lowered;
                } else if let Some(calls) = decreasing {
                    self.recursive.insert(n.clone(), calls.position);
                }
                if n == "main" && matches!(self.nf(&ty), Pi(..)) {
                    let mut obligations = vec![];
                    let (entry, fun) = self.instantiate(c(n), ty.clone(), &mut obligations);
                    let Pi(Mode::Explicit, i, _, a, b) = fun else {
                        return Err(bad("main must accept a package collection".into()));
                    };
                    let actual = call("Packages", [keys.clone()]);
                    if !self.unify(&a, &actual) {
                        return Err(bad(format!("main expects {a}, provided {actual}")));
                    }
                    let (entry, result) = self.instantiate(
                        entry.app(c("#inputs")),
                        self.subst(&b, i, &c("#inputs")),
                        &mut obligations,
                    );
                    self.discharge(&obligations, e)?;
                    if self.zonk(&result).metas() || self.zonk(&entry).metas() {
                        return Err(bad("ambiguous main input type".into()));
                    }
                    self.entry = Some(self.zonk(&entry));
                }
                if !self.signatures.contains_key(n) {
                    self.global(n, ty, span);
                }
                self.defs.insert(n.clone(), v);
            }
        }
        Ok(())
    }
}
const SPECIAL: &[&str] = &[
    "Refl", "evidence", "drv", "package", "override", "insert", "merge", "overlay", "Sigma",
    "Pair", "certify", "fst", "snd",
];
fn special(n: &str) -> bool {
    SPECIAL.contains(&n)
}

/// Only actual globals can be re-exported by reference, not special forms.
pub fn is_prelude_global(name: &str) -> bool {
    PRELUDE.with(|p| p.globals.contains_key(name))
}

/// Completion names come from the same checked prelude as verification.
pub fn prelude_names() -> Vec<String> {
    PRELUDE.with(|p| {
        p.globals
            .keys()
            .filter(|n| n.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'))
            .cloned()
            .chain(SPECIAL.iter().map(|s| s.to_string()))
            .collect()
    })
}

pub fn analyze(p: &Program) -> Analysis {
    Checker::run(p, true, true).0
}
/// Replay user declarations without recursive applications, pattern
/// judgments, certificates or theorem-directed conversion. No retry.
pub fn verify(program: Program) -> anyhow::Result<Verified> {
    verify_with(program, true)
}

/// Explicit spelling retained for callers of the original reduced API.
pub use verify as verify_reduced;

/// Requires the non-default `compat` Cargo feature. Never falls back.
pub fn verify_compat(program: Program) -> anyhow::Result<Verified> {
    #[cfg(feature = "compat")]
    return verify_with(program, false);
    #[cfg(not(feature = "compat"))]
    {
        let _ = program;
        anyhow::bail!("compatibility replay is not compiled in; rebuild with --features compat")
    }
}

fn verify_with(program: Program, reduced: bool) -> anyhow::Result<Verified> {
    let (report, core) = Checker::run(&program, false, reduced);
    Ok(Verified {
        program,
        core: core.ok_or_else(|| diagnostics::Errors(report.errors))?,
        types: report.types,
    })
}
