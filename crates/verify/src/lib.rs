//! Bidirectional elaboration followed by core rechecking. Only after both passes
//! succeed can we mint the capability consumed by the evaluator and Nix backends.
mod diagnostics;
mod evidence;
mod host;
mod indices;
mod inductive;
mod infer;
mod kernel;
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

fn arithmetic_names() -> BTreeMap<String, String> {
    [
        ("add", "+"),
        ("subtract", "-"),
        ("multiply", "*"),
        ("quotient", "#nat.quotient"),
    ]
    .into_iter()
    .map(|(name, op)| (name.into(), op.into()))
    .collect()
}

// Sorts are not first-class universe parameters. Link the same ordinary
// declarations at each supported sort, then check every instance in full.
fn library() -> anyhow::Result<Program> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut prelude = naktam_syntax::parse(include_str!("prelude.nk"))?;
    let mut names = arithmetic_names();
    names.insert("nonzero".into(), "#order.nonzero".into());
    Resolver::new(0, names, BTreeMap::new()).items(&mut prelude)?;
    let mut schema = naktam_syntax::parse(include_str!("schema.nk"))?;
    let mut names = BTreeMap::from([("select".into(), "#row.select".into())]);
    names.insert("schemaOf".into(), "#row.schemaOf".into());
    Resolver::new(0, names, BTreeMap::new()).items(&mut schema)?;
    prelude.items.extend(schema.items);
    let mut equality = naktam_syntax::parse(include_str!("equality.nk"))?;
    let names = BTreeMap::from([("subst".into(), "#subst".into())]);
    Resolver::new(0, names, BTreeMap::new()).items(&mut equality)?;
    prelude.items.extend(equality.items);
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
fn private_interface(source: &str, namespace: &str) -> naktam_syntax::File {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut file = naktam_syntax::parse(source).expect("private signatures");
    let mut names = declarations(&file, Some(namespace));
    names.insert("schemaKeys".into(), "#row.schemaKeys".into());
    Resolver::new(0, names, BTreeMap::new())
        .items(&mut file)
        .expect("private operations");
    file
}
static ROWS: LazyLock<naktam_syntax::File> =
    LazyLock::new(|| private_interface(include_str!("rows.nk"), "#row"));
static MAPS: LazyLock<naktam_syntax::File> =
    LazyLock::new(|| private_interface(include_str!("maps.nk"), "#map"));

// Predicate name, infix spelling in core and source, introduction theorem.
const ORDER: [(&str, &str, &str); 4] = [
    ("Greater", ">", "#order.greater"),
    ("Less", "<", "#order.less"),
    ("AtLeast", ">=", "#order.atLeast"),
    ("AtMost", "<=", "#order.atMost"),
];

fn order_intro(name: &str) -> Option<&'static str> {
    ORDER
        .into_iter()
        .find(|(_, op, _)| *op == name)
        .map(|(_, _, intro)| intro)
}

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
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Recursor {
    pub branches: Vec<(String, Vec<usize>)>,
    pub implicit: usize,
    pub indices: usize,
    pub kind: Elimination,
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
        LIBRARY
            .items
            .iter()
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
#[derive(Clone)]
struct Binding {
    name: String,
    ty: Term,
    value: Term,
    span: Option<Span>,
    evidence: bool,
}
#[derive(Default)]
struct Checker {
    fresh: Cell<Id>,
    globals: BTreeMap<String, Binding>,
    locals: Vec<Binding>,
    defs: BTreeMap<String, Term>,
    // Per pass: the kernel never imports the elaborator's reductions.
    text_lists: RefCell<BTreeMap<String, Term>>,
    signatures: BTreeMap<String, Term>,
    solutions: BTreeMap<Id, Term>,
    small: BTreeSet<Id>,
    deferred_info: Vec<(usize, Term)>,
    pending: Vec<evidence::Obligation>,
    certificates: BTreeMap<Id, proof::Proof>,
    equality_steps: BTreeMap<String, Term>,
    scopes: BTreeMap<Id, Id>,
    families: BTreeMap<String, Vec<String>>,
    arities: BTreeMap<String, usize>,
    host_layouts: BTreeMap<String, Vec<bool>>,
    recursors: BTreeMap<String, Recursor>,
    recursive: BTreeMap<String, usize>,
    report: Analysis,
    entry: Option<Term>,
    let_values: BTreeMap<Id, Term>,
    builtin: bool,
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
        if !self.builtin {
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
                evidence: false,
            },
        );
    }
    fn bind(&mut self, n: &str, ty: Term, value: Term, span: Option<Span>, evidence: bool) {
        if !n.is_empty()
            && !self.builtin
            && let Some(s) = &span
        {
            self.record(s.clone(), &ty, span.clone());
        }
        let evidence = evidence
            || matches!(
                self.nf(&ty).named().0,
                "=" | ">" | "<" | ">=" | "<=" | "Member" | "All"
            );
        self.locals.push(Binding {
            name: n.into(),
            ty,
            value,
            span,
            evidence,
        });
    }
    fn record(&mut self, span: Span, ty: &Term, definition: Option<Span>) {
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
    // Start a pass with the prelude's bindings but no inference state.
    fn prelude_context(&self) -> Self {
        Self {
            globals: self.globals.clone(),
            defs: self.defs.clone(),
            recursive: self.recursive.clone(),
            recursors: self.recursors.clone(),
            families: self.families.clone(),
            arities: self.arities.clone(),
            host_layouts: self.host_layouts.clone(),
            equality_steps: self.equality_steps.clone(),
            fresh: self.fresh.clone(),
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
        let mut arithmetic =
            naktam_syntax::parse(include_str!("arithmetic.nk")).expect("integer interface");
        naktam_elab::resolve::Resolver::new(0, arithmetic_names(), BTreeMap::new())
            .items(&mut arithmetic)
            .expect("integer operators");
        self.assume(&arithmetic);
        self.assume(
            &naktam_syntax::parse(include_str!("primitives.nk")).expect("bundled signatures"),
        );
        self.assume(&ROWS);
        self.assume(&host::BUILD.inspection);
        self.order()
            .unwrap_or_else(|e| panic!("invalid order library: {e:#}"));
        self.list_proofs()
            .unwrap_or_else(|e| panic!("invalid bundled list proofs: {e:#}"));
        *self = self
            .checked_library(&LIBRARY)
            .unwrap_or_else(|e| panic!("invalid bundled prelude: {e:#}"));
        self.assume(&host::BUILD.operations);
        self.assume(&MAPS);
        self.lemmas()
            .unwrap_or_else(|e| panic!("invalid bundled lemma: {e:#}"));
        self.builtin = false;
    }
    fn assume(&mut self, signatures: &naktam_syntax::File) {
        let mut kernel = kernel::Kernel::new(self);
        for item in &signatures.items {
            let ItemKind::Signature(n, t) = &item.kind else {
                panic!("expected a primitive signature");
            };
            let ty = self
                .form(t)
                .unwrap_or_else(|d| panic!("invalid built-in {n}: {d}"));
            kernel
                .opaque(n, &ty)
                .unwrap_or_else(|e| panic!("invalid host signature {n}: {e:#}"));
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
            self.global(n, ty, None);
        }
    }
    // Literal storage, iterative elimination, comparison and map lookup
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
        lib.elaborate(p);
        if !lib.report.errors.is_empty() {
            return Err(diagnostics::Errors(lib.report.errors).into());
        }
        // Keep only the replayed environment, never elaborator state or spans.
        Ok(kernel::Kernel::new(self).recheck_library(p, &lib)?)
    }
    // Check the definitions while transparent, then seal them together with
    // their theorems. This keeps symbolic goals and long manifests compact.
    fn list_proofs(&mut self) -> anyhow::Result<()> {
        use naktam_elab::resolve::{Resolver, declarations};
        let mut file = naktam_syntax::parse(include_str!("list-proofs.nk"))?;
        let mut names = declarations(&file, Some("#list"));
        for name in ["All", "Member"] {
            names.remove(name);
        }
        Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
        self.seal(&naktam_elab::elaborate(&file, vec![])?)?;
        // Inversion in proof replay uses these argument types.
        let id = self.id();
        let a = Local(id, "a".into());
        let list = |a| call("List", [a]);
        let all = Pi(
            Mode::Implicit,
            id,
            "a".into(),
            Box::new(c("Type")),
            Box::new(arrow(
                arrow(a.clone(), c("Prop")),
                arrow(list(a), c("Prop")),
            )),
        );
        let member = arrow(c("Text"), arrow(list(c("Text")), c("Prop")));
        anyhow::ensure!(
            self.defeq(&self.globals["All"].ty, &all),
            "invalid All interface"
        );
        anyhow::ensure!(
            self.defeq(&self.globals["Member"].ty, &member),
            "invalid Member interface"
        );
        Ok(())
    }
    fn order(&mut self) -> anyhow::Result<()> {
        use naktam_elab::resolve::{Resolver, declarations};
        let mut file = naktam_syntax::parse(include_str!("order.nk"))?;
        let mut names = declarations(&file, Some("#order"));
        names.insert("subst".into(), "#subst".into());
        for (name, op, _) in ORDER {
            names.insert(name.into(), op.into());
        }
        Resolver::new(0, names, BTreeMap::new()).items(&mut file)?;
        self.seal(&naktam_elab::elaborate(&file, vec![])?)?;
        let binary = arrow(c("Nat"), arrow(c("Nat"), c("Prop")));
        for (_, op, _) in ORDER {
            anyhow::ensure!(
                self.defeq(&self.globals[op].ty, &binary),
                "invalid {op} interface"
            );
        }
        Ok(())
    }
    fn lemmas(&mut self) -> anyhow::Result<()> {
        let checked = self.seal(&bundled(include_str!("lemmas.nk"))?)?;
        // Open the checked proofs on distinct markers so substitution stays
        // neutral. The resulting recipes are proposals, not new typing rules.
        for (name, params) in [
            ("sym", &["#a", "#x", "#y", "#p"][..]),
            ("trans", &["#a", "#x", "#y", "#z", "#p", "#q"][..]),
        ] {
            let step = checked.nf(&call(name, params.iter().copied().map(c)));
            self.equality_steps.insert(name.into(), step);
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
            self.global(name, ty.clone(), None);
        }
        Ok(checked)
    }
    fn run(p: &Program) -> (Analysis, Option<kernel::Executable>) {
        let mut s = PRELUDE.with(Self::prelude_context);
        s.builtin = false;
        let kernel = kernel::Kernel::new(&s);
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
            let result = self.item(item, &keys);
            if result.is_ok() {
                self.finish_proofs();
            } else {
                // An interrupted application can leave Refl waiting for
                // arguments. Don't obscure the actual type error with metas.
                self.pending.clear();
            }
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
                let ty = self.form(e)?;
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
                if v.references_global(n) {
                    let index = self.structural(n, Some(e), &v, &ty)?;
                    self.recursive.insert(n.clone(), index);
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
                        b.subst(i, &c("#inputs")),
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
    Checker::run(p).0
}
pub fn verify(program: Program) -> anyhow::Result<Verified> {
    let (report, core) = Checker::run(&program);
    Ok(Verified {
        program,
        core: core.ok_or_else(|| diagnostics::Errors(report.errors))?,
        types: report.types,
    })
}
