//! Bidirectional front end and verification boundary. Only a completed checking pass
//! with no diagnostics, obligations, holes or unresolved inference variables can mint
//! the capability consumed by the evaluator and both Nix backends.
mod diagnostics;
mod evidence;
mod inductive;
mod infer;
mod normalize;
mod records;

use Term::*;
pub use diagnostics::diagnostics;
use naktam_core::{
    Diagnostic, Expr, ExprKind as E, Item, ItemKind, Mode, Pattern, Program, Span, spine,
    term::{Id, Term, arrow, c, call},
};
use std::{
    cell::Cell,
    collections::{BTreeMap, BTreeSet},
};

type Result<T> = std::result::Result<T, Diagnostic>;
type Judgment = (Term, Term); // value, type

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
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Recursor {
    pub branches: Vec<(String, Vec<usize>)>,
    pub implicit: usize,
    pub indices: usize,
    pub motive: bool,
}
#[derive(Debug)]
pub struct Verified {
    program: Program,
    recursors: BTreeMap<String, Recursor>,
    entry: Option<Term>,
    definitions: BTreeMap<String, Term>,
    layouts: BTreeMap<String, Vec<bool>>,
    pub types: BTreeMap<String, String>,
}
impl Verified {
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn recursors(&self) -> &BTreeMap<String, Recursor> {
        &self.recursors
    }
    pub fn entry(&self) -> Option<&Term> {
        self.entry.as_ref()
    }
    pub fn definitions(&self) -> &BTreeMap<String, Term> {
        &self.definitions
    }
    pub fn layouts(&self) -> &BTreeMap<String, Vec<bool>> {
        &self.layouts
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
    signatures: BTreeMap<String, Term>,
    solutions: BTreeMap<Id, Term>,
    small: BTreeSet<Id>,
    deferred_info: Vec<(usize, Term)>,
    pending: Vec<evidence::Obligation>,
    scopes: BTreeMap<Id, Id>,
    families: BTreeMap<String, Vec<String>>,
    arities: BTreeMap<String, usize>,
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
                "=" | ">"
                    | "<"
                    | ">="
                    | "<="
                    | "Member"
                    | "Requires"
                    | "HasField"
                    | "Missing"
                    | "All"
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
        let fields = match ty.named() {
            ("Record", [Row(fs)]) => fs.keys().cloned().collect(),
            ("Packages", [List(xs)]) | ("KnownMap", [_, List(xs)]) => xs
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
    fn prelude(&mut self) {
        self.builtin = true;
        self.global("Type", c("#Kind"), None);
        self.global("Prop", c("Type"), None);
        for item in naktam_syntax::parse(include_str!("prelude.nk"))
            .expect("bundled signatures")
            .items
        {
            if let ItemKind::Signature(n, t) = item.kind {
                let ty = self
                    .form(&t)
                    .unwrap_or_else(|d| panic!("invalid built-in {n}: {d}"));
                self.global(&n, ty, None);
            }
        }
        for (name, cs) in [
            ("Bool", [("True", 0), ("False", 0)]),
            ("Option", [("None", 0), ("Some", 1)]),
        ] {
            self.families
                .insert(name.into(), cs.iter().map(|(n, _)| n.to_string()).collect());
            for (n, a) in cs {
                self.arities.insert(n.into(), a);
            }
        }
        self.builtin = false;
    }
    fn run(p: &Program) -> Self {
        let mut s = Self::default();
        s.prelude();
        let mut failed = BTreeSet::new();
        let keys = List(p.keys.iter().cloned().map(Text).collect());
        for item in &p.items {
            if let ItemKind::Def(n, _) = &item.kind
                && failed.contains(n)
            {
                continue;
            }
            let before = s.report.errors.len();
            let result = s.item(item, &keys);
            s.finish_proofs();
            s.locals.clear();
            s.let_values.clear();
            if let Err(mut d) = result {
                if d.span.is_none() {
                    d.span = Some(item.name_span.clone())
                }
                if before == s.report.errors.len() {
                    s.report.errors.push(d);
                }
                if let ItemKind::Signature(n, _) = &item.kind {
                    failed.insert(n.clone());
                }
            }
        }
        for (index, ty) in std::mem::take(&mut s.deferred_info) {
            s.report.info[index].ty = s.zonk(&ty).to_string();
        }
        for item in &p.items {
            if let ItemKind::Signature(n, _) = &item.kind
                && let Some(binding) = s.globals.get(n)
                && let Some(info) = s.report.info.iter_mut().find(|i| i.span == item.name_span)
            {
                info.definition = binding.span.clone()
            }
        }
        s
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
                if item.recursive {
                    let ty = sig
                        .clone()
                        .ok_or_else(|| bad("recursive definitions require a signature".into()))?;
                    self.global(n, ty, span.clone());
                }
                if n == "main"
                    && sig.is_none()
                    && matches!(e.kind, E::Lambda(_, None, _) | E::Match(_))
                {
                    sig = Some(arrow(call("Packages", [keys.clone()]), self.meta()));
                }
                let (v, ty) = self.judge(e, sig.as_ref())?;
                let (v, ty) = (self.zonk(&v), self.zonk(&ty));
                if !v.scoped(0) || !ty.scoped(0) {
                    return Err(self.error(e, "a local escapes the checked definition"));
                }
                if v.metas() || ty.metas() {
                    return Err(self.error(
                        e,
                        format!("ambiguous implicit argument in {n} : {ty}; add a signature"),
                    ));
                }
                if item.recursive {
                    let index = self.structural(n, e, &v, &ty)?;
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
                self.global(n, ty, span);
                self.defs.insert(n.clone(), v);
            }
        }
        Ok(())
    }
}
fn special(n: &str) -> bool {
    matches!(
        n,
        "Refl"
            | "evidence"
            | "drv"
            | "package"
            | "override"
            | "insert"
            | "merge"
            | "overlay"
            | "Sigma"
            | "Pair"
            | "certify"
            | "fst"
            | "snd"
    )
}

pub fn analyze(p: &Program) -> Analysis {
    Checker::run(p).report
}
pub fn verify(program: Program) -> anyhow::Result<Verified> {
    let s = Checker::run(&program);
    if !s.report.errors.is_empty() {
        return Err(diagnostics::Errors(s.report.errors).into());
    }
    let mut layouts = BTreeMap::new();
    for name in s.arities.keys() {
        let mut ty = s.nf(&s.globals[name].ty);
        let mut layout = vec![];
        while let Pi(mode, _, _, _, body) = ty {
            layout.push(mode == Mode::Explicit);
            ty = *body;
        }
        layouts.insert(name.clone(), layout);
    }
    Ok(Verified {
        program,
        recursors: s.recursors,
        entry: s.entry,
        types: s.report.types,
        definitions: s.defs,
        layouts,
    })
}
