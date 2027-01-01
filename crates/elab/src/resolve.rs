//! Qualify module-local references without capturing explicit or inferred binders.
use naktam_core::{Diagnostic, Expr, ExprKind::*, ItemKind, Pattern, Span, body_type};
use naktam_syntax::{File, LambdaBinder};
use std::collections::BTreeMap;

mod namespace;
pub use namespace::expand_inputs;

// Public spelling -> canonical name, including across re-exports.
pub type Exports = BTreeMap<String, String>;

pub fn shift(s: &mut Span, by: usize) {
    s.start += by;
    s.end += by;
}
pub fn declarations(file: &File, namespace: Option<&str>) -> Exports {
    let mut result = Exports::new();
    let mut add = |n: &str, owner: &str| {
        // The object prelude must not reserve previously legal root bindings
        // (e.g. Std.Path's Store constructor and output value). Keep local
        // declarations and their generated eliminators in the same scope.
        let scope = namespace.or_else(|| {
            (naktam_syntax::operator::by_identifier(owner).is_some()
                || matches!(
                    owner,
                    "Store"
                        | "output"
                        | "Build"
                        | "Monad"
                        | "monadPure"
                        | "monadBind"
                        | "buildMonad"
                        | "maybeMonad"
                        | "pure"
                        | "bind"
                        | "failBuild"
                        | "independent"
                        | "readBytes"
                        | "persistBytes"
                        | "utf8Bytes"
                        | "decodeUtf8"
                        | "ProductRef"
                        | "ProvidedRef"
                        | "DataRef"
                        | "readText"
                        | "persistText"
                        | "Ref"
                        | "TextRef"
                        | "refStore"
                        | "store"
                        | "load"
                        | "ObjectEntry"
                        | "ExportDrv"
                        | "ExportStore"
                        | "Objects"
                        | "Exports"
                ))
            .then_some("#local")
        });
        let qualified = scope.map_or_else(|| n.to_owned(), |ns| format!("{ns}.{n}"));
        result.insert(n.to_owned(), qualified);
    };
    for item in &file.items {
        match &item.kind {
            ItemKind::Signature(n, _) | ItemKind::Def(n, _) => {
                add(n, n);
            }
            ItemKind::Data(n, _, cs) => {
                add(n, n);
                for (k, _) in cs {
                    add(k, k);
                }
                for prefix in ["fold", "rec", "induct"] {
                    add(&format!("{prefix}{n}"), n);
                }
            }
        }
    }
    result
}
/// Visit free names in an already qualified value with the same lexical
/// scope rules as module resolution (including inferred hidden binders).
pub fn globals(
    expr: &mut Expr,
    signature: Option<&Expr>,
    mut visit: impl FnMut(&mut Expr),
) -> Result<(), Diagnostic> {
    let mut resolver = Resolver::new(0, BTreeMap::new(), BTreeMap::new());
    resolver.visit = Some(&mut visit);
    resolver.typed_expr(expr, signature)
}

pub struct Resolver<'a> {
    base: usize,
    pub names: Exports,
    imports: BTreeMap<String, Exports>,
    locals: Vec<String>,
    open_fields: bool,
    namespaces: Option<namespace::Namespaces>,
    visit: Option<&'a mut dyn FnMut(&mut Expr)>,
}
impl Resolver<'_> {
    pub fn new(base: usize, names: Exports, imports: BTreeMap<String, Exports>) -> Self {
        Self {
            base,
            names,
            imports,
            locals: vec![],
            open_fields: false,
            namespaces: None,
            visit: None,
        }
    }
    pub fn imports(&self) -> &BTreeMap<String, Exports> {
        &self.imports
    }
    pub fn items(&mut self, file: &mut File) -> Result<(), Diagnostic> {
        let mut signatures = BTreeMap::new();
        for item in &mut file.items {
            shift(&mut item.name_span, self.base);
            match &mut item.kind {
                ItemKind::Signature(n, x) => {
                    self.qualify(n);
                    self.expr(x)?;
                    signatures.insert(n.clone(), &*x);
                }
                ItemKind::Def(n, x) => {
                    self.qualify(n);
                    self.typed_expr(x, signatures.get(n).copied())?;
                }
                ItemKind::Data(n, params, ctors) => {
                    self.qualify(n);
                    self.locals.extend(params.clone());
                    for (k, t) in ctors {
                        self.qualify(k);
                        self.expr(t)?;
                    }
                    self.locals.clear();
                }
            }
        }
        Ok(())
    }

    fn qualify(&self, n: &mut String) {
        if let Some(target) = self.names.get(n) {
            *n = target.clone();
        }
    }
    fn imported(&self, alias: &str, n: &str, span: Option<Span>) -> Result<String, Diagnostic> {
        let Some(names) = self.imports.get(alias) else {
            return Err(Diagnostic::new(span, format!("unknown module `{alias}`")));
        };
        names
            .get(n)
            .cloned()
            .ok_or_else(|| Diagnostic::new(span, format!("{alias} does not export `{n}`")))
    }
    fn pattern(&self, p: &mut Pattern) -> Result<(), Diagnostic> {
        shift(&mut p.span, self.base);
        if let Some(span) = &mut p.rest {
            shift(span, self.base);
        }
        if p.constructor {
            if naktam_syntax::operator::by_identifier(&p.name).is_none()
                && let Some((alias, n)) = p.name.split_once('.')
            {
                p.name = self.imported(alias, n, Some(p.span.clone()))?
            } else {
                self.qualify(&mut p.name)
            }
        }
        for field in &mut p.fields {
            shift(&mut field.span, self.base);
            self.pattern(&mut field.pattern)?;
        }
        for child in &mut p.args {
            self.pattern(child)?;
        }
        Ok(())
    }
    fn arm(
        &mut self,
        pat: &mut Pattern,
        body: &mut Expr,
        ty: Option<&Expr>,
    ) -> Result<(), Diagnostic> {
        if self.namespaces.is_none() && self.visit.is_none() {
            self.pattern(pat)?;
        }
        let mark = self.locals.len();
        let outer = self.open_fields;
        self.open_fields |= pat.opens_fields();
        pat.bindings(&mut self.locals);
        let result = self.typed_expr(body, ty);
        self.locals.truncate(mark);
        self.open_fields = outer;
        result
    }
    pub fn expr(&mut self, e: &mut Expr) -> Result<(), Diagnostic> {
        self.typed_expr(e, None)
    }
    fn typed_expr(&mut self, e: &mut Expr, ty: Option<&Expr>) -> Result<(), Diagnostic> {
        for s in [&mut e.span, &mut e.binder, &mut e.binding]
            .into_iter()
            .flatten()
        {
            shift(s, self.base)
        }
        let mark = self.locals.len();
        let result = body_type(e, ty, |n| self.locals.push(n.into()));
        if let Some(namespaces) = &mut self.namespaces {
            namespaces.project(e, &self.locals)?;
        }
        match &mut e.kind {
            Var(n) if !self.locals.contains(n) => {
                // The checker knows which names `...` opens. Keep the qualified
                // fallback for bare names, but never redirect a written M.x.
                if self.open_fields && self.names.get(n).is_some_and(|target| target != n) {
                    e.local_candidate = Some(n.as_str().into());
                }
                self.qualify(n);
                if let Some(visit) = &mut self.visit {
                    visit(e);
                }
            }
            Field(x, k) if matches!(&x.kind,Var(n) if self.imports.contains_key(n) && !self.locals.contains(n)) =>
            {
                let Var(alias) = &x.kind else { unreachable!() };
                e.kind = Var(self.imported(alias, k, e.span.clone())?);
            }
            Pi(_, n, a, b) => {
                self.expr(a)?;
                self.locals.push(n.clone());
                self.expr(b)?;
            }
            Lambda(_, n, a, b) => {
                if let Some(t) = a {
                    self.expr(t)?
                }
                match n {
                    LambdaBinder::Name(name) => {
                        self.locals.push(name.clone());
                        self.typed_expr(b, result)?;
                    }
                    LambdaBinder::Record(pat) => self.arm(pat, b, result)?,
                }
            }
            Match(arms) => {
                for (p, b) in arms {
                    self.arm(p, b, result)?;
                }
            }
            Block(fs, b) => {
                for binding in fs {
                    shift(&mut binding.name_span, self.base);
                    shift(&mut binding.operator_span, self.base);
                    shift(&mut binding.span, self.base);
                    if let Some(annotation) = &mut binding.annotation {
                        self.expr(annotation)?;
                    }
                    self.typed_expr(&mut binding.value, binding.annotation.as_ref())?;
                    if binding.binds_name() {
                        self.locals.push(binding.name.clone())
                    }
                }
                self.typed_expr(b, result)?;
            }
            Record(_, fs) => {
                for (_, x) in fs {
                    self.expr(x)?
                }
            }
            List(xs) | Concat(xs) => {
                for x in xs {
                    self.expr(x)?
                }
            }
            Field(x, _) => self.expr(x)?,
            Selection(_, x) => self.expr(x)?,
            App(x, y) | Lookup(x, y) => {
                self.expr(x)?;
                self.expr(y)?;
            }
            _ => (),
        }
        self.locals.truncate(mark);
        Ok(())
    }
}
