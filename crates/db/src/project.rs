//! Import resolution is pure over a set of Salsa inputs. File I/O happens at the
//! CLI/editor boundary only; the plugin supplies sources read by the Nix evaluator.
use super::*;
use naktam_core::{Expr, ExprKind::*, ItemKind, Pattern, Span, body_type};
use naktam_syntax::File;
use naktam_verify::{Analysis, Verified};
use std::collections::{BTreeMap, BTreeSet};

#[salsa::input]
pub struct Workspace {
    #[returns(ref)]
    pub sources: BTreeMap<String, Source>,
}
impl Workspace {
    pub fn put(self, db: &mut Database, path: String, text: String, keys: Vec<String>) -> Source {
        if let Some(&src) = self.sources(db).get(&path) {
            if src.text(db) != &text {
                src.edit(db, text)
            }
            if src.keys(db) != &keys {
                src.set_keys(db).to(keys);
            }
            return src;
        }
        let mut files = self.sources(db).clone();
        let src = Source::new(db, text, keys);
        files.insert(path, src);
        self.set_sources(db).to(files);
        src
    }
    pub fn remove(self, db: &mut Database, path: &str) {
        let mut files = self.sources(db).clone();
        files.remove(path);
        self.set_sources(db).to(files);
    }
    /// Refresh transitive dependencies, respecting unsaved editor buffers.
    pub fn load(self, db: &mut Database, root: &str, open: &BTreeSet<String>) {
        let mut seen = BTreeSet::new();
        let mut stack = vec![root.to_string()];
        while let Some(path) = stack.pop() {
            if !seen.insert(path.clone()) {
                continue;
            }
            let Some(&src) = self.sources(db).get(&path) else {
                continue;
            };
            let Ok(parsed) = parse(db, src) else { continue };
            for import in parsed.imports.clone() {
                if import.name.starts_with("Std.") {
                    continue;
                }
                let dep = sibling(&path, &import.name);
                if !open.contains(&dep) && !seen.contains(&dep) {
                    let disk = dep.strip_prefix("file://").unwrap_or(&dep);
                    if disk.contains("://") {
                        continue;
                    }
                    match std::fs::read_to_string(disk) {
                        Ok(text) => {
                            self.put(db, dep.clone(), text, vec![]);
                        }
                        Err(_) => {
                            self.remove(db, &dep);
                            continue;
                        }
                    }
                }
                stack.push(dep);
            }
        }
    }
}
fn sibling(path: &str, name: &str) -> String {
    let base = path.rfind('/').map_or("", |i| &path[..=i]);
    format!("{base}{name}.nk")
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unit {
    pub path: String,
    pub text: String,
    pub base: usize,
    pub imported_at: Option<Span>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bundle {
    pub files: Vec<Unit>,
    pub program: Result<Program, Diagnostic>,
    pub exports: BTreeMap<String, BTreeSet<String>>,
    pub unqualified: BTreeSet<String>,
}
impl Bundle {
    pub fn locate(&self, span: &Span) -> (&Unit, Span) {
        let file = self
            .files
            .iter()
            .rev()
            .find(|f| f.base <= span.start)
            .unwrap();
        (file, span.start - file.base..span.end - file.base)
    }
    pub fn render(&self, d: &Diagnostic) -> String {
        let mut local = d.clone();
        let file = if let Some(span) = &d.span {
            let (f, s) = self.locate(span);
            local.span = Some(s);
            f
        } else {
            &self.files[0]
        };
        local.render(&file.path, &file.text)
    }
    pub fn verify(&self) -> anyhow::Result<Verified> {
        self.program
            .clone()
            .map_err(anyhow::Error::new)
            .and_then(naktam_verify::verify)
            .map_err(|e| {
                anyhow::Error::msg(
                    naktam_verify::diagnostics(e)
                        .iter()
                        .map(|d| self.render(d))
                        .collect::<Vec<_>>()
                        .join("\n"),
                )
            })
    }
}
#[salsa::tracked(returns(ref))]
pub fn check_project(db: &dyn salsa::Database, ws: Workspace, src: Source) -> Analysis {
    match &link(db, ws, src).program {
        Ok(p) => naktam_verify::analyze(p),
        Err(e) => Analysis {
            errors: vec![e.clone()],
            ..Analysis::default()
        },
    }
}
#[salsa::tracked(returns(ref))]
pub fn link(db: &dyn salsa::Database, ws: Workspace, src: Source) -> Bundle {
    let map = ws.sources(db);
    let path = map
        .iter()
        .find(|(_, v)| **v == src)
        .expect("root in workspace")
        .0;
    bundle(db, map, path, src)
}

pub(super) fn bundle(
    db: &dyn salsa::Database,
    map: &BTreeMap<String, Source>,
    path: &str,
    src: Source,
) -> Bundle {
    let mut linker = Linker {
        db,
        map,
        files: vec![],
        visiting: BTreeSet::new(),
        exports: BTreeMap::new(),
        items: vec![],
        aliases: BTreeMap::new(),
        unqualified: BTreeSet::new(),
        export_refs: vec![],
    };
    let program = linker
        .visit(path, Input::Workspace(src), None, None)
        .and_then(|()| {
            let mut file = parse(db, src).clone()?;
            file.items = linker.items;
            file.imports.clear();
            file.exports.clear();
            let mut program = naktam_elab::elaborate(&file, src.keys(db).clone())?;
            program.export_refs = linker.export_refs;
            Ok(program)
        });
    Bundle {
        files: linker.files,
        program,
        exports: linker.aliases,
        unqualified: linker.unqualified,
    }
}
enum Input {
    Workspace(Source),
    Standard(&'static str),
}
// Public spelling -> canonical name, including across re-exports.
type Exports = BTreeMap<String, String>;
struct Linker<'a> {
    db: &'a dyn salsa::Database,
    map: &'a BTreeMap<String, Source>,
    files: Vec<Unit>,
    visiting: BTreeSet<String>,
    exports: BTreeMap<String, Exports>,
    unqualified: BTreeSet<String>,
    export_refs: Vec<(Span, String)>,
    aliases: BTreeMap<String, BTreeSet<String>>,
    items: Vec<naktam_core::Item>,
}
fn shift(s: &mut Span, by: usize) {
    s.start += by;
    s.end += by;
}
impl Linker<'_> {
    fn visit(
        &mut self,
        path: &str,
        src: Input,
        namespace: Option<&str>,
        at: Option<Span>,
    ) -> Result<(), Diagnostic> {
        if !self.visiting.insert(path.into()) || self.visiting.len() > 128 {
            return Err(Diagnostic::new(at, "cyclic or excessively deep import"));
        }
        let base = self.files.last().map_or(0, |f| f.base + f.text.len() + 1);
        let (text, parsed) = match src {
            Input::Workspace(s) => (s.text(self.db).clone(), parse(self.db, s).clone()),
            Input::Standard(text) => (text.to_owned(), naktam_syntax::parse(text)),
        };
        self.files.push(Unit {
            path: path.into(),
            text,
            base,
            imported_at: at.clone(),
        });
        let mut file = parsed.map_err(|mut d| {
            if let Some(s) = &mut d.span {
                shift(s, base)
            }
            d
        })?;
        let mut names = declarations(&file, namespace);
        let mut imports = BTreeMap::new();
        for imp in &file.imports {
            let mut span = imp.span.clone();
            shift(&mut span, base);
            let (dep, source) = if imp.name.starts_with("Std.") {
                let module = standard_module(&imp.name).ok_or_else(|| {
                    Diagnostic::new(
                        span.clone(),
                        format!("unknown standard module `{}`", imp.name),
                    )
                })?;
                (module.uri.into(), Input::Standard(module.source))
            } else {
                if matches!(src, Input::Standard(_)) {
                    return Err(Diagnostic::new(
                        span,
                        "standard modules cannot import workspace files",
                    ));
                }
                let dep = sibling(path, &imp.name);
                let source = *self.map.get(&dep).ok_or_else(|| {
                    Diagnostic::new(
                        span.clone(),
                        format!("missing module `{}` ({dep})", imp.name),
                    )
                })?;
                (dep, Input::Workspace(source))
            };
            if !self.exports.contains_key(&dep) {
                self.visit(
                    &dep,
                    source,
                    Some(&imp.name),
                    at.clone().or(Some(span.clone())),
                )?;
            }
            let exports = &self.exports[&dep];
            if imp.alias == "_" {
                for (name, target) in exports {
                    if names.insert(name.clone(), target.clone()).is_some() {
                        return Err(Diagnostic::new(
                            span,
                            format!("conflicting unqualified import `{name}`"),
                        ));
                    }
                }
                if namespace.is_none() {
                    self.unqualified.extend(exports.keys().cloned());
                }
            } else {
                if imports.insert(imp.alias.clone(), exports.clone()).is_some() {
                    let mut alias = imp.alias_span.clone();
                    shift(&mut alias, base);
                    return Err(Diagnostic::new(alias, "duplicate import alias"));
                }
                if namespace.is_none() {
                    self.aliases
                        .insert(imp.alias.clone(), exports.keys().cloned().collect());
                }
            }
        }
        let mut resolve = Resolver {
            base,
            names,
            imports,
            locals: vec![],
        };
        let mut signatures = BTreeMap::new();
        for item in &mut file.items {
            shift(&mut item.name_span, base);
            match &mut item.kind {
                ItemKind::Signature(n, x) => {
                    resolve.qualify(n);
                    resolve.expr(x)?;
                    signatures.insert(n.clone(), &*x);
                }
                ItemKind::Def(n, x) => {
                    resolve.qualify(n);
                    resolve.typed_expr(x, signatures.get(n).copied())?;
                }
                ItemKind::Data(n, params, ctors) => {
                    resolve.qualify(n);
                    resolve.locals.extend(params.clone());
                    for (k, t) in ctors {
                        resolve.qualify(k);
                        resolve.expr(t)?;
                    }
                    resolve.locals.clear();
                }
            }
        }
        self.items.extend(file.items);
        let mut exported = Exports::new();
        for (key, mut value) in file.exports {
            resolve.expr(&mut value)?;
            // Keep the identity of polymorphic functions, types, constructors
            // and proofs. Wrapping a reference would instantiate implicits.
            let target = if let Var(n) = &value.kind
                && (n.contains('.')
                    || resolve.names.contains_key(n)
                    || naktam_verify::is_prelude_global(n))
            {
                self.export_refs.push((value.span.unwrap(), n.clone()));
                n.clone()
            } else {
                // Check inline expressions like ordinary definitions. Use an
                // unspellable name: record siblings are not in scope here.
                let name = match namespace {
                    Some(ns) => format!("{ns}.#{key}"),
                    None => format!("#exports.{key}"),
                };
                self.items.push(naktam_core::Item {
                    name_span: value.binding.take().unwrap(),
                    kind: ItemKind::Def(name.clone(), value),
                });
                name
            };
            exported.insert(key, target);
        }
        self.exports.insert(path.into(), exported);
        self.visiting.remove(path);
        Ok(())
    }
}
fn declarations(file: &File, namespace: Option<&str>) -> Exports {
    let mut result = Exports::new();
    let mut add = |n: &str| {
        let qualified = namespace.map_or_else(|| n.to_owned(), |ns| format!("{ns}.{n}"));
        result.insert(n.to_owned(), qualified);
    };
    for item in &file.items {
        match &item.kind {
            ItemKind::Signature(n, _) | ItemKind::Def(n, _) => {
                add(n);
            }
            ItemKind::Data(n, _, cs) => {
                add(n);
                for (k, _) in cs {
                    add(k);
                }
                for prefix in ["fold", "rec", "induct"] {
                    add(&format!("{prefix}{n}"));
                }
            }
        }
    }
    result
}
struct Resolver {
    base: usize,
    names: Exports,
    imports: BTreeMap<String, Exports>,
    locals: Vec<String>,
}
impl Resolver {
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
        if p.constructor {
            if let Some((alias, n)) = p.name.split_once('.') {
                p.name = self.imported(alias, n, Some(p.span.clone()))?
            } else {
                self.qualify(&mut p.name)
            }
        }
        for child in &mut p.args {
            self.pattern(child)?;
        }
        Ok(())
    }
    fn expr(&mut self, e: &mut Expr) -> Result<(), Diagnostic> {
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
        match &mut e.kind {
            Var(n) if !self.locals.contains(n) => self.qualify(n),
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
            Lambda(n, a, b) => {
                if let Some(t) = a {
                    self.expr(t)?
                }
                self.locals.push(n.clone());
                self.typed_expr(b, result)?;
            }
            Match(arms) => {
                let arm_mark = self.locals.len();
                for (p, b) in arms {
                    self.pattern(p)?;
                    p.bindings(&mut self.locals);
                    self.typed_expr(b, result)?;
                    self.locals.truncate(arm_mark)
                }
            }
            Block(fs, b) => {
                for (k, v) in fs {
                    self.expr(v)?;
                    self.locals.push(k.clone())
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
            Annotated(t, x) => {
                self.expr(t)?;
                self.typed_expr(x, Some(t))?;
            }
            App(x, y) | Lookup(x, y) | Binary(_, x, y) => {
                self.expr(x)?;
                self.expr(y)?;
            }
            _ => (),
        }
        self.locals.truncate(mark);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn implicit_binders_shadow_module_names_in_imported_bodies() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let lib = ws.put(
            &mut db,
            "Lib.nk".into(),
            r"id : {id : Type} -> id -> id
id = (x : id) => x
pick : Bool -> {id : Type} -> id -> id
pick = \{ True => (x : id) => x; False => (y : id) => y; }
answer = { f : {id : Type} -> id -> id = (x : id) => x; f 42 }
{ id = id, pick = pick, answer = answer }"
                .into(),
            vec![],
        );
        let root = ws.put(
            &mut db,
            "Root.nk".into(),
            "!{ L = \"Lib.nk\" }\np : L.pick True (L.id L.answer) === 42\np = Refl".into(),
            vec![],
        );
        link(&db, ws, lib).verify().unwrap();
        link(&db, ws, root).verify().unwrap();
    }

    #[test]
    fn embedded_imports_are_closed_deduplicated_and_scoped() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let root = ws.put(
            &mut db,
            "Root.nk".into(),
            "!{ L = \"Std/List.nk\", Nat = \"Std/Nat.nk\", Build = \"Std/Build.nk\" }\nmain = L.map Nat.succ [1]"
                .into(),
            vec![],
        );
        let bundle = link(&db, ws, root);
        bundle.verify().unwrap();
        assert_eq!(bundle.files.len(), 5); // root, List, Bool, Nat, Build
        assert_eq!(
            bundle
                .files
                .iter()
                .filter(|f| f.path.ends_with("/List.nk"))
                .count(),
            1
        );
        assert!(bundle.exports["L"].contains("map"));
        assert!(!bundle.exports.contains_key("Bool"));
        assert_eq!(ws.sources(&db).len(), 1);
        for (text, msg, token) in [
            (
                "!{ Unknown = \"Std/Unknown.nk\" }\nmain = 1",
                "unknown standard module",
                "\"Std/Unknown.nk\"",
            ),
            (
                "!{ L = \"Std/List.nk\" }\nmain = L.missing",
                "does not export",
                "L.missing",
            ),
            (
                "!{ L = \"Std/List.nk\", L = \"Std/Option.nk\" }\nmain = 1",
                "duplicate import alias",
                "L",
            ),
        ] {
            root.edit(&mut db, text.into());
            let err = link(&db, ws, root).program.as_ref().unwrap_err();
            assert!(err.message.contains(msg), "{err}");
            assert_eq!(&text[err.span.clone().unwrap()], token);
        }
    }

    #[test]
    fn imports_are_namespaced_private_and_incremental() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let lib = ws.put(
            &mut db,
            "Lib.nk".into(),
            "private = 2\nvalue = private + 1\n{ value = value }".into(),
            vec![],
        );
        let mid = ws.put(
            &mut db,
            "Mid.nk".into(),
            "!{ L = \"Lib.nk\" }\n{ n = L.value }".into(),
            vec![],
        );
        let root = ws.put(
            &mut db,
            "Root.nk".into(),
            "!{ Mid = \"Mid.nk\" }\nmain = Mid.n + 1".into(),
            vec![],
        );
        let other = ws.put(&mut db, "Other.nk".into(), "main = 3".into(), vec![]);
        assert!(check_project(&db, ws, root).errors.is_empty());
        let unaffected = check_project(&db, ws, other).clone();
        lib.edit(&mut db, "value = True\n{ value = value }".into());
        assert!(!check_project(&db, ws, root).errors.is_empty());
        assert_eq!(&unaffected, check_project(&db, ws, other));
        lib.edit(&mut db, "value = 8\nprivate = 9\n{ value = value }".into());
        assert!(link(&db, ws, root).verify().is_ok());
        mid.edit(&mut db, "!{ Lib = \"Lib.nk\" }\n{ n = Lib.private }".into());
        assert!(
            link(&db, ws, root)
                .verify()
                .unwrap_err()
                .to_string()
                .contains("Mid.nk:2:7: Lib does not export")
        );
        mid.edit(&mut db, "!{ Root = \"Root.nk\" }\nn = 1\n{ n = n }".into());
        assert!(
            check_project(&db, ws, root).errors[0]
                .message
                .contains("cyclic")
        );
        mid.edit(
            &mut db,
            "!{ Missing = \"Missing.nk\" }\nn = 1\n{ n = n }".into(),
        );
        assert!(
            check_project(&db, ws, root).errors[0]
                .message
                .contains("missing module")
        );
    }
}
