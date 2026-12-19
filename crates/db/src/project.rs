//! Import resolution is pure over a set of Salsa inputs. File I/O happens at the
//! CLI/editor boundary only; the plugin supplies sources read by the Nix evaluator.
use super::*;
use naktam_core::{Expr, ExprKind::*, ItemKind, Pattern, Span};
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
    let mut linker = Linker {
        db,
        map,
        files: vec![],
        visiting: BTreeSet::new(),
        exports: BTreeMap::new(),
        items: vec![],
        aliases: BTreeMap::new(),
    };
    let program = linker.visit(path, src, None, None).and_then(|()| {
        let mut file = parse(db, src).clone()?;
        file.items = linker.items;
        file.imports.clear();
        naktam_elab::elaborate(&file, src.keys(db).clone())
    });
    Bundle {
        files: linker.files,
        program,
        exports: linker.aliases,
    }
}
struct Linker<'a> {
    db: &'a dyn salsa::Database,
    map: &'a BTreeMap<String, Source>,
    files: Vec<Unit>,
    visiting: BTreeSet<String>,
    exports: BTreeMap<String, BTreeSet<String>>,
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
        src: Source,
        namespace: Option<&str>,
        at: Option<Span>,
    ) -> Result<(), Diagnostic> {
        if !self.visiting.insert(path.into()) || self.visiting.len() > 128 {
            return Err(Diagnostic::new(at, "cyclic or excessively deep import"));
        }
        let base = self.files.last().map_or(0, |f| f.base + f.text.len() + 1);
        self.files.push(Unit {
            path: path.into(),
            text: src.text(self.db).clone(),
            base,
            imported_at: at.clone(),
        });
        let mut file = parse(self.db, src).clone().map_err(|mut d| {
            if let Some(s) = &mut d.span {
                shift(s, base)
            }
            d
        })?;
        if let (Some(want), Some(found)) = (namespace, file.module.as_deref())
            && want != found
        {
            return Err(Diagnostic::new(
                at,
                format!("expected module {want}, found {found}"),
            ));
        }
        let mut imports = BTreeMap::new();
        for imp in &file.imports {
            let mut span = imp.span.clone();
            shift(&mut span, base);
            let dep = sibling(path, &imp.name);
            let source = *self.map.get(&dep).ok_or_else(|| {
                Diagnostic::new(
                    span.clone(),
                    format!("missing module `{}` ({dep})", imp.name),
                )
            })?;
            if !self.exports.contains_key(&dep) {
                self.visit(
                    &dep,
                    source,
                    Some(&imp.name),
                    at.clone().or(Some(span.clone())),
                )?;
            }
            let exports = self.exports[&dep].clone();
            if namespace.is_none() {
                self.aliases.insert(imp.alias.clone(), exports.clone());
            }
            if imports
                .insert(imp.alias.clone(), (imp.name.clone(), exports))
                .is_some()
            {
                return Err(Diagnostic::new(span, "duplicate import alias"));
            }
        }
        let names = declarations(&file, false);
        let exported = declarations(&file, true);
        let mut resolve = Resolver {
            base,
            names,
            namespace,
            imports,
            locals: vec![],
        };
        for mut item in file.items.drain(..) {
            shift(&mut item.name_span, base);
            match &mut item.kind {
                ItemKind::Signature(n, x) | ItemKind::Def(n, x) => {
                    resolve.qualify(n);
                    resolve.expr(x)?;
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
            self.items.push(item);
        }
        self.exports.insert(path.into(), exported);
        self.visiting.remove(path);
        Ok(())
    }
}
fn declarations(file: &File, public: bool) -> BTreeSet<String> {
    let mut result = BTreeSet::new();
    for item in &file.items {
        if public && !item.exported {
            continue;
        }
        match &item.kind {
            ItemKind::Signature(n, _) | ItemKind::Def(n, _) => {
                result.insert(n.clone());
            }
            ItemKind::Data(n, _, cs) => {
                result.insert(n.clone());
                result.extend(cs.iter().map(|(k, _)| k.clone()));
                for prefix in ["fold", "rec", "induct"] {
                    result.insert(format!("{prefix}{n}"));
                }
            }
        }
    }
    result
}
struct Resolver<'a> {
    base: usize,
    names: BTreeSet<String>,
    namespace: Option<&'a str>,
    imports: BTreeMap<String, (String, BTreeSet<String>)>,
    locals: Vec<String>,
}
impl Resolver<'_> {
    fn qualify(&self, n: &mut String) {
        if let Some(ns) = self.namespace
            && self.names.contains(n)
        {
            *n = format!("{ns}.{n}")
        }
    }
    fn imported(&self, alias: &str, n: &str, span: Option<Span>) -> Result<String, Diagnostic> {
        let Some((namespace, names)) = self.imports.get(alias) else {
            return Err(Diagnostic::new(span, format!("unknown module `{alias}`")));
        };
        if !names.contains(n) {
            return Err(Diagnostic::new(
                span,
                format!("{alias} does not export `{n}`"),
            ));
        }
        Ok(format!("{namespace}.{n}"))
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
        for s in [&mut e.span, &mut e.binder, &mut e.binding]
            .into_iter()
            .flatten()
        {
            shift(s, self.base)
        }
        let mark = self.locals.len();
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
                self.expr(b)?;
            }
            Match(arms) => {
                for (p, b) in arms {
                    self.pattern(p)?;
                    p.bindings(&mut self.locals);
                    self.expr(b)?;
                    self.locals.truncate(mark)
                }
            }
            Block(fs, b) => {
                for (k, v) in fs {
                    self.expr(v)?;
                    self.locals.push(k.clone())
                }
                self.expr(b)?;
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
    fn imports_are_namespaced_private_and_incremental() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let lib = ws.put(
            &mut db,
            "Lib.nk".into(),
            "module Lib\nprivate = 2\nexport value = private + 1".into(),
            vec![],
        );
        let mid = ws.put(
            &mut db,
            "Mid.nk".into(),
            "import Lib as L\nexport n = L.value".into(),
            vec![],
        );
        let root = ws.put(
            &mut db,
            "Root.nk".into(),
            "import Mid\nmain = Mid.n + 1".into(),
            vec![],
        );
        let other = ws.put(&mut db, "Other.nk".into(), "main = 3".into(), vec![]);
        assert!(check_project(&db, ws, root).errors.is_empty());
        let unaffected = check_project(&db, ws, other).clone();
        lib.edit(&mut db, "export value = True".into());
        assert!(!check_project(&db, ws, root).errors.is_empty());
        assert_eq!(&unaffected, check_project(&db, ws, other));
        lib.edit(&mut db, "export value = 8\nprivate = 9".into());
        assert!(link(&db, ws, root).verify().is_ok());
        mid.edit(&mut db, "import Lib\nexport n = Lib.private".into());
        assert!(
            link(&db, ws, root)
                .verify()
                .unwrap_err()
                .to_string()
                .contains("Mid.nk:2:12: Lib does not export")
        );
        mid.edit(&mut db, "import Root\nexport n = 1".into());
        assert!(
            check_project(&db, ws, root).errors[0]
                .message
                .contains("cyclic")
        );
        mid.edit(&mut db, "import Missing\nexport n = 1".into());
        assert!(
            check_project(&db, ws, root).errors[0]
                .message
                .contains("missing module")
        );
    }
}
