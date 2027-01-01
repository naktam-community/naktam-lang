//! Import resolution is pure over a set of Salsa inputs. File I/O happens at the
//! CLI/editor boundary only.
use super::*;
use naktam_core::{ExprKind::Var, ItemKind, Span};
use naktam_elab::resolve::{Exports, Resolver, declarations, shift};
use naktam_verify::{Analysis, Verified};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

mod artifacts;
mod disk;
mod qualification;
pub use disk::{DiskEntry, DiskProject};
pub(super) use qualification::parsed;

const MAX_IMPORT_DEPTH: usize = 128;

impl Source {
    fn refresh(self, db: &mut Database, text: String, keys: Vec<String>) {
        if self.text(db) != &text {
            self.edit(db, text);
        }
        self.update_keys(db, keys);
    }
}

#[salsa::input]
pub struct Workspace {
    #[returns(ref)]
    pub sources: BTreeMap<String, Source>,
    #[default]
    #[returns(ref)]
    pub libraries: Libraries,
    #[default]
    #[returns(copy)]
    single: bool,
}
impl Workspace {
    pub fn with_libraries(db: &mut Database, libraries: Libraries) -> Self {
        let ws = Self::new(db, BTreeMap::new());
        ws.set_libraries(db).to(libraries);
        ws
    }
    /// Change import scopes without replacing open source inputs. The editor
    /// reloads reachable files after this, preserving unsaved buffers.
    pub fn update_libraries(self, db: &mut Database, libraries: Libraries) -> bool {
        if self.libraries(db) == &libraries {
            return false;
        }
        self.set_libraries(db).to(libraries);
        true
    }
    pub fn put(self, db: &mut Database, path: String, text: String, keys: Vec<String>) -> Source {
        if let Some(&src) = self.sources(db).get(&path) {
            src.refresh(db, text, keys);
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
    /// Return only artifact requirements reachable from this entry, never
    /// requirements of unrelated documents sharing an editor workspace.
    pub fn load(
        self,
        db: &mut Database,
        root: &str,
        open: &BTreeSet<String>,
    ) -> Vec<naktam_syntax::Import> {
        self.discover(db, root, open, None).0
    }

    fn discover(
        self,
        db: &mut Database,
        root: &str,
        open: &BTreeSet<String>,
        disk_entry: Option<Source>,
    ) -> (Vec<naktam_syntax::Import>, bool) {
        let mut requirements = Vec::new();
        // Parsing depends on the individual Source, not the workspace map.
        // Publish membership once after discovery instead of cloning all
        // earlier paths for each new import. Editor text edits need no map copy.
        // The editor retains unrelated buffers. A disk entry instead starts
        // with just its root and only installs files successfully read now.
        let mut files = disk_entry.map(|src| BTreeMap::from([(root.to_owned(), src)]));
        // Visit the shortest route first and bound discovery as well as
        // linking: directory aliases can otherwise generate unbounded paths.
        let mut seen = BTreeSet::from([root.to_string()]);
        let mut queue = VecDeque::from([(root.to_string(), 1)]);
        while let Some((path, depth)) = queue.pop_front() {
            let sources = files.as_ref().unwrap_or_else(|| self.sources(db));
            let Some(&src) = sources.get(&path) else {
                continue;
            };
            let Ok(parsed) = parse(db, src) else { continue };
            for mut import in parsed.imports.clone() {
                if import.artifact.is_some() || import.input_namespace().is_some() {
                    if path != root
                        && let Some(spec) = &mut import.artifact
                    {
                        // Libraries may request the caller's providers, not
                        // introduce their own acquisition URLs or host paths.
                        if !spec.key.starts_with("input:") {
                            continue;
                        }
                        if let Some(ns) = self.libraries(db).namespace(root, &path) {
                            spec.local = format!("{ns}.{}", spec.local);
                        }
                    }
                    requirements.push(import);
                    continue;
                }
                if depth >= MAX_IMPORT_DEPTH || import.name.starts_with("Std.") {
                    continue;
                }
                let dep = self.libraries(db).resolve(&path, &import.name);
                if !self.libraries(db).can_import(&path, &dep) || !seen.insert(dep.clone()) {
                    continue;
                }
                if !open.contains(&dep) {
                    let Some(disk) = local_path(&dep) else {
                        continue;
                    };
                    // `seen` ensures this is the first update for this path.
                    // The previous root slot may now hold a different file.
                    let known = self
                        .sources(db)
                        .get(&dep)
                        .copied()
                        .filter(|&s| Some(s) != disk_entry);
                    let Ok(text) = std::fs::read_to_string(disk) else {
                        if disk_entry.is_none() && known.is_some() {
                            files
                                .get_or_insert_with(|| self.sources(db).clone())
                                .remove(&dep);
                        }
                        continue;
                    };
                    let src = if let Some(src) = known {
                        src.refresh(db, text, vec![]);
                        src
                    } else {
                        Source::new(db, text, vec![])
                    };
                    if disk_entry.is_some() || known.is_none() {
                        files
                            .get_or_insert_with(|| self.sources(db).clone())
                            .insert(dep.clone(), src);
                    }
                }
                queue.push_back((dep, depth + 1));
            }
        }
        let mut retired = false;
        if let Some(files) = files
            && &files != self.sources(db)
        {
            if let Some(entry) = disk_entry {
                // A previous import may have disappeared or become the entry.
                retired = self
                    .sources(db)
                    .iter()
                    .any(|(path, &src)| src != entry && files.get(path) != Some(&src));
            }
            self.set_sources(db).to(files);
        }
        (requirements, retired)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unit {
    pub path: String,
    pub text: String,
    /// Resolved targets in declaration order, including repeated imports.
    pub imports: Vec<String>,
    pub base: usize,
    pub imported_at: Option<Span>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bundle {
    origins: packages::Origins,
    pub files: Vec<Unit>,
    pub program: Result<Program, Diagnostic>,
    /// Local input name -> manifest key. The source database never sees paths.
    pub artifact_keys: BTreeMap<String, String>,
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
    /// Match replayed names to their source definitions. These locations
    /// describe the entry and the definitions it mentions, not a prediction
    /// of which branches the builder will execute.
    pub fn entry_bindings(&self, verified: &Verified) -> BTreeMap<String, String> {
        let mut bindings = BTreeMap::new();
        let Some(body) = verified.definitions().get("main") else {
            return bindings;
        };
        let Ok(program) = &self.program else {
            return bindings;
        };
        for item in &program.items {
            let ItemKind::Def(name, _) = &item.kind else {
                continue;
            };
            let (file, span) = self.locate(&item.name_span);
            if file.path.starts_with("naktam-std:")
                || name.contains('#')
                || (name != "main" && !body.references_global(name))
            {
                continue;
            }
            let line = file.text[..span.start]
                .bytes()
                .filter(|c| *c == b'\n')
                .count()
                + 1;
            bindings.insert(name.clone(), format!("{}:{line}", file.path));
        }
        bindings
    }
    pub fn render(&self, d: &Diagnostic) -> String {
        self.render_with_detail(d, false)
    }
    fn render_with_detail(&self, d: &Diagnostic, verbose: bool) -> String {
        let mut local = d.clone();
        let file = if let Some(span) = &d.span {
            let (f, s) = self.locate(span);
            local.span = Some(s);
            f
        } else {
            &self.files[0]
        };
        local.render_with_detail(&file.path, &file.text, verbose)
    }
    pub fn verify(&self) -> anyhow::Result<Verified> {
        self.verify_with_diagnostics(false)
    }
    pub fn verify_with_diagnostics(&self, verbose: bool) -> anyhow::Result<Verified> {
        self.verify_with_options(naktam_verify::VerifyOptions {
            verbose,
            explain: false,
        })
    }
    pub fn verify_with_options(
        &self,
        options: naktam_verify::VerifyOptions,
    ) -> anyhow::Result<Verified> {
        self.verify_using(options, None)
    }
    pub fn verify_using(
        &self,
        options: naktam_verify::VerifyOptions,
        session: Option<&mut naktam_verify::CheckSession>,
    ) -> anyhow::Result<Verified> {
        self.with_program(options, |p| match session {
            Some(s) => s.verify(p.clone(), options),
            None => naktam_verify::verify_with_options(p.clone(), options),
        })
    }
    /// Return the linked header count, not an executable capability.
    pub fn check_using(
        &self,
        options: naktam_verify::VerifyOptions,
        session: Option<&mut naktam_verify::CheckSession>,
    ) -> anyhow::Result<usize> {
        self.with_program(options, |p| {
            naktam_verify::check_using(p, options, session)?;
            Ok(p.items.len())
        })
    }
    fn with_program<T>(
        &self,
        options: naktam_verify::VerifyOptions,
        run: impl FnOnce(&Program) -> anyhow::Result<T>,
    ) -> anyhow::Result<T> {
        self.program
            .as_ref()
            .map_err(|e| anyhow::Error::new(e.clone()))
            .and_then(run)
            .map_err(|e| {
                anyhow::Error::msg(
                    naktam_verify::diagnostics(e)
                        .into_iter()
                        .map(|mut d| {
                            if let Ok(program) = &self.program {
                                self.origins.explain(program, &mut d);
                            }
                            self.render_with_detail(&d, options.verbose)
                        })
                        .collect::<Vec<_>>()
                        .join("\n"),
                )
            })
    }
    pub fn verify_reduced(&self) -> anyhow::Result<Verified> {
        self.verify()
    }
    pub fn analyze_using(&self, session: &mut naktam_verify::CheckSession) -> Analysis {
        analyze_bundle(self, |p| session.analyze(p))
    }
}
#[salsa::tracked(returns(ref))]
pub fn check_project(db: &dyn salsa::Database, ws: Workspace, src: Source) -> Analysis {
    analyze_bundle(link(db, ws, src), naktam_verify::analyze)
}
fn analyze_bundle(bundle: &Bundle, analyze: impl FnOnce(&Program) -> Analysis) -> Analysis {
    match &bundle.program {
        Ok(p) => {
            let mut report = analyze(p);
            for error in &mut report.errors {
                bundle.origins.explain(p, error);
            }
            report
        }
        Err(e) => Analysis {
            errors: vec![e.clone()],
            ..Analysis::default()
        },
    }
}
#[salsa::tracked(returns(ref))]
pub fn link(db: &dyn salsa::Database, ws: Workspace, src: Source) -> Bundle {
    #[cfg(test)]
    disk::LINKS.set(disk::LINKS.get() + 1);
    let map = ws.sources(db);
    let path = map
        .iter()
        .find(|(_, v)| **v == src)
        .expect("root in workspace")
        .0;
    bundle(db, map, ws.libraries(db), path, src, !ws.single(db))
}

pub(super) fn bundle(
    db: &dyn salsa::Database,
    map: &BTreeMap<String, Source>,
    libraries: &Libraries,
    path: &str,
    src: Source,
    incremental: bool,
) -> Bundle {
    let mut linker = Linker {
        incremental,
        db,
        map,
        libraries,
        files: vec![],
        visiting: BTreeSet::new(),
        exports: BTreeMap::new(),
        items: vec![],
        direct: BTreeMap::new(),
        aliases: BTreeMap::new(),
        unqualified: BTreeSet::new(),
        export_refs: vec![],
        root: src,
        artifacts: artifacts::Inputs::default(),
    };
    let program = linker
        .visit(path, Input::Workspace(src), None, None)
        .and_then(|()| {
            let stores = linker
                .artifacts
                .keys
                .iter()
                .filter_map(|(slot, key)| Some((slot.clone(), src.stores(db).get(key)?.clone())))
                .collect();
            let keys: Vec<_> = linker.artifacts.keys.keys().cloned().collect();
            linker.artifacts.thread(&mut linker.items, &keys, &stores)?;
            let mut program = naktam_elab::elaborate_linked(linker.items, keys, stores)?;
            program.dictionary_imports = linker.direct;
            program.export_refs = linker.export_refs;
            Ok(program)
        });
    Bundle {
        origins: libraries.origins.clone(),
        files: linker.files,
        artifact_keys: linker.artifacts.keys,
        program,
        exports: linker.aliases,
        unqualified: linker.unqualified,
    }
}

enum Input {
    Workspace(Source),
    Standard(&'static StandardModule),
}
struct Linker<'a> {
    incremental: bool,
    root: Source,
    artifacts: artifacts::Inputs,
    db: &'a dyn salsa::Database,
    map: &'a BTreeMap<String, Source>,
    libraries: &'a Libraries,
    files: Vec<Unit>,
    visiting: BTreeSet<String>,
    exports: BTreeMap<String, Exports>,
    unqualified: BTreeSet<String>,
    export_refs: Vec<(Span, String)>,
    aliases: BTreeMap<String, BTreeSet<String>>,
    items: Vec<naktam_core::Item>,
    direct: BTreeMap<String, BTreeSet<String>>,
}
#[cfg(test)]
thread_local! {
    static RESOLUTIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
impl Linker<'_> {
    fn visit(
        &mut self,
        path: &str,
        src: Input,
        namespace: Option<&str>,
        at: Option<Span>,
    ) -> Result<(), Diagnostic> {
        if !self.visiting.insert(path.into()) || self.visiting.len() > MAX_IMPORT_DEPTH {
            return Err(Diagnostic::new(at, "cyclic or excessively deep import"));
        }
        let base = self.files.last().map_or(0, |f| f.base + f.text.len() + 1);
        let (text, parsed) = match src {
            Input::Workspace(s) => (s.text(self.db).clone(), Some(parsed(self.db, s))),
            Input::Standard(module) => (
                module.source.to_owned(),
                self.incremental
                    .then(|| qualification::embedded(self.db, module)),
            ),
        };
        let unit = self.files.len();
        self.files.push(Unit {
            path: path.into(),
            text,
            imports: Vec::new(),
            base,
            imported_at: at.clone(),
        });
        // A one-off embedded import can move its syntax straight into the
        // program. In a session, borrow the parse until a copy is needed.
        let mut file = match parsed {
            Some(p) => p.file.as_ref().map(Cow::Borrowed).map_err(Clone::clone),
            None => naktam_syntax::parse(&self.files[unit].text).map(Cow::Owned),
        }
        .map_err(|mut d| {
            if let Some(s) = &mut d.span {
                shift(s, base)
            }
            d
        })?;
        let symbolic = file
            .imports
            .iter()
            .any(|i| i.artifact.is_some() || i.input_namespace().is_some());
        let mut adapters = if symbolic && matches!(src, Input::Workspace(_)) {
            self.artifacts
                .prepare(
                    file.to_mut(),
                    namespace,
                    self.root.keys(self.db),
                    self.root.stores(self.db),
                )
                .map_err(|mut error| {
                    if let Some(span) = &mut error.span {
                        shift(span, base);
                    }
                    error
                })?
        } else {
            Vec::new()
        };
        let mut names = declarations(&file, namespace);
        for adapter in &mut adapters {
            if let Some(ns) = namespace {
                let target = format!("{ns}.{}", adapter.name);
                names.insert(adapter.name.clone(), target.clone());
                adapter.name = target;
            }
        }
        // Never install the raw handler in the public prelude. Only the
        // embedded, checked capability wrappers can reference it, not a
        // workspace source with a similar name or URI.
        if matches!(src, Input::Standard(_)) && namespace == Some("Std.RecordGadt") {
            names.extend(naktam_verify::product_bindings());
        }
        if matches!(src, Input::Standard(_)) && namespace == Some("Std.Object") {
            names.extend([
                ("IdentityHandle".into(), "#identity.Handle".into()),
                ("ArtifactKind".into(), "#identity.Artifact".into()),
                ("ProducerKind".into(), "#identity.Producer".into()),
            ]);
        }
        if matches!(src, Input::Standard(_)) && matches!(namespace, Some("Std.Scope" | "Std.Bytes"))
        {
            names.insert("workspaceBuild".into(), "#nix.workspace".into());
        }
        if matches!(src, Input::Standard(_)) && namespace == Some("Std.Machine") {
            names.insert("publishImage".into(), "#nix.publishImage".into());
        }
        if matches!(src, Input::Standard(_)) && namespace == Some("Std.Persist") {
            for (local, private) in [
                ("Worker", "Worker"),
                ("Wire", "Wire"),
                ("runWorker", "run"),
                ("computeWorker", "compute"),
            ] {
                names.insert(local.into(), format!("#worker.{private}"));
            }
        }
        let mut imports = BTreeMap::new();
        for imp in &file.imports {
            if imp.input_namespace().is_some() || imp.artifact.is_some() {
                continue;
            }
            let mut span = imp.span.clone();
            shift(&mut span, base);
            let (dep, source, module_name) = if imp.name.starts_with("Std.") {
                let module = standard_module(&imp.name).ok_or_else(|| {
                    Diagnostic::new(
                        span.clone(),
                        format!("unknown standard module `{}`", imp.name),
                    )
                })?;
                (module.uri.into(), Input::Standard(module), imp.name.clone())
            } else {
                if matches!(src, Input::Standard(_)) {
                    return Err(Diagnostic::new(
                        span,
                        "standard modules cannot import workspace files",
                    ));
                }
                let dep = self.libraries.resolve(path, &imp.name);
                if !self.libraries.can_import(path, &dep) {
                    return Err(Diagnostic::new(
                        span,
                        format!("package module `{}` is private", imp.name),
                    ));
                }
                let name = self
                    .libraries
                    .namespace(&self.files[0].path, &dep)
                    .ok_or_else(|| {
                        Diagnostic::new(
                            span.clone(),
                            format!("invalid library module path `{dep}`"),
                        )
                    })?;
                if self.visiting.len() >= MAX_IMPORT_DEPTH && !self.exports.contains_key(&dep) {
                    return Err(Diagnostic::new(span, "cyclic or excessively deep import"));
                }
                let source = *self.map.get(&dep).ok_or_else(|| {
                    Diagnostic::new(
                        span.clone(),
                        format!("missing module `{}` ({dep})", imp.name),
                    )
                })?;
                (dep, Input::Workspace(source), name)
            };
            self.files[unit].imports.push(dep.clone());
            if !self.exports.contains_key(&dep) {
                self.visit(
                    &dep,
                    source,
                    Some(&module_name),
                    at.clone().or(Some(span.clone())),
                )?;
            }
            let exports = &self.exports[&dep];
            self.direct
                .entry(namespace.unwrap_or_default().into())
                .or_default()
                .extend(exports.values().cloned());
            // Dictionary visibility follows direct imports, not the local
            // spelling (or omission) of a name in the import pattern.
            let binding = &imp.binding;
            let site = |s: &Span| s.start + base..s.end + base;
            if binding.is_record() {
                let mut bind = |name: &str, target: &String, span: &Span| {
                    if name == "_===_" && target != name {
                        return Err(Diagnostic::new(
                            site(span),
                            "cannot replace logical equality `_===_`",
                        ));
                    }
                    if names.insert(name.into(), target.clone()).is_some() {
                        return Err(Diagnostic::new(
                            site(span),
                            format!("conflicting unqualified import `{name}`"),
                        ));
                    }
                    if namespace.is_none() {
                        self.unqualified.insert(name.into());
                    }
                    Ok(())
                };
                let mut selected = BTreeSet::new();
                for field in &binding.fields {
                    let target = exports.get(&field.label).ok_or_else(|| {
                        Diagnostic::new(
                            site(&field.span),
                            format!("{} does not export `{}`", imp.name, field.label),
                        )
                    })?;
                    selected.insert(&field.label);
                    self.export_refs.push((site(&field.span), target.clone()));
                    let local = &field.pattern;
                    if local.name != "_" {
                        bind(&local.name, target, &local.span)?;
                        if local.span != field.span {
                            self.export_refs.push((site(&local.span), target.clone()));
                        }
                    }
                }
                if let Some(rest) = &binding.rest {
                    for (name, target) in exports {
                        if !selected.contains(name) {
                            bind(name, target, rest)?;
                        }
                    }
                }
            } else if binding.name != "_" {
                if imports
                    .insert(binding.name.clone(), exports.clone())
                    .is_some()
                {
                    return Err(Diagnostic::new(
                        site(&binding.span),
                        "duplicate import alias",
                    ));
                }
                if namespace.is_none() {
                    self.aliases
                        .insert(binding.name.clone(), exports.keys().cloned().collect());
                }
            }
        }
        let reuse = parsed
            .zip(namespace)
            .filter(|_| self.incremental && !symbolic);
        let cached = reuse.and_then(|(parsed, ns)| parsed.reuse(ns, &names, &imports, base));
        let mut resolve = Resolver::new(base, names, imports);
        for mut adapter in adapters {
            shift(&mut adapter.span, base);
            shift(&mut adapter.name_span, base);
            shift(&mut adapter.operator_span, base);
            resolve.expr(&mut adapter.value)?;
            self.artifacts
                .adapters
                .insert(adapter.name.clone(), adapter);
        }
        let fields = if let Some(items) = cached {
            self.items.extend(items);
            file.exports.clone()
        } else {
            let mut file = file.into_owned();
            #[cfg(test)]
            RESOLUTIONS.set(RESOLUTIONS.get() + 1);
            resolve.items(&mut file)?;
            if let Some((parsed, ns)) = reuse {
                parsed.remember(ns, &resolve, base, &file.items);
            }
            self.items.extend(file.items);
            file.exports
        };
        let mut exported = Exports::new();
        for (key, mut value) in fields {
            resolve.expr(&mut value)?;
            if key == "_===_" && !matches!(&value.kind, Var(n) if n == &key) {
                return Err(Diagnostic::new(
                    value.span,
                    "cannot replace logical equality `_===_`",
                ));
            }
            // Keep the identity of polymorphic functions, types, constructors
            // and proofs. Wrapping a reference would instantiate implicits.
            let target = if let Var(n) = &value.kind
                && !self.artifacts.adapters.contains_key(n)
                && ((n.contains('.') && naktam_syntax::operator::by_identifier(n).is_none())
                    || resolve.names.contains_key(n)
                    || naktam_verify::is_prelude_global(n))
            {
                // A qualified reference to a prelude re-export must not be
                // captured by a local binding with the same source spelling.
                let target = if naktam_syntax::operator::by_identifier(n).is_some() && n != "_===_"
                {
                    format!("#prelude.{n}")
                } else {
                    n.clone()
                };
                self.export_refs.push((value.span.unwrap(), target.clone()));
                target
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entry_edits_move_imports_without_requalifying_them() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        ws.put(&mut db, "Leaf.nk".into(), "n = 1\n{ n }".into(), vec![]);
        ws.put(
            &mut db,
            "Lib.nk".into(),
            "!{ L = \"Leaf.nk\" }\nx = L.n\n{ x }".into(),
            vec![],
        );
        let text = "!{ M = \"Lib.nk\" }\nmain = M.x";
        let root = ws.put(&mut db, "Main.nk".into(), text.into(), vec![]);
        let initial = link(&db, ws, root).program.as_ref().unwrap().items[0]
            .name_span
            .clone();
        let before = RESOLUTIONS.get();
        root.edit(&mut db, format!("-- edit\n{text}"));
        let edited = link(&db, ws, root).program.as_ref().unwrap();
        assert_eq!(edited.items[0].name_span.start, initial.start + 8);
        assert_eq!(RESOLUTIONS.get() - before, 1, "resolve just the entry");
    }

    #[test]
    fn discovery_refreshes_a_diamond_without_replacing_open_or_existing_sources() {
        let tmp = tempfile::tempdir().unwrap();
        let file = |name: &str| tmp.path().join(name).to_str().unwrap().to_owned();
        let write = |name: &str, text: &str| std::fs::write(file(name), text).unwrap();
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let entry = file("Main.nk");
        let root = ws.put(
            &mut db,
            entry.clone(),
            "!{ A = \"A.nk\", B = \"B.nk\" }\nmain = A.n + B.n".into(),
            vec![],
        );
        let branch = "!{ L = \"Leaf.nk\" }\n{ n = L.n }";
        write("A.nk", branch);
        write("B.nk", branch);
        write("Leaf.nk", "{ n = 1 }");
        ws.load(&mut db, &entry, &BTreeSet::new());
        assert_eq!(link(&db, ws, root).files.len(), 4);
        let leaf = ws.sources(&db)[&file("Leaf.nk")];
        let a = ws.sources(&db)[&file("A.nk")];
        leaf.edit(&mut db, "{ n = 2 }".into());
        let open = BTreeSet::from([file("Leaf.nk")]);
        write("A.nk", &branch.replace("Leaf", "New"));
        write("New.nk", "{ n = 4 }");
        std::fs::remove_file(file("Leaf.nk")).unwrap();
        ws.load(&mut db, &entry, &open);
        assert!(ws.sources(&db)[&file("A.nk")] == a);
        assert!(ws.sources(&db)[&file("Leaf.nk")] == leaf);
        assert_eq!(leaf.text(&db), "{ n = 2 }");
        assert_eq!(link(&db, ws, root).files.len(), 5);
        link(&db, ws, root).verify().unwrap();
        // Closing the buffer must remove the missing file, even while the
        // same refresh adds another previously unseen dependency.
        write("A.nk", &branch.replace("Leaf", "More"));
        write("More.nk", "{ n = 5 }");
        ws.load(&mut db, &entry, &BTreeSet::new());
        assert!(!ws.sources(&db).contains_key(&file("Leaf.nk")));
        assert!(ws.sources(&db).contains_key(&file("More.nk")));
        assert!(link(&db, ws, root).program.is_err());
        write("Leaf.nk", "{ n = 3 }");
        ws.load(&mut db, &entry, &BTreeSet::new());
        link(&db, ws, root).verify().unwrap();
    }

    #[test]
    fn editor_tracks_aliased_artifacts_by_symbolic_shape() {
        use naktam_core::StoreInput;
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let text = r#"!{ note : Ref (Text) = "doc" }
main = pure { default = note }"#;
        let root = ws.put(&mut db, "main.nk".into(), text.into(), vec![]);
        let keys = vec!["doc".into(), "unused".into()];
        for kind in [StoreInput::Direct, StoreInput::Selected("manual".into())] {
            root.update_shape(
                &mut db,
                keys.clone(),
                BTreeMap::from([("doc".into(), kind.clone())]),
            );
            let report = check_project(&db, ws, root);
            assert!(report.errors.is_empty(), "{:?}", report.errors);
            let verified = link(&db, ws, root).verify_reduced().unwrap();
            assert_eq!(verified.input_keys(), &["note"]);
            assert_eq!(verified.stores()["note"], kind);
        }
        root.update_keys(&mut db, keys);
        let error = &check_project(&db, ws, root).errors[0];
        assert!(
            error
                .message
                .contains("no implementation of Std.Artifact.Reader"),
            "{error:?}"
        );
        assert_eq!(&text[error.span.clone().unwrap()], "note");
    }

    #[test]
    fn nested_imports_deduplicate_siblings_but_not_unrelated_stems() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let root = ws.put(
            &mut db,
            "client/Main.nk".into(),
            r#"!{ G = "Math/Group.nk", B = "Math/Basic.nk", O = "Other/Basic.nk" }
same : B.Token
same = G.value
main = B.read same + O.n"#
                .into(),
            vec![],
        );
        let basic = ws.put(
            &mut db,
            "client/Math/Basic.nk".into(),
            r#"Token ::= { Mark : Token; }
read : Token -> Nat
read = \{ Mark => 1; }
{ Token, Mark, read }"#
                .into(),
            vec![],
        );
        ws.put(
            &mut db,
            "client/Math/Group.nk".into(),
            "!{ B = \"Basic.nk\" }\n{ value = B.Mark }".into(),
            vec![],
        );
        ws.put(
            &mut db,
            "client/Other/Basic.nk".into(),
            "n = 2\n{ n }".into(),
            vec![],
        );
        let linked = link(&db, ws, root);
        linked.verify_reduced().unwrap();
        assert_eq!(linked.files.len(), 4);
        let direct = &linked.program.as_ref().unwrap().dictionary_imports;
        assert!(direct["Math.Group"].contains("Math.Basic.Mark"));
        assert!(direct[""].contains("Other.Basic.n"));
        basic.edit(&mut db, "!{ G = \"Group.nk\" }\n{ value = G.value }".into());
        assert!(
            check_project(&db, ws, root).errors[0]
                .message
                .contains("cyclic")
        );
    }

    #[test]
    fn infix_and_prefix_select_the_same_reexport() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, BTreeMap::new());
        let mut exports = vec![];
        let mut defs = String::new();
        let mut program = String::from("!{ M = \"Middle.nk\", {...} = \"Middle.nk\" }\n");
        for op in naktam_syntax::operator::OPERATORS {
            let (s, n) = (op.symbol, op.identifier);
            exports.push(n);
            if n == "_===_" {
                program.push_str("proof : 1 M.=== 1\nproof = Refl\n");
                continue;
            }
            defs.push_str(&format!("{n} = (x : Nat) => (y : Nat) => x\n"));
            for rhs in [
                format!("1 {s} 2"),
                format!("{n} 1 2"),
                format!("1 M.{s} 2"),
                format!("M.{n} 1 2"),
            ] {
                let id = program.len();
                program.push_str(&format!("p{id} : ({rhs}) === 1\np{id} = Refl\n"));
            }
        }
        let record = format!("{{ {} }}", exports.join(", "));
        ws.put(&mut db, "Impl.nk".into(), defs + &record, vec![]);
        ws.put(
            &mut db,
            "Middle.nk".into(),
            format!("!{{ {{...}} = \"Impl.nk\" }}\n{record}"),
            vec![],
        );
        let root = ws.put(&mut db, "main.nk".into(), program, vec![]);
        link(&db, ws, root).verify().unwrap();
    }
    #[test]
    fn implicit_binders_shadow_module_names_in_imported_bodies() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let lib = ws.put(
            &mut db,
            "Lib.nk".into(),
            r"id : @{id : Type} -> id -> id
id = (x : id) => x
pick : Bool -> @{id : Type} -> id -> id
pick = \{ True => (x : id) => x; False => (y : id) => y; }
answer = { f : @{id : Type} -> id -> id = (x : id) => x; f 42 }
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
        let mut modules: Vec<_> = bundle
            .files
            .iter()
            .map(|f| f.path.rsplit('/').next().unwrap())
            .collect();
        modules.sort_unstable();
        assert_eq!(
            modules,
            [
                "Artifact.nk",
                "Bool.nk",
                "Build.nk",
                "Bytes.nk",
                "Codec.nk",
                "List.nk",
                "Maybe.nk",
                "Monad.nk",
                "Nat.nk",
                "Object.nk",
                "Path.nk",
                "Permission.nk",
                "Platform.nk",
                "Process.nk",
                "RecordGadt.nk",
                "Root.nk",
                "Scope.nk"
            ]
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
                "!{ L = \"Std/List.nk\", L = \"Std/Maybe.nk\" }\nmain = 1",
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
    fn import_bindings_track_exports_and_original_definitions() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, Default::default());
        let lib = ws.put(
            &mut db,
            "Lib.nk".into(),
            "a = 1\nb = 2\nc = 3\n{ a, b, c }".into(),
            vec![],
        );
        let text = r#"!{ { a = x, b = _, ... } = "Lib.nk" }
main = { x, c }"#;
        let root = ws.put(&mut db, "Root.nk".into(), text.into(), vec![]);
        let bundle = link(&db, ws, root);
        assert_eq!(bundle.unqualified, BTreeSet::from(["x".into(), "c".into()]));
        assert!(bundle.exports.is_empty());
        let report = check_project(&db, ws, root);
        assert!(report.errors.is_empty(), "{:?}", report.errors);
        for pos in [
            text.find('a').unwrap(),
            text.find('x').unwrap(),
            text.rfind('x').unwrap(),
        ] {
            let def = report
                .info
                .iter()
                .find(|i| i.span.start == pos && i.definition.is_some())
                .unwrap();
            let (unit, span) = bundle.locate(def.definition.as_ref().unwrap());
            assert_eq!(unit.path, "Lib.nk");
            assert_eq!(&unit.text[span], "a");
        }
        lib.edit(&mut db, "a = 1\nc = 3\n{ a, c }".into());
        let err = link(&db, ws, root).program.as_ref().unwrap_err();
        assert_eq!(&text[err.span.clone().unwrap()], "b");
        assert!(err.message.contains("does not export `b`"));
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
