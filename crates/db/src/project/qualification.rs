//! A parse owns at most one successful lexical qualification. A different
//! scope is a miss, not another long-lived key. The slot and its contents
//! are never supplied by a source file or a disk artifact.
use super::*;
use naktam_core::Item;
use naktam_syntax::File;
use std::sync::OnceLock;

pub(crate) struct Parsed {
    pub(crate) file: Result<File, Diagnostic>,
    qualified: OnceLock<Qualified>,
}

struct Qualified {
    namespace: String,
    names: Exports,
    imports: BTreeMap<String, Exports>,
    base: usize,
    items: Vec<Item>,
}

#[salsa::tracked(returns(ref), no_eq)]
pub(crate) fn parsed(db: &dyn salsa::Database, src: Source) -> Parsed {
    let file = naktam_syntax::parse(src.text(db)).and_then(|mut file| {
        naktam_elab::resolve::expand_inputs(&mut file)?;
        Ok(file)
    });
    Parsed {
        file,
        qualified: OnceLock::new(),
    }
}

#[salsa::tracked(returns(ref), no_eq)]
fn standards(_db: &dyn salsa::Database) -> BTreeMap<&'static str, OnceLock<Parsed>> {
    STANDARD_LIBRARY
        .iter()
        .map(|m| (m.name, OnceLock::new()))
        .collect()
}

pub(super) fn embedded<'db>(db: &'db dyn salsa::Database, module: &StandardModule) -> &'db Parsed {
    standards(db)[module.name].get_or_init(|| Parsed {
        file: naktam_syntax::parse(module.source),
        qualified: OnceLock::new(),
    })
}

impl Parsed {
    pub(super) fn reuse(
        &self,
        ns: &str,
        names: &Exports,
        imports: &BTreeMap<String, Exports>,
        base: usize,
    ) -> Option<Vec<Item>> {
        let saved = self.qualified.get()?;
        if saved.namespace != ns || &saved.names != names || &saved.imports != imports {
            return None;
        }
        let delta = base.checked_signed_diff(saved.base)?;
        let mut items = saved.items.clone();
        if delta != 0 {
            for item in &mut items {
                naktam_elab::relocate::translate(item, delta)?;
            }
        }
        Some(items)
    }

    pub(super) fn remember(&self, ns: &str, resolver: &Resolver<'_>, base: usize, items: &[Item]) {
        self.qualified.get_or_init(|| Qualified {
            namespace: ns.into(),
            names: resolver.names.clone(),
            imports: resolver.imports().clone(),
            base,
            items: items.to_vec(),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "set CENSUS_SERIES to source paths, optionally CENSUS_LIBRARY=NAME=DIR"]
    fn linked_series() -> anyhow::Result<()> {
        let mut libs = Libraries::default();
        if let Ok(spec) = std::env::var("CENSUS_LIBRARY") {
            let (name, root) = spec
                .split_once('=')
                .ok_or_else(|| anyhow::anyhow!("expected CENSUS_LIBRARY=NAME=DIR"))?;
            libs.add(name, std::path::Path::new(root))?;
        }
        let mut warm = DiskProject::default();
        for path in std::env::split_paths(&std::env::var_os("CENSUS_SERIES").expect("paths")) {
            let text = std::fs::read_to_string(&path)?;
            let label = path.to_str().expect("UTF-8 path");
            let mut cold = DiskProject::single();
            let fresh = cold.load(label, text.clone(), libs.clone());
            let current = warm.load(label, text, libs.clone());
            assert_eq!(fresh.requirements, current.requirements);
            assert!(
                fresh.requirements.is_empty(),
                "expected source-only project"
            );
            let (expected, _) = fresh.link(&Default::default());
            let before = RESOLUTIONS.get();
            let (actual, _) = current.link(&Default::default());
            assert!(actual == expected, "different bundle for {label}");
            eprintln!(
                "{label}: resolved {} of {} files",
                RESOLUTIONS.get() - before,
                actual.files.len()
            );
        }
        Ok(())
    }

    // Resolve without reading or publishing any qualification, including
    // freshly parsing embedded sources. Compare the entire editor payload.
    fn compare(db: &Database, ws: Workspace, root: Source) -> bool {
        let actual = link(db, ws, root);
        let expected = bundle(db, ws.sources(db), ws.libraries(db), "Main.nk", root, false);
        assert_eq!(*actual, expected);
        let analysis = analyze_bundle(&expected, naktam_verify::analyze);
        assert_eq!(check_project(db, ws, root), &analysis);
        analysis.errors.is_empty()
    }

    #[test]
    fn moved_and_reordered_modules_preserve_patterns_and_editor_sites() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, BTreeMap::new());
        ws.put(
            &mut db,
            "Lib.nk".into(),
            r#"Token ::= { Mark : Token; }
id : @{id : Type} -> id -> id
id = (x : id) => x
read : Token -> Nat
read = \{ Mark => { x : Nat = id 3; x }; }
{ Token, Mark, read, extra = read Mark }"#
                .into(),
            vec![],
        );
        ws.put(
            &mut db,
            "Use.nk".into(),
            r#"!{ L = "Lib.nk" }
extract : L.Token -> Nat
extract = \{ L.Mark => L.extra; }
{ extract }"#
                .into(),
            vec![],
        );
        let a = r#"!{ S = "Std/Nat.nk", U = "Use.nk", L = "Lib.nk" }
main = S.succ (U.extract L.Mark)"#;
        let b = r#"!{ L = "Lib.nk", U = "Use.nk", S = "Std/Nat.nk" }
main = S.succ (U.extract L.Mark)"#;
        let root = ws.put(&mut db, "Main.nk".into(), a.into(), vec![]);
        for source in [a.to_owned(), format!("-- λ\n{a}"), b.into(), a.into()] {
            root.edit(&mut db, source);
            assert!(compare(&db, ws, root));
        }
    }

    #[test]
    fn replaced_reexports_and_open_imports_do_not_keep_old_targets() {
        for use_text in [
            "!{ M = \"Mid.nk\" }\ny = M.x\n{ y }",
            "!{ {...} = \"Mid.nk\" }\ny = x\n{ y }",
        ] {
            let mut db = Database::default();
            let ws = Workspace::new(&db, BTreeMap::new());
            ws.put(
                &mut db,
                "Lib.nk".into(),
                "a = 1\nb = 2\n{ a, b }".into(),
                vec![],
            );
            let mid = ws.put(&mut db, "Mid.nk".into(), String::new(), vec![]);
            ws.put(&mut db, "Use.nk".into(), use_text.into(), vec![]);
            let root = ws.put(
                &mut db,
                "Main.nk".into(),
                "!{ U = \"Use.nk\" }\np : U.y === 1\np = Refl".into(),
                vec![],
            );
            for (exports, valid) in [
                ("x = L.a", true),
                ("x = L.b", false),
                ("other = L.a", false),
                ("x = L.a", true),
            ] {
                mid.edit(&mut db, format!("!{{ L = \"Lib.nk\" }}\n{{ {exports} }}"));
                assert_eq!(compare(&db, ws, root), valid);
            }
        }
    }

    #[test]
    fn artifact_shapes_are_bound_before_reusing_a_transitive_consumer() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, BTreeMap::new());
        ws.put(
            &mut db,
            "Typed.nk".into(),
            r#"!{ O = "Std/Object.nk", cc : O.StoreRef = "input:tools#cc" }
{ cc }"#
                .into(),
            vec![],
        );
        ws.put(
            &mut db,
            "Use.nk".into(),
            "!{ T = \"Typed.nk\" }\ntool = T.cc\n{ tool }".into(),
            vec![],
        );
        let key = "input:tools#cc".to_string();
        let root = ws.put(
            &mut db,
            "Main.nk".into(),
            "!{ U = \"Use.nk\" }\nmain = pure { default = U.tool }".into(),
            vec![],
        );
        for name in [Some("out"), Some("dev"), None, Some("out")] {
            let stores = name
                .map(|n| (key.clone(), naktam_core::StoreInput::Selected(n.into())))
                .into_iter()
                .collect();
            root.update_shape(&mut db, vec![key.clone()], stores);
            assert_eq!(compare(&db, ws, root), name.is_some());
        }
    }
}
