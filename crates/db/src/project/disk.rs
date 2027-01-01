use super::*;

/// A single root and tracked link key, even across distinct disk clients.
/// Neither open buffers nor concrete input identities enter this database.
pub struct DiskProject {
    db: Database,
    ws: Workspace,
    entry: Source,
    retired: bool,
}

impl Default for DiskProject {
    fn default() -> Self {
        let db = Database::default();
        let ws = Workspace::new(&db, BTreeMap::new());
        let entry = Source::new(&db, String::new(), vec![]);
        Self {
            db,
            ws,
            entry,
            retired: false,
        }
    }
}

impl DiskProject {
    /// One-off commands never use an imported module a second time.
    pub fn single() -> Self {
        let mut project = Self::default();
        project.ws.set_single(&mut project.db).to(true);
        project
    }

    /// Resolve membership from scratch. Reuse only inputs at the same path
    /// after reading the current bytes. Binding remains the caller's job.
    pub fn load(&mut self, path: &str, text: String, libraries: Libraries) -> DiskEntry<'_> {
        // Salsa retains inputs even after removal from the map. Do not
        // accumulate inactive graphs. The verifier's checkpoint is separate.
        if self.retired {
            *self = if self.ws.single(&self.db) {
                Self::single()
            } else {
                Self::default()
            };
        }
        self.ws.update_libraries(&mut self.db, libraries);
        self.entry.edit(&mut self.db, text);
        let (requirements, retired) =
            self.ws
                .discover(&mut self.db, path, &BTreeSet::new(), Some(self.entry));
        self.retired = retired;
        DiskEntry {
            project: self,
            requirements,
        }
    }
}

/// A single discovery result. The caller must bind its requirements before
/// linking; starting another discovery cannot silently replace this entry.
pub struct DiskEntry<'a> {
    project: &'a mut DiskProject,
    pub requirements: Vec<naktam_syntax::Import>,
}

impl<'a> DiskEntry<'a> {
    pub fn link(self, inputs: &lock::Objects) -> (&'a Bundle, &'a Libraries) {
        let DiskProject { db, ws, entry, .. } = self.project;
        entry.update_inputs(db, inputs);
        (link(db, *ws, *entry), ws.libraries(db))
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static LINKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn identical_editor_text_preserves_link_but_reloads_dependencies() {
        let dir = tempfile::tempdir().unwrap();
        let dep = dir.path().join("Lib.nk");
        let path = dir.path().join("Main.nk").to_str().unwrap().to_owned();
        let text = "!{ L = \"Lib.nk\" }\nx : Nat\nx = L.value";
        let mut db = Database::default();
        let ws = Workspace::new(&db, BTreeMap::new());
        let root = ws.put(&mut db, path.clone(), text.into(), vec![]);
        let open = BTreeSet::from([path.clone()]);
        fs::write(&dep, "{ value = 1 }").unwrap();
        ws.load(&mut db, &path, &open);
        link(&db, ws, root).verify().unwrap();
        let before = LINKS.get();
        root.edit(&mut db, text.into());
        ws.load(&mut db, &path, &open);
        link(&db, ws, root).verify().unwrap();
        assert_eq!(LINKS.get(), before);
        fs::write(dep, "{ value = True }").unwrap();
        root.edit(&mut db, text.into());
        ws.load(&mut db, &path, &open);
        assert!(link(&db, ws, root).verify().is_err());
        assert_eq!(LINKS.get(), before + 1);
    }

    #[test]
    fn disk_entry_rebuilds_membership_when_the_old_root_becomes_an_import() {
        let dir = tempfile::tempdir().unwrap();
        let path = |name: &str| dir.path().join(name).to_str().unwrap().to_owned();
        let a = path("A.nk");
        let b = path("B.nk");
        let leaf = path("Leaf.nk");
        let mut project = DiskProject::default();
        fs::write(&leaf, "{ n = 1 }").unwrap();
        let first = project.load(
            &a,
            r#"!{ L = "Leaf.nk" }
{ n = L.n }"#
                .into(),
            Libraries::default(),
        );
        assert!(first.link(&Default::default()).0.program.is_ok());
        fs::write(&a, "{ n = 2 }").unwrap();
        let entry = "!{ A = \"A.nk\" }\nmain = A.n";
        let second = project.load(&b, entry.into(), Libraries::default());
        assert_eq!(second.link(&Default::default()).0.files[0].path, b);
        assert_eq!(project.entry.text(&project.db), entry);
        let files = project.ws.sources(&project.db);
        assert!(!files.contains_key(&leaf));
        assert!(files[&a] != project.entry);
        assert!(project.retired);
    }

    // Independent fresh workspace using the editor path without open buffers.
    fn compare(
        project: &mut DiskProject,
        path: &str,
        text: &str,
        libs: Libraries,
        inputs: &lock::Objects,
    ) -> Bundle {
        let mut db = Database::default();
        let ws = Workspace::with_libraries(&mut db, libs.clone());
        let root = ws.put(&mut db, path.into(), text.into(), vec![]);
        let requirements = ws.load(&mut db, path, &BTreeSet::new());
        root.update_inputs(&mut db, inputs);
        let expected = link(&db, ws, root);
        let loaded = project.load(path, text.into(), libs.clone());
        assert_eq!(loaded.requirements, requirements);
        let (actual, current) = loaded.link(inputs);
        assert_eq!(current, &libs);
        assert_eq!(actual, expected);
        actual.clone()
    }

    #[test]
    fn unchanged_disk_entry_hits_but_edits_misses_and_recovery_match_fresh() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("Main.nk");
        let dep = dir.path().join("Lib.nk");
        let mut project = DiskProject::default();
        let text = "!{ L = \"Lib.nk\" }\nlemma : L.n === 1\nlemma = Refl";
        let mut check = |name: &std::path::Path| {
            compare(
                &mut project,
                name.to_str().unwrap(),
                text,
                Libraries::default(),
                &Default::default(),
            )
        };
        fs::write(&dep, "{ n = 1 }").unwrap();
        check(&path).verify().unwrap();
        let before = LINKS.get();
        check(&path).verify().unwrap();
        assert_eq!(LINKS.get(), before + 1, "only the fresh control relinks");
        check(&dir.path().join("Other.nk")).verify().unwrap();
        for bad in ["{ n = 2 }", "{ n =   }", "{ x = 1 }"] {
            fs::write(&dep, bad).unwrap();
            assert!(check(&path).verify().is_err());
        }
        fs::remove_file(&dep).unwrap();
        assert!(check(&path).program.is_err());
        fs::write(&dep, "-- moved\n{ n = 1 }").unwrap();
        check(&path).verify().unwrap();
        assert!(!project.retired);
    }

    #[test]
    fn disk_library_remaps_and_symbolic_shapes_relink_even_with_unchanged_text() {
        let mut project = DiskProject::default();
        let dirs = [tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap()];
        for (n, dir) in dirs.iter().enumerate() {
            fs::write(dir.path().join("Lib.nk"), format!("{{ n = {n} }}")).unwrap();
            let mut libs = Libraries::default();
            libs.add("Example", dir.path()).unwrap();
            let b = compare(
                &mut project,
                "Main.nk",
                "!{ L = \"Example/Lib.nk\" }\nlemma : L.n === 0\nlemma = Refl",
                libs,
                &Default::default(),
            );
            assert_eq!(b.verify().is_ok(), n == 0);
        }
        use lock::Object::*;
        let text = r#"!{ note : Ref (Text) = "doc" }
main = pure { default = note }"#;
        for object in [
            Some(Store("first".into())),
            Some(Store("second".into())),
            Some(Output {
                drv: "item".into(),
                name: "doc".into(),
            }),
            Some(Drv("item".into())),
            None,
        ] {
            let inputs = object.map(|obj| ("doc".into(), obj)).into_iter().collect();
            compare(&mut project, "Main.nk", text, Libraries::default(), &inputs);
        }
    }
}
