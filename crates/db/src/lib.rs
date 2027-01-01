mod libraries;
pub mod lock;
pub mod packages;
pub use libraries::{Libraries, file_uri, local_path};
mod project;
mod stdlib;
use naktam_core::{Diagnostic, Program};
pub use project::*;
use salsa::Setter;
pub use stdlib::{STANDARD_LIBRARY, StandardModule, standard_module};
#[salsa::db]
#[derive(Clone, Default)]
pub struct Database {
    storage: salsa::Storage<Self>,
}
#[salsa::db]
impl salsa::Database for Database {}
#[salsa::input]
pub struct Source {
    #[returns(ref)]
    pub text: String,
    #[returns(ref)]
    pub keys: Vec<String>,
    #[default]
    #[returns(ref)]
    pub stores: naktam_core::Stores,
}
impl Source {
    pub fn edit(self, db: &mut Database, text: String) {
        // A new editor version need not change the parser input. Discovery
        // and symbolic binding still refresh independently of this write.
        if self.text(db) != &text {
            self.set_text(db).to(text);
        }
    }
    pub fn update_inputs(self, db: &mut Database, inputs: &lock::Objects) {
        let stores = inputs
            .iter()
            .filter_map(|(key, obj)| Some((key.clone(), obj.store_input()?)))
            .collect();
        self.update_shape(db, inputs.keys().cloned().collect(), stores);
    }
    pub fn update_keys(self, db: &mut Database, keys: Vec<String>) {
        self.update_shape(db, keys, Default::default());
    }
    pub fn update_shape(self, db: &mut Database, keys: Vec<String>, stores: naktam_core::Stores) {
        if self.keys(db) != &keys {
            self.set_keys(db).to(keys);
        }
        if self.stores(db) != &stores {
            self.set_stores(db).to(stores);
        }
    }
}
pub fn parse(db: &dyn salsa::Database, src: Source) -> &Result<naktam_syntax::File, Diagnostic> {
    &project::parsed(db, src).file
}
#[salsa::tracked(returns(ref))]
pub fn analyze(db: &dyn salsa::Database, src: Source) -> Result<Program, Diagnostic> {
    project::bundle(
        db,
        &Default::default(),
        &Libraries::default(),
        "<input>",
        src,
        false,
    )
    .program
}
pub fn compile(text: String, keys: Vec<String>) -> anyhow::Result<Program> {
    let db = Database::default();
    let src = Source::new(&db, text, keys);
    analyze(&db, src).clone().map_err(anyhow::Error::new)
}

/// Link a standalone source against only the symbolic shape of its pins.
pub fn compile_with_inputs(text: String, inputs: &lock::Objects) -> anyhow::Result<Program> {
    let mut db = Database::default();
    let src = Source::new(&db, text, vec![]);
    src.update_inputs(&mut db, inputs);
    analyze(&db, src).clone().map_err(anyhow::Error::new)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn edits_invalidate_only_the_affected_document() {
        let mut db = Database::default();
        let a = Source::new(&db, "main = 1".into(), vec![]);
        let b = Source::new(&db, "main = 2".into(), vec![]);
        let initial = analyze(&db, b).clone();
        assert!(analyze(&db, a).is_ok());
        a.edit(&mut db, "main = |{ Nothing => 1; }".into());
        assert!(analyze(&db, a).is_err());
        assert_eq!(analyze(&db, b), &initial);
        a.edit(&mut db, "main = 2".into());
        assert_eq!(analyze(&db, a), &initial);
    }
}
