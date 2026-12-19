mod project;
use naktam_core::{Diagnostic, Program};
pub use project::*;
use salsa::Setter;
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
}
impl Source {
    pub fn edit(self, db: &mut Database, text: String) {
        self.set_text(db).to(text);
    }
}
#[salsa::tracked(returns(ref))]
pub fn parse(db: &dyn salsa::Database, src: Source) -> Result<naktam_syntax::File, Diagnostic> {
    naktam_syntax::parse(src.text(db))
}
#[salsa::tracked(returns(ref))]
pub fn analyze(db: &dyn salsa::Database, src: Source) -> Result<Program, Diagnostic> {
    naktam_elab::elaborate(
        parse(db, src).as_ref().map_err(Clone::clone)?,
        src.keys(db).clone(),
    )
}
pub fn compile(text: String, keys: Vec<String>) -> anyhow::Result<Program> {
    let db = Database::default();
    let src = Source::new(&db, text, keys);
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
        a.edit(&mut db, "main = |{ None => 1; }".into());
        assert!(analyze(&db, a).is_err());
        assert_eq!(analyze(&db, b), &initial);
        a.edit(&mut db, "main = 2".into());
        assert_eq!(analyze(&db, a), &initial);
    }
}
