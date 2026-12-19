use naktam_core::Diagnostic;
use std::fmt;
#[derive(Debug)]
pub(super) struct Errors(pub Vec<Diagnostic>);
impl fmt::Display for Errors {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for d in &self.0 {
            writeln!(f, "{d}")?
        }
        Ok(())
    }
}
impl std::error::Error for Errors {}

/// Shared by the CLI, plugin and language server, including front-end errors.
pub fn diagnostics(error: anyhow::Error) -> Vec<Diagnostic> {
    match error.downcast::<Errors>() {
        Ok(errors) => errors.0,
        Err(err) => vec![
            err.downcast::<Diagnostic>()
                .unwrap_or_else(|e| Diagnostic::new(None, format!("{e:#}"))),
        ],
    }
}
