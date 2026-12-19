use std::{fmt, ops::Range};

/// Half-open UTF-8 byte range in the original Naktam document.
pub type Span = Range<usize>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Option<Span>,
    pub message: String,
    /// Local context and expected type, only for an editor hole.
    pub goal: Option<String>,
}
impl Diagnostic {
    pub fn new(span: impl Into<Option<Span>>, message: impl Into<String>) -> Self {
        Self {
            span: span.into(),
            message: message.into(),
            goal: None,
        }
    }
    pub fn render(&self, path: &str, text: &str) -> String {
        let Some(span) = &self.span else {
            return format!("{path}: {}", self.message);
        };
        let before = &text[..span.start];
        let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
        let prefix = before.rsplit('\n').next().unwrap();
        let col = prefix.chars().count() + 1;
        let source = text[span.start - prefix.len()..]
            .split('\n')
            .next()
            .unwrap()
            .trim_end_matches('\r');
        let indent: String = prefix
            .chars()
            .map(|c| if c == '\t' { c } else { ' ' })
            .collect();
        let width = text[span.clone()]
            .split('\n')
            .next()
            .unwrap()
            .chars()
            .count()
            .max(1);
        format!(
            "{path}:{line}:{col}: {}\n  {source}\n  {indent}{}",
            self.message,
            "^".repeat(width)
        )
    }
}
impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}
impl std::error::Error for Diagnostic {}
