use std::{borrow::Cow, fmt, ops::Range};

/// Half-open UTF-8 byte range in the original Naktam document.
pub type Span = Range<usize>;

// Leave room in an 8 KiB CLI diagnostic for the path, location, excerpt
// and underline. These are byte limits, not source or editor columns.
const MESSAGE: usize = 6144;
const EXCERPT: usize = 512;

fn bounded(s: &str) -> Cow<'_, str> {
    if s.len() <= MESSAGE {
        return Cow::Borrowed(s);
    }
    const NOTE: &str = "\n… [truncated; use check --verbose] …\n";
    let end = s.floor_char_boundary(MESSAGE - NOTE.len() - EXCERPT);
    let tail = s.ceil_char_boundary(s.len() - EXCERPT);
    Cow::Owned(format!("{}{NOTE}{}", &s[..end], &s[tail..]))
}

/// Nominal search keys, not reduced types. Only the linker can tell
/// whether two qualified names are instances of the same package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MissingDictionary {
    pub expected: String,
    /// One visible implementation per otherwise matching interface head.
    pub candidates: Vec<(String, String)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Option<Span>,
    pub message: String,
    /// Local context and expected type, only for an editor hole.
    pub goal: Option<String>,
    /// Expected and actual global heads at the first differing type position.
    /// Retained separately from the bounded display text for the linker.
    pub conflicting_globals: Option<Box<[String; 2]>>,
    /// The unsatisfied request and its failed prerequisites, restricted to
    /// those with a visible candidate under a different package key.
    pub missing_dictionaries: Box<[MissingDictionary]>,
}
impl Diagnostic {
    pub fn new(span: impl Into<Option<Span>>, message: impl Into<String>) -> Self {
        Self {
            span: span.into(),
            message: message.into(),
            goal: None,
            conflicting_globals: None,
            missing_dictionaries: Box::default(),
        }
    }
    pub fn brief_message(&self) -> Cow<'_, str> {
        bounded(&self.message)
    }
    pub fn limit(&mut self) {
        if let Cow::Owned(message) = self.brief_message() {
            self.message = message;
        }
        if let Some(goal) = &mut self.goal
            && let Cow::Owned(short) = bounded(goal)
        {
            *goal = short;
        }
    }
    pub fn render(&self, path: &str, text: &str) -> String {
        self.render_with_detail(path, text, false)
    }
    pub fn render_with_detail(&self, path: &str, text: &str, verbose: bool) -> String {
        let message = if verbose {
            Cow::Borrowed(self.message.as_str())
        } else {
            self.brief_message()
        };
        let path = if !verbose && path.len() > EXCERPT {
            Cow::Owned(format!(
                "…{}",
                &path[path.ceil_char_boundary(path.len() - EXCERPT)..]
            ))
        } else {
            Cow::Borrowed(path)
        };
        let Some(span) = &self.span else {
            return format!("{path}: {message}");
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
        // Crop around the span, not the start of a long line. Do not
        // change the original span (the LSP needs it for UTF-16 positions).
        let at = prefix.len().min(source.len());
        let (start, end) = if !verbose && source.len() > EXCERPT {
            let start = at.saturating_sub(EXCERPT / 3).min(source.len() - EXCERPT);
            (
                source.ceil_char_boundary(start),
                source.floor_char_boundary(start + EXCERPT),
            )
        } else {
            (0, source.len())
        };
        let left = if start > 0 { "…" } else { "" };
        let right = if end < source.len() { "…" } else { "" };
        let indent: String = left
            .chars()
            .chain(source[start..at].chars())
            .map(|c| if c == '\t' { c } else { ' ' })
            .collect();
        let width = source[at..end.min(at + span.len())].chars().count().max(1);
        format!(
            "{path}:{line}:{col}: {message}\n  {left}{}{right}\n  {indent}{}",
            &source[start..end],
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
