mod diagnostic;
pub mod operator;
use anyhow::{Result, bail, ensure};
pub use diagnostic::{Diagnostic, MissingDictionary, Span};
use operator::{Associativity, Operator};
use rowan::{GreenNode, GreenNodeBuilder, SyntaxKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct File {
    pub tree: GreenNode,
    pub exports: Fields,
    pub imports: Vec<Import>,
    pub items: Vec<Item>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    /// A source module's dotted path or an `input:` namespace. Individual
    /// artifact imports leave this empty.
    pub name: String,
    /// A namespace, `_`, or a flat pattern over the public export names.
    pub binding: Pattern,
    /// An individual artifact imported from the project lock, if present.
    pub artifact: Option<ArtifactImport>,
    pub span: Span,
}
impl Import {
    pub fn input_namespace(&self) -> Option<&str> {
        self.name.strip_prefix("input:")
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArtifactImport {
    pub local: String,
    pub key: String,
    /// Namespace projections infer the reference type from the input shape.
    pub ty: Option<Expr>,
}
impl ArtifactImport {
    /// Discovery and linking must agree on the literal outer annotation.
    pub fn applied_type(&self) -> Option<&str> {
        let ExprKind::App(head, _) = &self.ty.as_ref()?.kind else {
            return None;
        };
        let ExprKind::Var(name) = &head.kind else {
            return None;
        };
        Some(name)
    }

    pub fn optional(&self) -> bool {
        self.applied_type() == Some("Maybe")
    }

    /// Dotted graph labels must not capture a qualified module reference.
    pub fn binder(&self) -> String {
        if self.ty.is_none() {
            format!("#artifact.{}", self.local)
        } else {
            self.local.clone()
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PatternField {
    pub label: String,
    pub span: Span,
    pub pattern: Pattern,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Pattern {
    pub name: String,
    pub span: Span,
    pub args: Vec<Pattern>,
    pub constructor: bool,
    /// Nonempty only for a source record, before expansion to constructors.
    pub fields: Vec<PatternField>,
    /// `...` binds the labels not selected by `fields`, once the row is known.
    pub rest: Option<Span>,
}
impl Pattern {
    pub fn variable(name: String, span: Span) -> Self {
        Self {
            name,
            span,
            args: vec![],
            constructor: false,
            fields: vec![],
            rest: None,
        }
    }
    pub fn is_record(&self) -> bool {
        !self.fields.is_empty() || self.rest.is_some()
    }
    pub fn opens_fields(&self) -> bool {
        self.rest.is_some()
            || self.fields.iter().any(|f| f.pattern.opens_fields())
            || self.args.iter().any(Self::opens_fields)
    }
    fn projections_only(&self) -> bool {
        !self.constructor && self.fields.iter().all(|f| f.pattern.projections_only())
    }
    pub fn bindings(&self, names: &mut Vec<String>) {
        if !self.is_record() && !self.constructor && self.name != "_" {
            names.push(self.name.clone());
        }
        for field in &self.fields {
            field.pattern.bindings(names);
        }
        for p in &self.args {
            p.bindings(names);
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Item {
    pub kind: ItemKind,
    pub name_span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ItemKind {
    Signature(String, Expr),
    Def(String, Expr),
    Data(String, Vec<String>, Fields),
}
pub type Fields = Vec<(String, Expr)>;
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BindingKind {
    Value,
    Monadic,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BlockBinding {
    pub kind: BindingKind,
    pub name: String,
    pub annotation: Option<Expr>,
    pub value: Expr,
    pub name_span: Span,
    pub operator_span: Span,
    pub span: Span,
}
impl BlockBinding {
    pub fn binds_name(&self) -> bool {
        self.kind == BindingKind::Value || self.name != "_"
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Mode {
    Explicit,
    Implicit,
    Evidence,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Expr {
    pub kind: ExprKind,
    /// Bare spelling before qualification, if `...` might bind it locally.
    pub local_candidate: Option<Box<str>>,
    /// Lambda/Pi parameter and the optional enclosing let or constructor name.
    pub binder: Option<Span>,
    pub binding: Option<Span>,
    pub span: Option<Span>,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LambdaBinder {
    Name(String),
    /// A single record arm with no constructor tests, including hidden binders.
    Record(Box<Pattern>),
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExprKind {
    Var(String),
    Num(String),
    Text(String),
    Concat(Vec<Expr>),
    Hole,
    Lambda(Mode, LambdaBinder, Option<Box<Expr>>, Box<Expr>),
    Pi(Mode, String, Box<Expr>, Box<Expr>),
    App(Box<Expr>, Box<Expr>),
    Match(Vec<(Pattern, Expr)>),
    Block(Vec<BlockBinding>, Box<Expr>),
    /// Explicit `@{value}` or `?{value}` in application position.
    Selection(Mode, Box<Expr>),
    Record(bool, Fields),
    List(Vec<Expr>),
    Field(Box<Expr>, String),
    Lookup(Box<Expr>, Box<Expr>),
}
use ExprKind::*;
impl From<ExprKind> for Expr {
    fn from(kind: ExprKind) -> Self {
        Self {
            kind,
            span: None,
            local_candidate: None,
            binder: None,
            binding: None,
        }
    }
}
impl ExprKind {
    fn at(self, span: Span) -> Expr {
        Expr {
            kind: self,
            local_candidate: None,
            binder: None,
            binding: None,
            span: Some(span),
        }
    }
}
impl Expr {
    pub fn app(self, arg: Expr) -> Expr {
        App(Box::new(self), Box::new(arg)).into()
    }
}
#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    at: usize,
    kind: u16,
}
// Leave 1 for arrows, below even `$`.
const APPLICATION: u8 = 10 + 2;
fn hidden_mode(marker: &str) -> Mode {
    if marker == "@{" {
        Mode::Implicit
    } else {
        Mode::Evidence
    }
}
/// Dynamic record labels can contain punctuation that source bindings cannot.
pub fn binding_name(s: &str) -> bool {
    s != "_"
        && ident(s)
        && (s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || operator::by_identifier(s).is_some())
}
fn ident(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}
/// One literal directory or filename stem, never an operator or a path.
pub fn module_component(s: &str) -> bool {
    ident(s) && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}
pub fn provider_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('-')
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
}
fn lex(src: &str, base: usize) -> Result<Vec<Token<'_>>> {
    let mut ts = vec![];
    let mut i = 0;
    while i < src.len() {
        let s = &src[i..];
        let b = s.as_bytes()[0];
        let at = i;
        let kind = if s.starts_with("--") {
            i += s.find('\n').unwrap_or(s.len());
            1
        } else if b.is_ascii_whitespace() {
            i += s.bytes().take_while(u8::is_ascii_whitespace).count();
            1
        } else if b == b'_'
            && let Some(name) = operator::prefix(s)
        {
            i += name.len();
            2
        } else if b.is_ascii_alphabetic() || b == b'_' {
            i += s
                .bytes()
                .take_while(|x| x.is_ascii_alphanumeric() || *x == b'_')
                .count();
            2
        } else if b.is_ascii_digit() {
            i += s.bytes().take_while(u8::is_ascii_digit).count();
            3
        } else if b == b'"' {
            let q = if s.starts_with("\"\"\"") { 3 } else { 1 };
            i += q;
            loop {
                ensure!(
                    i < src.len(),
                    Diagnostic::new(base + at..base + src.len(), "unterminated text")
                );
                if src[i..].starts_with(&s[..q]) {
                    i += q;
                    break;
                }
                if q == 1 && src.as_bytes()[i] == b'\\' {
                    i += 1;
                    ensure!(
                        i < src.len(),
                        Diagnostic::new(base + i - 1..base + i, "incomplete escape")
                    );
                }
                i += src[i..].chars().next().unwrap().len_utf8();
            }
            4
        } else if let Some(op) = ["...", "::=", "=>", "->", "<-", "@{", "?{", "\\{", "!{"]
            .into_iter()
            .find(|op| s.starts_with(op))
            .or_else(|| operator::prefix(s))
        {
            i += op.len();
            5
        } else {
            ensure!(
                b"(){}[]:;=,.?".contains(&b),
                Diagnostic::new(
                    base + i..base + i + s.chars().next().unwrap().len_utf8(),
                    if b.is_ascii_punctuation() {
                        "unsupported operator or punctuation"
                    } else {
                        "invalid character"
                    }
                )
            );
            i += 1;
            5
        };
        ts.push(Token {
            text: &src[at..i],
            at: base + at,
            kind,
        });
    }
    ts.push(Token {
        text: "",
        at: base + i,
        kind: 0,
    });
    Ok(ts)
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum PatternSite {
    Head,
    Argument,
    Field,
}
struct Parser<'a> {
    ts: Vec<Token<'a>>,
    delimiters: usize,
    in_field_type: bool,
    i: usize,
    b: GreenNodeBuilder<'static>,
    depth: usize,
    end: usize,
}
impl<'a> Parser<'a> {
    fn new(src: &'a str, base: usize) -> Result<Self> {
        let mut p = Self {
            ts: lex(src, base)?,
            delimiters: 0,
            in_field_type: false,
            end: base,
            i: 0,
            b: GreenNodeBuilder::new(),
            depth: 0,
        };
        p.b.start_node(SyntaxKind(10));
        p.trivia();
        Ok(p)
    }
    fn trivia(&mut self) {
        while self.ts[self.i].kind == 1 {
            self.b.token(SyntaxKind(1), self.peek());
            self.i += 1;
        }
    }
    fn peek(&self) -> &'a str {
        self.ts[self.i].text
    }
    fn next(&self) -> &str {
        self.ts[self.i + 1..]
            .iter()
            .find(|t| t.kind != 1)
            .map_or("", |t| t.text)
    }
    fn at(&self) -> usize {
        self.ts[self.i].at
    }
    fn token_span(&self) -> Span {
        self.at()..self.at() + self.peek().len()
    }
    fn error(&self, err: anyhow::Error) -> Diagnostic {
        err.downcast()
            .unwrap_or_else(|e| Diagnostic::new(self.token_span(), e.to_string()))
    }
    fn bump(&mut self) -> &'a str {
        let t = self.ts[self.i];
        match t.text {
            "(" | "[" | "{" | "!{" | "@{" | "?{" | "\\{" => self.delimiters += 1,
            ")" | "]" | "}" => self.delimiters = self.delimiters.saturating_sub(1),
            _ => (),
        }
        self.end = t.at + t.text.len();
        self.b.token(SyntaxKind(t.kind), t.text);
        self.i += 1;
        self.trivia();
        t.text
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.peek() == s {
            self.bump();
            true
        } else {
            false
        }
    }
    fn need(&mut self, s: &str) -> Result<()> {
        ensure!(self.eat(s), "expected {s}, got {:?}", self.peek());
        Ok(())
    }
    fn name(&mut self) -> Result<String> {
        ensure!(ident(self.peek()), "expected identifier");
        Ok(self.bump().into())
    }
    fn imports(&mut self) -> Result<Vec<Import>> {
        let mut imports = vec![];
        if self.eat("!{") {
            while !self.eat("}") {
                // Export names are static references, not runtime values.
                // Even an uppercase rename is a binding, never a constructor test.
                if self.peek() == "{" {
                    let binding = self.record_pattern(Self::name_pattern)?;
                    self.need("=")?;
                    let path = self
                        .peek()
                        .strip_prefix('"')
                        .and_then(|s| s.strip_suffix(".nk\""));
                    let Some(path) = path else {
                        bail!("expected a quoted .nk module path")
                    };
                    let span = self.token_span();
                    ensure!(
                        path.split('/').all(module_component)
                            && !path.strip_prefix("Std/").is_some_and(|s| s.contains('/')),
                        "expected a relative module path with identifier components or Std/NAME.nk"
                    );
                    let name = path.replace('/', ".");
                    self.bump();
                    imports.push(Import {
                        name,
                        binding,
                        artifact: None,
                        span,
                    });
                } else {
                    let local_span = self.token_span();
                    let local = self.name()?;
                    let span = local_span;
                    if self.eat(":") {
                        let ty = self.field_type()?;
                        self.need("=")?;
                        let key = self
                            .peek()
                            .strip_prefix('"')
                            .and_then(|s| s.strip_suffix('"'))
                            .ok_or_else(|| anyhow::anyhow!("expected a quoted lock name"))?;
                        ensure!(
                            !key.is_empty()
                                && !key.starts_with('-')
                                && !key.contains(['=', '\r', '\n', '\0']),
                            "invalid artifact lock name"
                        );
                        self.bump();
                        imports.push(Import {
                            name: String::new(),
                            binding: Pattern::variable(local.clone(), span.clone()),
                            artifact: Some(ArtifactImport {
                                local,
                                key: key.into(),
                                ty: Some(ty),
                            }),
                            span,
                        });
                    } else {
                        let binding = Pattern::variable(local, span.clone());
                        self.need("=")?;
                        let span = self.token_span();
                        let quoted = self
                            .peek()
                            .strip_prefix('"')
                            .and_then(|s| s.strip_suffix('"'));
                        let name = if let Some(body) = quoted.and_then(|s| s.strip_prefix("input:"))
                        {
                            let (origin, output) = body
                                .split_once('^')
                                .map_or((body, None), |(a, b)| (a, Some(b)));
                            let (alias, prefix) = origin
                                .split_once('#')
                                .map_or((origin, None), |(a, b)| (a, Some(b)));
                            ensure!(
                                provider_name(alias)
                                    && binding.name != "_"
                                    && prefix.is_none_or(|path| path.split('.').all(provider_name))
                                    && output
                                        .is_none_or(|name| !name.is_empty() && !name.contains('^')),
                                "expected a named input namespace: NAME = \"input:PROVIDER[#PREFIX][^OUTPUT]\""
                            );
                            format!("input:{body}")
                        } else if let Some(path) = quoted.and_then(|s| s.strip_suffix(".nk")) {
                            ensure!(
                                path.split('/').all(module_component)
                                    && !path.strip_prefix("Std/").is_some_and(|s| s.contains('/')),
                                "expected a relative module path with identifier components or Std/NAME.nk"
                            );
                            path.replace('/', ".")
                        } else {
                            bail!("expected a quoted .nk module path or input:PROVIDER")
                        };
                        self.bump();
                        imports.push(Import {
                            name,
                            binding,
                            artifact: None,
                            span,
                        });
                    }
                }
                if !self.eat(",") {
                    self.need("}")?;
                    break;
                }
            }
        }
        Ok(imports)
    }
    fn name_pattern(&mut self) -> Result<Pattern> {
        let span = self.token_span();
        Ok(Pattern::variable(self.name()?, span))
    }
    fn adjacent(&self) -> bool {
        self.i > 0 && self.ts[self.i - 1].kind != 1
    }
    fn top_boundary(&self) -> bool {
        if self.i == 0 || self.in_field_type {
            return false;
        }
        let newline = self.ts[self.i - 1].text.ends_with('\n');
        // A final record at column one is the module interface. Indented
        // record arguments and records inside delimiters remain expressions.
        (self.peek() == "{" && newline && self.delimiters == 0)
            || (ident(self.peek()) && (newline || matches!(self.next(), "=" | "<-" | ":" | "::=")))
    }
    fn infix(&self) -> Option<(&'static Operator, bool)> {
        // Look ahead before application: `x M.+ y` but `f M._+_`.
        if let [name, dot, symbol, ..] = &self.ts[self.i..]
            && name.kind == 2
            && dot.text == "."
            && symbol.kind == 5
        {
            return operator::by_symbol(symbol.text).map(|op| (op, true));
        }
        operator::by_symbol(self.peek()).map(|op| (op, false))
    }
    fn field_type(&mut self) -> Result<Expr> {
        let outer = self.in_field_type;
        self.in_field_type = true;
        let ty = self.expr(0);
        self.in_field_type = outer;
        ty
    }
    fn expr(&mut self, min: u8) -> Result<Expr> {
        self.chain(min, None)
    }
    fn chain(&mut self, min: u8, parent: Option<&Operator>) -> Result<Expr> {
        let mut previous = None;
        self.b.start_node(SyntaxKind(12));
        self.depth += 1;
        ensure!(self.depth < 128, "expression nesting too deep");
        let start = self.at();
        let mut e = self.atom()?;
        let mut count = 0;
        loop {
            let s = self.peek();
            if s == "." {
                self.bump();
                let field = self.token_span();
                let name = self.name()?;
                let span = if operator::by_identifier(&name).is_some() {
                    field
                } else {
                    start..self.end
                };
                e = Field(Box::new(e), name).at(span)
            } else if s == "[" && self.adjacent() {
                self.bump();
                let key = self.expr(0)?;
                self.need("]")?;
                e = Lookup(Box::new(e), Box::new(key)).at(start..self.end);
            } else if let Some((op, qualified)) = self.infix() {
                let prec = op.precedence + 2;
                if prec < min {
                    break;
                }
                let qualifier = qualified.then(|| {
                    let span = self.token_span();
                    let name = self.bump();
                    self.bump();
                    Box::new(Var(name.into()).at(span))
                });
                for other in [previous, parent].into_iter().flatten() {
                    if other.precedence == op.precedence
                        && (other.associativity != op.associativity
                            || op.associativity == Associativity::None)
                    {
                        bail!(
                            "cannot chain `{}` and `{}` at precedence {}; use parentheses",
                            other.symbol,
                            op.symbol,
                            op.precedence
                        );
                    }
                }
                let head = match qualifier {
                    Some(q) => Field(q, op.identifier.into()),
                    None => Var(op.identifier.into()),
                }
                .at(self.token_span());
                self.bump();
                let left = App(Box::new(head), Box::new(e)).at(start..self.end);
                ensure!(
                    !matches!(self.peek(), "" | ";" | "," | ")" | "]" | "}"),
                    "missing right operand for `{}`",
                    op.symbol
                );
                let right = self.chain(
                    prec + u8::from(op.associativity != Associativity::Right),
                    Some(op),
                )?;
                e = App(Box::new(left), Box::new(right)).at(start..self.end);
                previous = Some(op);
            } else {
                let prec = match s {
                    "->" | "=>" => 1,
                    "(" | "[" | "{" | "\\{" | "?" | "@{" | "?{" => APPLICATION,
                    _ if ident(s) || matches!(self.ts[self.i].kind, 3 | 4) => APPLICATION,
                    _ => break,
                };
                if prec < min || self.top_boundary() {
                    break;
                }
                if prec == APPLICATION {
                    let arg = if matches!(s, "@{" | "?{") {
                        let start = self.at();
                        self.bump();
                        let value = self.expr(0)?;
                        self.need("}")?;
                        Selection(hidden_mode(s), Box::new(value)).at(start..self.end)
                    } else {
                        self.expr(APPLICATION + 1)?
                    };
                    e = App(Box::new(e), Box::new(arg)).at(start..self.end)
                } else {
                    self.bump();
                    let r = Box::new(self.expr(1)?);
                    let binder = if s == "=>" { e.span.clone() } else { None };
                    e = match s {
                        "=>" => {
                            let Var(n) = e.kind else {
                                bail!(Diagnostic::new(e.span, "invalid lambda binder"))
                            };
                            Lambda(Mode::Explicit, LambdaBinder::Name(n), None, r)
                        }
                        "->" => Pi(Mode::Explicit, String::new(), Box::new(e), r),
                        _ => unreachable!(),
                    }
                    .at(start..self.end);
                    e.binder = binder;
                }
            }
            count += 1;
            ensure!(count <= 256, "expression chain too long");
        }
        self.depth -= 1;
        self.b.finish_node();
        Ok(e)
    }
    fn atom(&mut self) -> Result<Expr> {
        if let Some((op, _)) = self.infix() {
            bail!(
                "missing left operand for `{}`; use `{}` as a value",
                op.symbol,
                op.identifier
            );
        }
        let span = self.token_span();
        let t = self.peek();
        ensure!(!t.is_empty(), "expected expression");
        let k = self.ts[self.i].kind;
        self.bump();
        let binder = self.token_span();
        let kind = match t {
            "?" => Hole,
            "@{" | "?{" if self.hidden_record_pattern() => {
                let pattern = self.pattern(PatternSite::Field)?;
                ensure!(
                    pattern.projections_only(),
                    "hidden record binders cannot test constructors"
                );
                let ann = if self.eat(":") {
                    Some(Box::new(self.expr(0)?))
                } else {
                    None
                };
                self.need("}")?;
                self.need("=>")?;
                Lambda(
                    hidden_mode(t),
                    LambdaBinder::Record(Box::new(pattern)),
                    ann,
                    Box::new(self.expr(1)?),
                )
            }
            "@{" | "?{" => {
                let mode = hidden_mode(t);
                let name = if self.next() == ":" {
                    let n = self.name()?;
                    self.need(":")?;
                    Some(n)
                } else {
                    None
                };
                let arg = self.expr(0)?;
                self.need("}")?;
                if self.eat("=>") {
                    let (n, ann) = match name {
                        Some(n) => (n, Some(Box::new(arg))),
                        None => {
                            let Var(n) = arg.kind else {
                                bail!(Diagnostic::new(arg.span, "expected a hidden lambda binder"));
                            };
                            (n, None)
                        }
                    };
                    Lambda(mode, LambdaBinder::Name(n), ann, Box::new(self.expr(1)?))
                } else {
                    self.need("->")?;
                    ensure!(
                        mode == Mode::Evidence || name.is_some(),
                        "expected @{{name : type}}"
                    );
                    Pi(
                        mode,
                        name.unwrap_or_default(),
                        Box::new(arg),
                        Box::new(self.expr(1)?),
                    )
                }
            }
            "(" if ident(self.peek()) && self.next() == ":" => {
                let n = self.name()?;
                self.need(":")?;
                let a = Box::new(self.expr(0)?);
                self.need(")")?;
                if self.eat("=>") {
                    Lambda(
                        Mode::Explicit,
                        LambdaBinder::Name(n),
                        Some(a),
                        Box::new(self.expr(1)?),
                    )
                } else {
                    self.need("->")?;
                    Pi(Mode::Explicit, n, a, Box::new(self.expr(1)?))
                }
            }
            "(" => {
                let e = self.expr(0)?;
                self.need(")")?;
                return Ok(e);
            }
            "[" => {
                let mut xs = vec![];
                while !self.eat("]") {
                    xs.push(self.expr(0)?);
                    if !self.eat(",") {
                        self.need("]")?;
                        break;
                    }
                }
                List(xs)
            }
            "{" => self.braces()?,
            "\\{" => {
                let mut arms = vec![];
                while !self.eat("}") {
                    let pat = self.pattern(PatternSite::Head)?;
                    self.need("=>")?;
                    arms.push((pat, self.expr(0)?));
                    if !self.eat(";") {
                        self.need("}")?;
                        break;
                    }
                }
                ensure!(!arms.is_empty(), "empty match");
                // Keep projection-only binders usable on abstract rows and
                // polymorphic dictionary families, without inspecting their layout.
                if arms[0].0.is_record() && arms[0].0.projections_only() {
                    ensure!(arms.len() == 1, "unreachable arm after record binding");
                    let (pat, body) = arms.pop().unwrap();
                    Lambda(
                        Mode::Explicit,
                        LambdaBinder::Record(Box::new(pat)),
                        None,
                        Box::new(body),
                    )
                } else {
                    Match(arms)
                }
            }
            _ if ident(t) => Var(t.into()),
            _ if k == 3 => Num(t.into()),
            _ if k == 4 => text(t, span.start).map_err(|e| {
                e.downcast::<Diagnostic>()
                    .unwrap_or_else(|e| Diagnostic::new(span.clone(), e.to_string()))
            })?,
            _ => bail!(Diagnostic::new(span, format!("unexpected token {t:?}"))),
        };
        let mut expr = kind.at(span.start..self.end);
        if matches!(&expr.kind, Lambda(..) | Pi(..)) {
            expr.binder = Some(binder);
        }
        Ok(expr)
    }
    // Look past the complete pattern, not just its first nested record.
    // A hidden domain such as ?{{ p }} -> T is still an expression.
    fn hidden_record_pattern(&self) -> bool {
        if self.peek() != "{" {
            return false;
        }
        let mut tokens = self.ts[self.i..]
            .iter()
            .filter(|t| t.kind != 1)
            .map(|t| t.text);
        let mut depth = 0;
        while let Some(t) = tokens.next() {
            match t {
                "{" | "@{" | "?{" | "\\{" | "!{" => depth += 1,
                "}" => {
                    depth -= 1;
                    if depth == 0 {
                        return match tokens.next() {
                            Some(":") => true,
                            Some("}") => tokens.next() == Some("=>"),
                            _ => false,
                        };
                    }
                }
                _ => {}
            }
        }
        false
    }
    fn record_pattern(&mut self, child: fn(&mut Self) -> Result<Pattern>) -> Result<Pattern> {
        let start = self.at();
        self.need("{")?;
        let mut fields = vec![];
        let mut seen = std::collections::BTreeSet::new();
        ensure!(self.peek() != "}", "empty record pattern");
        let mut rest = None;
        loop {
            let span = self.token_span();
            if self.eat("...") {
                rest = Some(span);
                self.eat(",");
                ensure!(self.eat("}"), "`...` must be last in a record pattern");
                break;
            }
            let label = self.name()?;
            ensure!(
                label != "_",
                Diagnostic::new(span.clone(), "expected a field name")
            );
            ensure!(
                seen.insert(label.clone()),
                Diagnostic::new(
                    span.clone(),
                    format!("duplicate field `{label}` in record pattern")
                )
            );
            let pattern = if self.eat("=") {
                child(self)?
            } else {
                Pattern::variable(label.clone(), span.clone())
            };
            fields.push(PatternField {
                label,
                span,
                pattern,
            });
            if !self.eat(",") || self.peek() == "}" {
                self.need("}")?;
                break;
            }
        }
        Ok(Pattern {
            fields,
            rest,
            ..Pattern::variable(String::new(), start..self.end)
        })
    }
    fn pattern(&mut self, site: PatternSite) -> Result<Pattern> {
        ensure!(self.depth < 128, "pattern nesting too deep");
        self.depth += 1;
        let pat = if self.peek() == "{" {
            self.record_pattern(|p| p.pattern(PatternSite::Field))?
        } else if site != PatternSite::Head && self.eat("(") {
            let p = self.pattern(PatternSite::Head)?;
            self.need(")")?;
            p
        } else {
            let mut span = self.token_span();
            let mut name = self.name()?;
            while self.eat(".") {
                name += ".";
                name += &self.name()?;
                span.end = self.end;
            }
            let constructor = name != "_"
                && (site == PatternSite::Head
                    || (name.contains('.') && operator::by_identifier(&name).is_none())
                    || name.starts_with(char::is_uppercase));
            let mut args = vec![];
            if site != PatternSite::Argument {
                while !matches!(self.peek(), "=>" | ")" | "," | "}" | "") {
                    args.push(self.pattern(PatternSite::Argument)?);
                }
            }
            ensure!(
                constructor || args.is_empty(),
                "only constructors take pattern arguments"
            );
            Pattern {
                name,
                span,
                args,
                constructor,
                fields: vec![],
                rest: None,
            }
        };
        self.depth -= 1;
        Ok(pat)
    }
    fn braces(&mut self) -> Result<ExprKind> {
        let mut fields = vec![];
        let mut bindings = vec![];
        if self.eat("}") {
            return Ok(Record(false, fields));
        }
        ensure!(
            self.peek() != "?",
            "use ?{{...}} for automatic requirements"
        );
        let schema = self.next() == ":";
        loop {
            // After a semicolon, a final name is the result of the block.
            // Otherwise `{a}` and `{a, b = x}` are record literals.
            let pun = bindings.is_empty() && !schema && matches!(self.next(), "," | "}");
            if !ident(self.peek()) || !pun && !matches!(self.next(), "=" | "<-" | ":") {
                ensure!(fields.is_empty(), "expected record field");
                ensure!(self.peek() != "}", "missing final expression in block");
                let end = self.expr(0)?;
                self.eat(";");
                self.need("}")?;
                return Ok(Block(bindings, Box::new(end)));
            }
            let name_span = self.token_span();
            let name = self.name()?;
            let mut annotation = if self.eat(":") {
                Some(self.field_type()?)
            } else {
                None
            };
            let operator_span = self.token_span();
            let monadic = self.eat("<-");
            let mut value = if pun {
                Var(name.clone()).at(name_span.clone())
            } else if monadic || self.eat("=") {
                ensure!(
                    fields.is_empty() || (!schema && !monadic && annotation.is_none()),
                    Diagnostic::new(
                        operator_span.clone(),
                        "bindings are not record fields; use a semicolon block"
                    )
                );
                ensure!(
                    !monadic || !matches!(self.peek(), ";" | "}" | "," | ""),
                    "missing monadic initializer"
                );
                let value = self.expr(0)?;
                if fields.is_empty()
                    && (monadic
                        || annotation.is_some()
                        || !bindings.is_empty()
                        || self.peek() == ";")
                {
                    ensure!(
                        self.peek() != ",",
                        "bindings are not record fields; use a semicolon block"
                    );
                    self.need(";")?;
                    bindings.push(BlockBinding {
                        span: name_span.start..self.end,
                        name_span,
                        operator_span,
                        name,
                        annotation,
                        value,
                        kind: if monadic {
                            BindingKind::Monadic
                        } else {
                            BindingKind::Value
                        },
                    });
                    continue;
                }
                value
            } else {
                ensure!(
                    bindings.is_empty() && schema,
                    "expected = or <- after annotation"
                );
                annotation.take().unwrap()
            };
            ensure!(
                !fields.iter().any(|(x, _)| x == &name),
                Diagnostic::new(name_span.clone(), format!("duplicate field {name}"))
            );
            value.binding = Some(name_span);
            fields.push((name, value));
            if self.eat("}") {
                break;
            }
            self.need(",")?;
            if self.eat("}") {
                break;
            }
        }
        Ok(Record(schema, fields))
    }
    fn item(&mut self) -> Result<ItemKind> {
        let n = self.name()?;
        if self.eat(":") {
            return Ok(ItemKind::Signature(n, self.expr(0)?));
        }
        if self.eat("=") {
            return Ok(ItemKind::Def(n, self.expr(0)?));
        }
        self.need("::=")?;
        let mut params = vec![];
        while ident(self.peek()) && self.next() == "=>" {
            params.push(self.name()?);
            self.need("=>")?;
        }
        self.need("{")?;
        let mut ctors = vec![];
        while !self.eat("}") {
            let binding = self.token_span();
            let c = self.name()?;
            self.need(":")?;
            let mut ty = self.expr(0)?;
            ty.binding = Some(binding);
            ctors.push((c, ty));
            self.need(";")?;
        }
        Ok(ItemKind::Data(n, params, ctors))
    }
}
fn text(t: &str, base: usize) -> Result<ExprKind> {
    let raw = t.starts_with("\"\"\"");
    let cut = if raw { 3 } else { 1 };
    let mut s = &t[cut..t.len() - cut];
    let mut parts = vec![];
    let mut literal = String::new();
    while !s.is_empty() {
        if let Some(rest) = s.strip_prefix("${") {
            let (body, tail) = rest
                .split_once('}')
                .ok_or_else(|| anyhow::anyhow!("missing interpolation terminator"))?;
            let mut p = Parser::new(body, base + t.len() - cut - rest.len())?;
            let e = p.expr(0).map_err(|err| p.error(err))?;
            ensure!(
                p.peek().is_empty(),
                Diagnostic::new(p.token_span(), "invalid interpolation")
            );
            parts.push(Text(std::mem::take(&mut literal)).into());
            parts.push(e);
            s = tail;
            continue;
        }
        let mut c = s.chars().next().unwrap();
        s = &s[c.len_utf8()..];
        if !raw && c == '\\' {
            let x = s.chars().next().unwrap();
            s = &s[x.len_utf8()..];
            c = match x {
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                '$' | '"' | '\\' => x,
                _ => bail!("invalid escape"),
            }
        }
        literal.push(c)
    }
    if parts.is_empty() {
        Ok(Text(literal))
    } else {
        parts.push(Text(literal).into());
        Ok(Concat(parts))
    }
}
/// Parse a complete arm pattern without requiring its body (editor queries).
pub fn parse_pattern_at(src: &str, base: usize) -> Option<Pattern> {
    let mut p = Parser::new(src, base).ok()?;
    let pat = p.pattern(PatternSite::Head).ok()?;
    p.peek().is_empty().then_some(pat)
}
pub fn parse(src: &str) -> Result<File, Diagnostic> {
    parse_at(src, 0)
}
pub fn parse_at(src: &str, base: usize) -> Result<File, Diagnostic> {
    let mut p = Parser::new(src, base).map_err(|e| {
        e.downcast()
            .unwrap_or_else(|e| Diagnostic::new(None, e.to_string()))
    })?;
    let mut items = vec![];
    let imports = p.imports().map_err(|e| p.error(e))?;
    while !matches!(p.peek(), "" | "{") {
        p.b.start_node(SyntaxKind(11));
        items.push(Item {
            name_span: p.token_span(),
            kind: p.item().map_err(|e| p.error(e))?,
        });
        p.b.finish_node();
    }
    let exports = if p.peek() == "{" {
        let map = p.expr(0).map_err(|e| p.error(e))?;
        let Record(false, fields) = map.kind else {
            return Err(Diagnostic::new(map.span, "expected a final export record"));
        };
        if !p.peek().is_empty() {
            return Err(Diagnostic::new(
                p.token_span(),
                "export record must be last",
            ));
        }
        fields
    } else {
        vec![]
    };
    p.b.finish_node();
    Ok(File {
        tree: p.b.finish(),
        exports,
        imports,
        items,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn surface() {
        for src in [
            include_str!("../../../examples/main.nk"),
            "x = ?\nf : ?{p : P} -> ?{Q} -> Nat",
            r"f = x => \{ Nothing => 0; Just y => { z = y; z; }; } x",
            "Maybe : Type -> Type\nMaybe ::= a => { Nothing : Maybe a; Just : a -> Maybe a; }\nfoo = 1",
        ] {
            assert_eq!(parse(src).unwrap().tree.to_string(), src)
        }
    }
    #[test]
    fn inductive_binders_and_constructor_spans() {
        let src = "Sum ::= a => b => { Left : a -> Sum a b; Right : b -> Sum a b; }";
        let file = parse(src).unwrap();
        assert_eq!(file.tree.to_string(), src);
        let ItemKind::Data(name, params, ctors) = &file.items[0].kind else {
            panic!("expected data declaration")
        };
        assert_eq!(name, "Sum");
        assert_eq!(params, &["a", "b"]);
        assert_eq!(ctors.len(), 2);
        for (name, ty) in ctors {
            assert_eq!(&src[ty.binding.clone().unwrap()], name);
        }
    }
    #[test]
    fn module_paths_have_one_static_spelling() {
        let src = r#"!{ B = "Algebra/Group/Basic_2.nk" }"#;
        let file = parse(src).unwrap();
        assert_eq!(file.tree.to_string(), src);
        assert_eq!(file.imports[0].name, "Algebra.Group.Basic_2");
        for path in [
            "/A", "A/", "A//B", "A/./B", "A/../B", "A.B", "A/1B", "A/B-C", "A\\B", "A/${x}",
            "Std/A/B", "A/%2F/B",
        ] {
            assert!(
                parse(&format!(r#"!{{ B = "{path}.nk" }}"#)).is_err(),
                "{path}"
            );
        }
    }
    #[test]
    fn input_namespaces_are_lossless_and_distinct_from_source_paths() {
        let src = r#"!{ pkgs = "input:local-tools^out", plugins = "input:local-tools#vimPlugins^out" }
main = pure { package = pkgs.git, plugin = plugins["some-name"] }"#;
        let file = parse(src).unwrap();
        assert_eq!(file.tree.to_string(), src);
        assert_eq!(file.imports[0].input_namespace(), Some("local-tools^out"));
        assert_eq!(file.imports[1].binding.name, "plugins");
        for key in [
            "input:",
            "input:../x",
            "input:p#",
            "input:p#foo..bar",
            "input:p^",
            "input:p^out^bin",
            "input:${p}",
        ] {
            assert!(parse(&format!(r#"!{{ p = "{key}" }}"#)).is_err(), "{key}");
        }
    }

    #[test]
    fn artifact_import_types_are_ordinary_expressions() {
        for ty in [
            "Ref Text",
            "Object.Producer",
            "Object.Store",
            "Object.StoreRef",
        ] {
            let file = parse(&format!(r#"!{{ value : {ty} = "key" }}"#)).unwrap();
            assert_eq!(file.imports.len(), 1);
        }
    }
    #[test]
    fn reference_imports_use_ordinary_type_arguments() {
        let src = r#"!{ a : Ref X.Bytes = "a", b : Ref (List Nat) = "b" }"#;
        let file = parse(src).unwrap();
        assert_eq!(file.tree.to_string(), src);
        for (import, expected) in file.imports.iter().zip(["Ref X.Bytes", "Ref (List Nat)"]) {
            let arg = import.artifact.as_ref().unwrap().ty.as_ref().unwrap();
            assert_eq!(&src[arg.span.clone().unwrap()], expected);
        }
        let identities =
            parse(r#"!{ p : Object.Producer = "p", s : Object.Store = "s" }"#).unwrap();
        assert_eq!(identities.imports.len(), 2);
    }
    #[test]
    fn module_maps_are_lossless_and_words_are_ordinary_names() {
        let src = r#"!{ import = "Std/List.nk", as = "Lib.nk", }
module = 1
export = module
rec = export
{ rec = rec, module = import.map, as = as.name, }"#;
        let file = parse(src).unwrap();
        assert_eq!(file.tree.to_string(), src);
        assert_eq!(file.imports[0].name, "Std.List");
        assert_eq!(file.imports[1].binding.name, "as");
        assert_eq!(file.items.len(), 3);
        assert_eq!(file.exports.len(), 3);
        assert_eq!(
            parse("module = 1 import = module export = import rec = export as = rec")
                .unwrap()
                .items
                .len(),
            5
        );
        let file = parse("x = f\n  { a = 1 }\n{ y = x }").unwrap();
        assert!(matches!(
            &file.items[0].kind,
            ItemKind::Def(_, Expr { kind: App(..), .. })
        ));
        assert_eq!(file.exports.len(), 1);
    }
    #[test]
    fn import_patterns_and_field_puns_preserve_source_spans() {
        let src = r#"!{ { Thing = T, make, skip = _, ... } = "Lib.nk" }
a = 1
b = {a}
c = { a, b, other = 3 }
{ a, b, result = c }"#;
        let file = parse(src).unwrap();
        assert_eq!(file.tree.to_string(), src);
        let pat = &file.imports[0].binding;
        assert_eq!(pat.fields[0].pattern.name, "T");
        assert!(!pat.fields[0].pattern.constructor);
        assert_eq!(&src[pat.rest.clone().unwrap()], "...");
        let ItemKind::Def(
            _,
            Expr {
                kind: Record(false, fields),
                ..
            },
        ) = &file.items[1].kind
        else {
            panic!()
        };
        for (label, value) in fields.iter().chain(&file.exports[..2]) {
            assert_eq!(value.kind, Var(label.clone()));
            assert_eq!(value.span, value.binding);
            assert_eq!(&src[value.span.clone().unwrap()], label);
        }
        for bad in [
            r#"!{ {a, a = b} = "Lib.nk" }"#,
            r#"!{ {a = {b}} = "Lib.nk" }"#,
            r#"!{ {a = Just x} = "Lib.nk" }"#,
            r#"!{ {a} = "../Lib.nk" }"#,
            "main = {a, a = 2}",
            "main = {a = 1, a}",
            "main = {a : Nat, b}",
            "main = {a, b : Nat}",
            "main = {a, b; b}",
            "main = { a = 1; a, b }",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }
    #[test]
    fn monadic_blocks_preserve_binding_kinds_and_annotations() {
        let file = parse("main = { x : Nat <- pure 1; _ <- pure x; y = x + 1; pure y }").unwrap();
        let ItemKind::Def(
            _,
            Expr {
                kind: ExprKind::Block(bindings, _),
                ..
            },
        ) = &file.items[0].kind
        else {
            panic!("expected block")
        };
        assert_eq!(bindings.len(), 3);
        assert!(matches!(bindings[0].kind, BindingKind::Monadic));
        assert_eq!(bindings[0].name, "x");
        assert!(bindings[0].annotation.is_some());
        assert_eq!(bindings[1].name, "_");
        assert!(matches!(bindings[1].kind, BindingKind::Monadic));
        assert!(matches!(bindings[2].kind, BindingKind::Value));
    }
    #[test]
    fn dictionary_syntax_preserves_nested_braces_and_words() {
        for src in [
            "same : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool",
            "f : ?{Monad (State Nat)} -> ?{P} -> Nat",
            "main = same @{Nat} ?{Eq.nat} 1 2",
            "same = @{a : Type} => ?{d : Equal a} => d.equal",
            "same = @{_} => ?{d} => d.equal",
            "f = @{a : Type} => (x : a) => x",
            "f : {x : Nat} -> Nat\nf = r => r.x",
            "main = f {{ x = 1 }} {{ y = 2; y }}",
            "main = f ?{{ equal = x => y => True }} 1 2",
            "main = f ?{g ?{impl} x} y",
            r"main = { k = \{ True => { _ <- act; result; }; False => result; }; { field = { x <- k True; pure x } } }",
            "main = { do = 1; return <- f do; class = return; instance <- f class; pure instance }",
        ] {
            assert_eq!(parse(src).unwrap().tree.to_string(), src);
        }
        let src = "main = { x : Nat <- action; pure x }";
        let file = parse(src).unwrap();
        let ItemKind::Def(
            _,
            Expr {
                kind: Block(bs, _), ..
            },
        ) = &file.items[0].kind
        else {
            panic!()
        };
        assert_eq!(&src[bs[0].span.clone()], "x : Nat <- action;");
        assert_eq!(&src[bs[0].operator_span.clone()], "<-");
        assert_eq!(&src[bs[0].name_span.clone()], "x");
        assert_eq!(tokens(src).iter().filter(|(_, s)| *s == "<-").count(), 1);
    }
    #[test]
    fn ellipsis_opens_only_record_patterns() {
        for src in [
            r"f = \{ {...} => x; }",
            r"f = \{{...}=>x != y;}",
            r"f = \{ { name = user, ... } => user; }",
            r"f = \{ Just { config = {...} } => size; Nothing => 0; }",
            "f = @{{...} : { x : Nat }} => x",
            "f = @{_} => ?{{...}} => map",
            "f = ?{{ pure = ret, ... } : Monad Maybe} => ret",
            "!{ F = \"Std/Functor.nk\" }\nf = ?{{...}} => F.map",
        ] {
            assert_eq!(parse(src).unwrap().tree.to_string(), src);
        }
        for src in [
            "f = !",
            "f = ?{!} => x",
            r"f = \{ ! => x; }",
            "f = {...}",
            "f = g ?{{...}}",
            "f = g @{{...}}",
            "f : ?{{...}} -> Nat",
            "f = ?{...} => x",
            r"f = \{ ... => x; }",
            r"f = \{ { .. } => x; }",
            r"f = \{ { ..., y } => y; }",
            r"f = \{ { x, ..., ... } => x; }",
            r"f = \{ {...} => x; _ => 0; }",
        ] {
            assert!(parse(src).is_err(), "{src}");
        }
    }
    #[test]
    fn record_patterns_are_lossless_and_do_not_steal_brace_expressions() {
        for src in [
            r"f = \{ { x, y, } => x; }",
            r"f = \{ { x = Just { a = n }, y = _ } => n; _ => 0; }",
            r"f = \{ Just { x = (F.Pair a b) } => a; Nothing => 0; }",
            "f = @{{ inner = { x = n } } : { inner : { x : Nat } }} => n",
            "f = ?{{ equal = eq }} => eq",
            "main = f ?{{ inner = { x = n } }}",
            "map = @{_} => ?{{ map }} => map",
            "f = ?{{ pure, bind } : Monad Maybe} => pure 1",
            "f = @{{ x } : { x : Nat }} => x",
            "f : ?{{ p }} -> Nat",
            "main = f ?{{ x = 1 }}",
            "main = f @{{ x }}",
        ] {
            assert_eq!(parse(src).unwrap().tree.to_string(), src);
        }
        let src = r"f = \{ { a, a } => a; }";
        let err = parse(src).unwrap_err();
        assert!(err.message.contains("duplicate field `a`"));
        assert_eq!(err.span.unwrap().start, src.find("a }").unwrap());
        for src in [
            r"f = \{ {} => 0; }",
            r"f = \{ { _ } => 0; }",
            r"f = \{ { x } => x; _ => 0; }",
            r"f = \{ { x = 1 } => x; }",
            r"f = \{ { x = { y, y = z } } => z; }",
            r"f = \{ { x = } => x; }",
            r"f = \{ { x = f y } => y; }",
            "f = ?{{ inner = { x = True } }} => 1",
            "f = @{{ x = Just y }} => y",
            "f = ?{{ x, x }} => x",
            "f = ?{{ x } : R} -> Nat",
        ] {
            assert!(parse(src).is_err(), "{src}");
        }
    }
    #[test]
    fn invalid() {
        for src in [
            "Maybe a ::= { Nothing : Maybe a; }",
            "Bool ::= True | False",
            "Unit ::= Done",
            "Box ::= a => Wrap a",
            "Box ::= a { Wrap : a -> Box a; }",
            "Box ::= a => { Wrap : a -> Box a }",
            "module Foo\nx = 1",
            "import Lib as L\nmain = L.x",
            "export x = 1",
            "rec f = x => f x",
            r#"!{ L = "../Lib.nk" }"#,
            r#"!{ L = "${name}.nk" }"#,
            r#"!{ L = "Std/../Lib.nk" }"#,
            "!{ L = other }",
            "{ x = x, x = y }",
            "{ x = x }\nx = 1",
            "x = |{ X => 1 }",
            "x : {?P} -> T",
            "x : {?p : P} -> T",
            "x = { y = 2; }",
            "x = {a = 1, b = 2; b}",
            "x = ?{P}",
            "x = f ?{}",
            "x = f ?{d : D}",
            "main <- f",
            "!{ x <- f }",
            "x = { a = f, b <- g; b }",
            "x = { a <- f, b = g }",
            "x : { a : Nat, b <- f }",
            "x = { a <- ; f }",
            "x = { a <- f; }",
            "x = { a <- f y = 2; y }",
            "x = { run a; run b }",
            r"x = \{ Nothing <- a; Just v => v; }",
        ] {
            assert!(parse(src).is_err(), "{src}")
        }
    }
}

/// Significant tokens up to an editor cursor. Incomplete documents may lack a syntax tree.
pub fn tokens(src: &str) -> Vec<(usize, &str)> {
    lex(src, 0)
        .unwrap_or_default()
        .into_iter()
        .filter(|t| t.kind > 1)
        .map(|t| (t.at, t.text))
        .collect()
}
