mod diagnostic;
use anyhow::{Result, bail, ensure};
pub use diagnostic::{Diagnostic, Span};
use rowan::{GreenNode, GreenNodeBuilder, SyntaxKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct File {
    pub tree: GreenNode,
    /// Byte offsets of contextual markers, in source order, for highlighting.
    pub markers: Vec<usize>,
    pub module: Option<String>,
    pub imports: Vec<Import>,
    pub items: Vec<Item>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Import {
    pub name: String,
    pub alias: String,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pattern {
    pub name: String,
    pub span: Span,
    pub args: Vec<Pattern>,
    pub constructor: bool,
}
impl Pattern {
    pub fn bindings(&self, names: &mut Vec<String>) {
        if !self.constructor && self.name != "_" {
            names.push(self.name.clone());
        }
        for p in &self.args {
            p.bindings(names);
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub kind: ItemKind,
    pub name_span: Span,
    pub exported: bool,
    /// Whether the optional `rec` marker was written, not inferred recursion.
    pub recursive: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ItemKind {
    Signature(String, Expr),
    Def(String, Expr),
    Data(String, Vec<String>, Fields),
}
pub type Fields = Vec<(String, Expr)>;
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mode {
    Explicit,
    Implicit,
    Evidence,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    /// Lambda/Pi parameter and the optional enclosing let or constructor name.
    pub binder: Option<Span>,
    pub binding: Option<Span>,
    pub span: Option<Span>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Var(String),
    Num(String),
    Text(String),
    Concat(Vec<Expr>),
    Hole,
    Lambda(String, Option<Box<Expr>>, Box<Expr>),
    Pi(Mode, String, Box<Expr>, Box<Expr>),
    App(Box<Expr>, Box<Expr>),
    Match(Vec<(Pattern, Expr)>),
    Block(Fields, Box<Expr>),
    /// A block binding's type and initializer, before the name enters scope.
    Annotated(Box<Expr>, Box<Expr>),
    Record(bool, Fields),
    List(Vec<Expr>),
    Field(Box<Expr>, String),
    Lookup(Box<Expr>, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
}
use ExprKind::*;
impl From<ExprKind> for Expr {
    fn from(kind: ExprKind) -> Self {
        Self {
            kind,
            span: None,
            binder: None,
            binding: None,
        }
    }
}
impl ExprKind {
    fn at(self, span: Span) -> Expr {
        Expr {
            kind: self,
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
fn ident(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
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
        } else if let Some(op) = [
            "::=", "===", "==", "=>", "->", "?{", "\\{", ">=", "<=", "!=", "|{",
        ]
        .into_iter()
        .find(|op| s.starts_with(op))
        {
            i += op.len();
            5
        } else {
            ensure!(
                b"(){}[]:;=|,.?+*-<>/".contains(&b),
                Diagnostic::new(
                    base + i..base + i + s.chars().next().unwrap().len_utf8(),
                    "invalid character"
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
struct Parser<'a> {
    ts: Vec<Token<'a>>,
    markers: Vec<usize>,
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
            markers: vec![],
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
    // Each declaration marker introduces a name. In `rec = 1`, for
    // example, rec is the name itself; no word is globally reserved.
    fn marker(&mut self, word: &str) -> bool {
        if self.peek() == word && ident(self.next()) {
            self.markers.push(self.at());
            self.bump();
            true
        } else {
            false
        }
    }
    fn module_name(&mut self) -> Result<String> {
        let mut name = self.name()?;
        if name == "Std" && self.eat(".") {
            name.push('.');
            name.push_str(&self.name()?);
        }
        Ok(name)
    }
    fn adjacent(&self) -> bool {
        self.i > 0 && self.ts[self.i - 1].kind != 1
    }
    fn top_boundary(&self) -> bool {
        !self.in_field_type
            && self.i > 0
            && ident(self.peek())
            && (matches!(self.next(), "=" | ":" | "::=")
                || self.ts[self.i - 1].text.ends_with('\n')
                || self.starts_modified_item())
    }
    // Preserve same-line and indented declarations without treating ordinary
    // applications such as `f rec x` as the start of another definition.
    fn starts_modified_item(&self) -> bool {
        if !matches!(self.peek(), "export" | "rec") {
            return false;
        }
        let mut rest = self.ts[self.i + 1..]
            .iter()
            .take_while(|t| !t.text.ends_with('\n'))
            .filter(|t| t.kind != 1)
            .map(|t| t.text);
        let Some(name) = rest.next().filter(|s| ident(s)) else {
            return false;
        };
        let mut next = rest.next();
        if self.peek() == "export" && name == "rec" && next.is_some_and(ident) {
            next = rest.next();
        }
        if matches!(next, Some("=" | ":")) {
            return true;
        }
        // An exported data family can have parameters before ::=.
        while next.is_some_and(ident) {
            next = rest.next();
        }
        next == Some("::=")
    }
    fn expr(&mut self, min: u8) -> Result<Expr> {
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
                e = Field(Box::new(e), self.name()?).at(start..self.end)
            } else if s == "[" && self.adjacent() {
                self.bump();
                let key = self.expr(0)?;
                self.need("]")?;
                e = Lookup(Box::new(e), Box::new(key)).at(start..self.end);
            } else {
                let prec = match s {
                    "->" | "=>" => 1,
                    "==" | "===" | ">" | "<" | "<=" | ">=" | "!=" => 2,
                    "+" | "-" => 3,
                    "*" | "/" => 4,
                    "(" | "[" | "{" | "\\{" | "?" => 5,
                    _ if ident(s) || matches!(self.ts[self.i].kind, 3 | 4) => 5,
                    _ => break,
                };
                if prec < min || self.top_boundary() {
                    break;
                }
                if prec == 5 {
                    e = App(Box::new(e), Box::new(self.expr(6)?)).at(start..self.end)
                } else {
                    self.bump();
                    let r = Box::new(self.expr(if prec == 1 { 1 } else { prec + 1 })?);
                    let binder = if s == "=>" { e.span.clone() } else { None };
                    e = match s {
                        "=>" => {
                            let Var(n) = e.kind else {
                                bail!(Diagnostic::new(e.span, "invalid lambda binder"))
                            };
                            Lambda(n, None, r)
                        }
                        "->" => Pi(Mode::Explicit, String::new(), Box::new(e), r),
                        _ => Binary(s.into(), Box::new(e), r),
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
        let span = self.token_span();
        let t = self.peek();
        ensure!(!t.is_empty(), "expected expression");
        let k = self.ts[self.i].kind;
        self.bump();
        let binder = self.token_span();
        let kind = match t {
            "?" => Hole,
            "?{" => {
                let n = if self.next() == ":" {
                    let n = self.name()?;
                    self.need(":")?;
                    n
                } else {
                    String::new()
                };
                let a = self.expr(0)?;
                self.need("}")?;
                self.need("->")?;
                Pi(Mode::Evidence, n, Box::new(a), Box::new(self.expr(1)?))
            }
            "(" if ident(self.peek()) && self.next() == ":" => {
                let n = self.name()?;
                self.need(":")?;
                let a = Box::new(self.expr(0)?);
                self.need(")")?;
                if self.eat("=>") {
                    Lambda(n, Some(a), Box::new(self.expr(1)?))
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
                    let pat = self.pattern(true)?;
                    self.need("=>")?;
                    arms.push((pat, self.expr(0)?));
                    if !self.eat(";") {
                        self.need("}")?;
                        break;
                    }
                }
                ensure!(!arms.is_empty(), "empty match");
                Match(arms)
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
    fn pattern(&mut self, head: bool) -> Result<Pattern> {
        ensure!(self.depth < 128, "pattern nesting too deep");
        let mut span = self.token_span();
        let mut name = self.name()?;
        while self.eat(".") {
            name += ".";
            name += &self.name()?;
            span.end = self.end;
        }
        let constructor =
            name != "_" && (head || name.contains('.') || name.starts_with(char::is_uppercase));
        let mut args = vec![];
        if head {
            self.depth += 1;
            while !matches!(self.peek(), "=>" | ")") {
                if self.eat("(") {
                    args.push(self.pattern(true)?);
                    self.need(")")?;
                } else {
                    args.push(self.pattern(false)?);
                }
            }
            self.depth -= 1;
        }
        ensure!(
            constructor || args.is_empty(),
            "wildcards take no arguments"
        );
        Ok(Pattern {
            name,
            span,
            args,
            constructor,
        })
    }
    fn braces(&mut self) -> Result<ExprKind> {
        let mut fields = vec![];
        if self.eat("}") {
            return Ok(Record(false, fields));
        }
        ensure!(self.peek() != "?", "use ?{{...}} for evidence");
        let ty = self.next() == ":";
        let sep = if ty { ":" } else { "=" };
        let mut block = false;
        loop {
            let is_field = if block {
                matches!(self.next(), "=" | ":")
            } else {
                self.next() == sep
            };
            if !ident(self.peek()) || !is_field {
                ensure!(block || fields.is_empty(), "expected record field");
                let end = self.expr(0)?;
                self.eat(";");
                self.need("}")?;
                return Ok(Block(fields, Box::new(end)));
            }
            let field = self.token_span();
            let n = self.name()?;
            let colon = self.eat(":");
            if !colon {
                self.need("=")?;
            }
            // In `xs : List Nat = ...` the `Nat =` is not the start of
            // another top-level declaration. Include nested arrows too.
            let outer = self.in_field_type;
            self.in_field_type |= colon;
            let mut v = self.expr(0)?;
            self.in_field_type = outer;
            if colon && fields.is_empty() && self.peek() == "}" && self.next() == "->" {
                self.bump();
                self.bump();
                return Ok(Pi(Mode::Implicit, n, Box::new(v), Box::new(self.expr(1)?)));
            }
            // `:` also starts a schema or implicit binder. Only `=` after
            // the type commits the first field to a typed local binding.
            if colon && (block || fields.is_empty() && self.peek() == "=") {
                self.need("=")?;
                let rhs = self.expr(0)?;
                v = Annotated(Box::new(v), Box::new(rhs)).at(field.start..self.end);
                block = true;
            } else if fields.is_empty() && !ty && self.peek() == ";" {
                block = true
            }
            ensure!(
                block || !fields.iter().any(|(x, _)| x == &n),
                Diagnostic::new(field, format!("duplicate field {n}"))
            );
            v.binding = Some(field);
            fields.push((n, v));
            if block {
                self.need(";")?;
                continue;
            }
            if self.eat("}") {
                break;
            }
            self.need(",")?;
            if self.eat("}") {
                break;
            }
        }
        Ok(Record(ty, fields))
    }
    fn item(&mut self) -> Result<ItemKind> {
        let n = self.name()?;
        if self.eat(":") {
            return Ok(ItemKind::Signature(n, self.expr(0)?));
        }
        if self.eat("=") {
            return Ok(ItemKind::Def(n, self.expr(0)?));
        }
        let mut params = vec![];
        while !self.eat("::=") {
            params.push(self.name()?)
        }
        let mut ctors = vec![];
        if self.eat("{") {
            while !self.eat("}") {
                let binding = self.token_span();
                let c = self.name()?;
                self.need(":")?;
                let mut ty = self.expr(0)?;
                ty.binding = Some(binding);
                ctors.push((c, ty));
                self.need(";")?;
            }
        } else {
            loop {
                let start = self.at();
                let c = self.name()?;
                let mut args = vec![];
                while !matches!(self.peek(), "" | "|") && !self.top_boundary() {
                    args.push(self.expr(6)?)
                }
                let mut ty = params.iter().fold(Expr::from(Var(n.clone())), |e, p| {
                    e.app(Var(p.clone()).into())
                });
                for a in args.into_iter().rev() {
                    ty = Pi(Mode::Explicit, String::new(), Box::new(a), Box::new(ty)).into()
                }
                ty.span = Some(start..self.end);
                ty.binding = Some(start..start + c.len());
                ctors.push((c, ty));
                if !self.eat("|") {
                    break;
                }
            }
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
pub fn parse(src: &str) -> Result<File, Diagnostic> {
    parse_at(src, 0)
}
pub fn parse_at(src: &str, base: usize) -> Result<File, Diagnostic> {
    let mut p = Parser::new(src, base).map_err(|e| {
        e.downcast()
            .unwrap_or_else(|e| Diagnostic::new(None, e.to_string()))
    })?;
    let mut items = vec![];
    let module = if p.marker("module") {
        Some(p.module_name().map_err(|e| p.error(e))?)
    } else {
        None
    };
    let mut imports = vec![];
    while p.marker("import") {
        let start = p.at();
        let name = p.module_name().map_err(|e| p.error(e))?;
        let span = start..p.end;
        let alias = if p.marker("as") {
            p.name().map_err(|e| p.error(e))?
        } else {
            name.rsplit('.').next().unwrap().to_string()
        };
        if name != "Prelude" {
            imports.push(Import { name, alias, span });
        }
    }
    while !p.peek().is_empty() {
        p.b.start_node(SyntaxKind(11));
        let exported = p.marker("export");
        let recursive = p.marker("rec");
        items.push(Item {
            exported,
            recursive,
            name_span: p.token_span(),
            kind: p.item().map_err(|e| p.error(e))?,
        });
        p.b.finish_node();
    }
    p.b.finish_node();
    Ok(File {
        tree: p.b.finish(),
        markers: p.markers,
        module,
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
            r"f = x => \{ None => 0; Some y => { z = y; z; }; } x",
            "Option : Type -> Type\nOption a ::= None | Some a\nfoo = 1",
        ] {
            assert_eq!(parse(src).unwrap().tree.to_string(), src)
        }
    }
    #[test]
    fn declaration_markers_are_contextual() {
        let src = "module module import import as as export rec = 1 export rec f = rec";
        let file = parse(src).unwrap();
        assert_eq!(file.tree.to_string(), src);
        assert_eq!(file.module.as_deref(), Some("module"));
        assert_eq!(file.imports[0].name, "import");
        assert_eq!(file.imports[0].alias, "as");
        assert!(file.items[0].exported && !file.items[0].recursive);
        assert!(file.items[1].exported && file.items[1].recursive);
        assert_eq!(file.markers.len(), 6);
        let file =
            parse("module = 1 import = module export = import rec = export as = rec").unwrap();
        assert!(file.markers.is_empty());
        assert_eq!(file.items.len(), 5);
        let file = parse("x = 1 export Box a ::= Wrap a export get : Box Nat -> Nat").unwrap();
        assert_eq!(file.items.len(), 3);
        let file = parse("x = f rec\nTree a ::= Leaf a\nmain = x").unwrap();
        assert!(file.markers.is_empty());
    }
    #[test]
    fn invalid() {
        for src in [
            "x = |{ X => 1 }",
            "x : {?P} -> T",
            "x : {?p : P} -> T",
            "x = { y = 2; }",
            "x = {a = 1, b = 2; b}",
            "x = ?{P}",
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
