use anyhow::{Context, Result, ensure};
use lsp_server::{Connection, Message, Notification, Response};
use naktam_core::Span;
use naktam_core::{Diagnostic, Expr, ExprKind::*, ItemKind, Mode, Pattern, Program, spine};
use naktam_db::{Bundle, Database, Source, Workspace, check_project, link};
use naktam_syntax::operator::{by_identifier, by_symbol};
use naktam_verify::{Analysis, Info};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

mod inputs;

fn show(t: &Expr) -> String {
    if let App(f, y) = &t.kind
        && let App(head, x) = &f.kind
        && let Var(name) = &head.kind
        && let Some(op) = by_identifier(name)
    {
        return format!("{} {} {}", show(x), op.symbol, show(y));
    }
    match &t.kind {
        Var(n) | Num(n) => n.clone(),
        Text(s) => format!("{s:?}"),
        App(f, x) => format!("{} {}", show(f), show(x)),
        Selection(mode, body) => format!(
            "{}{{{}}}",
            if *mode == Mode::Implicit { "@" } else { "?" },
            show(body)
        ),
        Pi(m, n, a, b) => {
            let arg = if n.is_empty() {
                show(a)
            } else {
                format!("{n} : {}", show(a))
            };
            let arg = match m {
                Mode::Explicit => arg,
                Mode::Implicit => format!("@{{{arg}}}"),
                Mode::Evidence => format!("?{{{arg}}}"),
            };
            format!("{arg} -> {}", show(b))
        }
        List(xs) => format!("[{}]", xs.iter().map(show).collect::<Vec<_>>().join(", ")),
        Record(_, fs) => format!(
            "{{ {} }}",
            fs.iter()
                .map(|(k, v)| format!("{k} : {}", show(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => "?".into(),
    }
}
fn offset(text: &str, pos: &Value) -> usize {
    let line = pos["line"].as_u64().unwrap_or(0) as usize;
    let start = text
        .split_inclusive('\n')
        .take(line)
        .map(str::len)
        .sum::<usize>();
    let mut units = pos["character"].as_u64().unwrap_or(0) as usize;
    let mut i = start;
    for c in text[start..].chars() {
        if c == '\n' || units < c.len_utf16() {
            break;
        }
        i += c.len_utf8();
        units -= c.len_utf16()
    }
    i
}
fn fields(t: &Expr, receiver: Option<&Expr>, out: &mut BTreeSet<String>) {
    match &t.kind {
        Pi(mode, _, a, b) => {
            if *mode == Mode::Evidence {
                fields(a, receiver, out)
            }
            if matches!(&b.kind, Pi(..)) {
                fields(b, receiver, out)
            }
        }
        Record(_, fs) => out.extend(fs.iter().map(|(k, _)| k.clone())),
        App(..) => {
            let (f, args) = spine(t);
            if let Var(n) = &f.kind {
                match n.as_str() {
                    "Requires" | "Packages" | "KnownMap" => {
                        for a in args {
                            if let List(keys) = &a.kind {
                                for k in keys {
                                    if let Text(k) = &k.kind {
                                        out.insert(k.clone());
                                    }
                                }
                            }
                        }
                    }
                    "Member" => {
                        if let Some(Text(k)) = args.first().map(|x| &x.kind) {
                            out.insert(k.clone());
                        }
                    }
                    // The linker resolves both Record and RecordGadt aliases.
                    // Has indexes the whole row; Path indexes only its payload.
                    "Std.RecordGadt.Has" | "Std.RecordGadt.Path" => {
                        let Some(row) = receiver else { return };
                        let index = if n == "Std.RecordGadt.Path" {
                            let (head, params) = spine(row);
                            let (Var(name), [_, payload]) = (&head.kind, params.as_slice()) else {
                                return;
                            };
                            if name != "#product.Row" {
                                return;
                            }
                            *payload
                        } else {
                            row
                        };
                        if let [key, _, target] = args.as_slice()
                            && let (Text(k), Var(x), Var(y)) =
                                (&key.kind, &index.kind, &target.kind)
                            && x == y
                        {
                            out.insert(k.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}
// Reuse the pattern parser even when the body is unfinished. Only the
// first arrow of an arm ends its pattern; subsequent arrows belong to it.
fn braced_lambdas(text: &str, tokens: &[(usize, &str)]) -> BTreeMap<usize, (usize, Pattern)> {
    let mut stack = Vec::new();
    let mut lambdas = BTreeMap::new();
    for (i, &(pos, token)) in tokens.iter().enumerate() {
        match token {
            "{" | "!{" | "\\{" | "@{" | "?{" | "(" | "[" => {
                stack.push((i, (token == "\\{").then_some(i + 1)));
            }
            ";" => {
                if let Some((open, arm)) = stack.last_mut()
                    && tokens[*open].1 == "\\{"
                {
                    *arm = Some(i + 1);
                }
            }
            "=>" => {
                if let Some((_, arm)) = stack.last_mut()
                    && let Some(start) = arm.take()
                    && start < i
                {
                    let at = tokens[start].0;
                    if let Some(pat) = naktam_syntax::parse_pattern_at(&text[at..pos], at) {
                        lambdas.insert(start, (i - 1, pat));
                    }
                }
            }
            "}" | ")" | "]" => {
                let Some((start, _)) = stack.pop() else {
                    continue;
                };
                if matches!(tokens[start].1, "@{" | "?{")
                    && start + 1 < i
                    && tokens.get(i + 1).is_some_and(|t| t.1 == "=>")
                {
                    let (at, name) = tokens[start + 1];
                    let pat = if name == "{" {
                        let end = tokens[start + 1..i]
                            .iter()
                            .find(|t| t.1 == ":")
                            .map_or(pos, |t| t.0);
                        let Some(pat) = naktam_syntax::parse_pattern_at(&text[at..end], at) else {
                            continue;
                        };
                        pat
                    } else {
                        Pattern::variable(name.into(), at..at + name.len())
                    };
                    lambdas.insert(start, (i, pat));
                }
            }
            _ => {}
        }
    }
    lambdas
}
fn pattern_locals(
    pat: &Pattern,
    domain: Option<&Expr>,
    locals: &mut BTreeMap<String, Expr>,
    report: &Analysis,
) {
    if let Some(span) = &pat.rest {
        let mut add = |name: &str, ty: Expr| {
            if naktam_syntax::binding_name(name) && !pat.fields.iter().any(|f| f.label == name) {
                locals.insert(name.into(), ty);
            }
        };
        // A literal domain is available even while the body is incomplete.
        // For a named interface or a constructor argument use the checked row.
        if let Some(Record(true, fields)) = domain.map(|e| &e.kind) {
            for (name, ty) in fields {
                add(name, ty.clone());
            }
        } else if let Some(row) = report.info.iter().find(|info| info.span == *span) {
            for name in &row.fields {
                add(name, Hole.into());
            }
        }
    }
    if !pat.is_record() && !pat.constructor && pat.name != "_" {
        locals.insert(
            pat.name.clone(),
            domain.cloned().unwrap_or_else(|| Hole.into()),
        );
    }
    for field in &pat.fields {
        let ty = match domain.map(|e| &e.kind) {
            Some(Record(true, fields)) => fields
                .iter()
                .find(|(k, _)| k == &field.label)
                .map(|(_, t)| t),
            _ => None,
        };
        pattern_locals(&field.pattern, ty, locals, report);
    }
    for arg in &pat.args {
        pattern_locals(arg, None, locals, report);
    }
}
// A binding becomes visible only after its semicolon. Scope stacks allow completion even mid-edit.
fn checked_scope(
    text: &str,
    at: usize,
    p: Option<&Program>,
    report: &Analysis,
) -> (BTreeMap<String, Expr>, Option<Expr>) {
    enum Pending {
        Annotation(usize),
        Binding(String, Expr),
    }
    let ts = naktam_syntax::tokens(text);
    let lambdas = braced_lambdas(text, &ts);
    let mut skip = 0;
    let mut arm_scopes = Vec::new();
    let mut scopes = vec![BTreeMap::new()];
    let mut import_map = None;
    let mut pending = vec![None];
    let mut goal = None;
    let mut ty = None;
    for (i, &(pos, x)) in ts.iter().enumerate() {
        if pos >= at {
            break;
        }
        let next = ts.get(i + 1).map(|x| x.1);
        let prev = i.checked_sub(1).map(|i| ts[i].1);
        // Skip pattern interiors: a field rename is not a block binding.
        if i < skip {
            continue;
        }
        if let Some((end, pat)) = lambdas.get(&i) {
            skip = end + 1;
            if ts[*end].0 >= at {
                break;
            }
            let hidden = matches!(x, "@{" | "?{");
            let domain = if let Some(Pi(mode, _, a, b)) = ty.map(|t: &Expr| &t.kind)
                && (*mode == Mode::Explicit) != hidden
            {
                ty = Some(b.as_ref());
                *a.clone()
            } else if hidden
                && let Some(annotation) = text[pat.span.end..ts[*end].0]
                    .trim_start()
                    .strip_prefix(':')
                && let Ok(file) = naktam_syntax::parse(&format!("param : {annotation}"))
                && let Some(ItemKind::Signature(_, ann)) =
                    file.items.into_iter().next().map(|i| i.kind)
            {
                ann
            } else {
                Hole.into()
            };
            pattern_locals(pat, Some(&domain), scopes.last_mut().unwrap(), report);
            continue;
        }
        match x {
            "{" | "!{" | "\\{" | "@{" | "?{" | "(" | "[" => {
                scopes.push(BTreeMap::new());
                pending.push(None);
                if x == "\\{" {
                    arm_scopes.push((scopes.len(), ty));
                }
            }
            "}" | ")" | "]" if scopes.len() > 1 => {
                if arm_scopes
                    .last()
                    .is_some_and(|(depth, _)| *depth == scopes.len())
                {
                    arm_scopes.pop();
                }
                scopes.pop();
                pending.pop();
                // Remember just the import map: the rest may be incomplete.
                if scopes.len() == 1 && ts[0].1 == "!{" && x == "}" {
                    import_map.get_or_insert(&text[..=pos]);
                }
            }
            ";" => {
                if let Some((depth, original)) = arm_scopes.last()
                    && *depth == scopes.len()
                {
                    scopes.last_mut().unwrap().clear();
                    ty = *original;
                }
                if let Some(Pending::Binding(name, t)) = pending.last_mut().unwrap().take() {
                    scopes.last_mut().unwrap().insert(name, t);
                }
            }
            "=" if scopes.len() == 1 => {
                scopes[0].clear();
                ty = p.and_then(|p| p.types.get(prev?));
                if prev == Some("main")
                    && let Some(map) = import_map
                    && let Ok(file) = naktam_syntax::parse(map)
                {
                    for spec in file.imports.into_iter().filter_map(|i| i.artifact) {
                        if let Some(ty) = spec.ty {
                            scopes[0].insert(spec.local, ty);
                        }
                    }
                }
                // A helper can have the same linker-supplied parameter as main.
                if let Some(Pi(_, binder, _, result)) = ty.map(|ty| &ty.kind)
                    && binder == "#inputs"
                {
                    ty = Some(result);
                }
                goal = ty.cloned();
            }
            _ if next == Some(":") && matches!(prev, Some("{" | ";")) => {
                *pending.last_mut().unwrap() = Some(Pending::Annotation(pos));
            }
            "=" | "<-" => {
                // Reuse the signature parser even if the block is incomplete.
                let slot = pending.last_mut().unwrap();
                if let Some(Pending::Annotation(start)) = slot
                    && let Ok(file) = naktam_syntax::parse(&text[*start..pos])
                    && let Some(ItemKind::Signature(name, t)) =
                        file.items.into_iter().next().map(|i| i.kind)
                {
                    *slot = (name != "_" || x == "=").then_some(Pending::Binding(name, t));
                }
            }
            _ if matches!(next, Some("=") | Some("<-")) && matches!(prev, Some("{" | ";")) => {
                if x == "_" && next == Some("<-") {
                    continue;
                }
                let rhs = ts.get(i + 2).map(|t| t.1).unwrap_or_default();
                let t = if rhs.starts_with('"') {
                    Var("Text".into())
                } else if rhs.parse::<u64>().is_ok() {
                    Var("Nat".into())
                } else {
                    Hole
                };
                *pending.last_mut().unwrap() = Some(Pending::Binding(x.to_owned(), t.into()));
            }
            _ if next == Some("=>") => {
                let t = if let Some(Pi(Mode::Explicit, _, a, b)) = ty.map(|t| &t.kind) {
                    ty = Some(b);
                    a.as_ref().clone()
                } else {
                    Hole.into()
                };
                scopes.last_mut().unwrap().insert(x.to_owned(), t);
            }
            _ => {}
        }
        // Only insert omitted binders at the start of a body. A written
        // lambda above consumes its own parameter under the local name.
        if !matches!(x, "=" | "=>") || lambdas.contains_key(&(i + 1)) {
            continue;
        }
        while let Some(Pi(Mode::Implicit | Mode::Evidence, name, param, rest)) = ty.map(|t| &t.kind)
        {
            if !name.is_empty() {
                scopes
                    .last_mut()
                    .unwrap()
                    .insert(name.clone(), *param.clone());
            }
            ty = Some(rest);
        }
    }
    let mut visible = p
        .map(|p| {
            p.types
                .iter()
                .map(|(name, ty)| (naktam_core::surface_name(name).to_owned(), ty.clone()))
                .collect::<BTreeMap<_, _>>()
        })
        .unwrap_or_default();
    for s in scopes {
        visible.extend(s)
    }
    (visible, goal)
}
fn answer(
    method: &str,
    text: &str,
    at: usize,
    p: Option<&Program>,
    aliases: impl Iterator<Item = String>,
    report: &Analysis,
) -> Value {
    let start = text[..at]
        .trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_')
        .len();
    let end = text.len()
        - text[at..]
            .trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_')
            .len();
    let word = &text[start..end];
    let (visible, goal) = checked_scope(text, at, p, report);
    if method == "textDocument/hover" {
        if (text[at..].starts_with('?') || text[..at].ends_with('?'))
            && naktam_syntax::tokens(text)
                .iter()
                .any(|&(i, token)| token == "?" && (at == i || at == i + 1))
        {
            return goal.as_ref().map_or(
                Value::Null,
                |ty| json!({"contents":format!("Enclosing type: {}", show(ty))}),
            );
        }
        return visible.get(word).map_or(
            Value::Null,
            |t| json!({"contents":format!("{word} : {}",show(t))}),
        );
    }
    let mut names = BTreeSet::new();
    if let Some(left) = text[..start].strip_suffix('.') {
        let receiver = left
            .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap_or_default();
        let ty = visible.get(receiver);
        if let Some(ty) = ty {
            fields(ty, None, &mut names)
        }
        if let Some(t) = goal {
            fields(&t, ty, &mut names)
        }
    } else {
        names.extend(naktam_verify::prelude_names());
        names.extend(visible.keys().cloned());
        if let Some(p) = p {
            for item in &p.items {
                if let ItemKind::Def(n, _) = &item.kind {
                    names.insert(naktam_core::surface_name(n).to_owned());
                }
            }
        }
        // Linked names include transitive and private declarations. Suggest
        // the actual import aliases here, and only exports after the dot.
        names.retain(|n| !n.contains('.') || by_identifier(n).is_some());
        names.extend(aliases);
    }
    json!(
        names
            .into_iter()
            .map(|label| json!({"label":label}))
            .collect::<Vec<_>>()
    )
}
fn position(text: &str, at: usize) -> Value {
    let before = &text[..at];
    let line = before.bytes().filter(|&b| b == b'\n').count();
    let character = before.rsplit('\n').next().unwrap().encode_utf16().count();
    json!({"line":line,"character":character})
}
fn diagnostic(text: &str, d: &Diagnostic) -> Value {
    let span = d.span.clone().unwrap_or(0..0);
    json!({"range":{"start":position(text,span.start),"end":position(text,span.end)},
        "severity":1,"source":"naktam","message":d.brief_message()})
}
// Match the resolver's URI spelling even if a client escapes UTF-8 using
// lowercase hex. Do not canonicalize the filesystem: buffers may be unsaved.
fn document_key(uri: &str) -> String {
    if uri.starts_with("file://")
        && let Some(path) = naktam_db::local_path(uri)
    {
        return naktam_db::file_uri(Path::new(&path));
    }
    uri.to_owned()
}

struct Document {
    uri: String,
    src: Source,
    version: Value,
    last: Option<Program>,
    session: naktam_verify::CheckSession,
    analysis: Option<Analysis>,
    published: Option<Value>,
}
impl Document {
    fn checked<'a>(&'a self, db: &'a Database, ws: Workspace, bundle: &Bundle) -> &'a Analysis {
        if let Some(report) = &self.analysis
            && let Ok(p) = &bundle.program
            && self.last.as_ref() == Some(p)
        {
            return report;
        }
        check_project(db, ws, self.src)
    }

    fn publish(&mut self, conn: &Connection, diagnostics: Vec<Value>) -> Result<()> {
        let params = json!({"uri":self.uri,"version":self.version,"diagnostics":diagnostics});
        if self.published.as_ref() != Some(&params) {
            conn.sender.send(Message::Notification(Notification::new(
                "textDocument/publishDiagnostics".into(),
                params.clone(),
            )))?;
            self.published = Some(params);
        }
        Ok(())
    }
}
fn info_at(analysis: &Analysis, at: usize) -> Option<&Info> {
    analysis
        .info
        .iter()
        .filter(|i| i.span.contains(&at))
        .min_by_key(|i| i.span.len())
}
fn diagnostic_for(bundle: &Bundle, d: &Diagnostic) -> Value {
    if let Some(span) = &d.span {
        let (file, _) = bundle.locate(span);
        if let Some(import) = &file.imported_at {
            let error = Diagnostic::new(import.clone(), bundle.render(d));
            return diagnostic(&bundle.files[0].text, &error);
        }
    }
    diagnostic(&bundle.files[0].text, d)
}
const TOKEN_TYPES: [&str; 9] = [
    "namespace",
    "type",
    "function",
    "parameter",
    "variable",
    "property",
    "number",
    "string",
    "operator",
];
// Closing a selector such as `{ map, ... }` does not end the import map.
fn import_path_position(tokens: &[(usize, &str)]) -> bool {
    if !matches!(tokens, [(_, "!{"), .., (_, "=")]) {
        return false;
    }
    let mut depth = 0;
    let mut artifact = false;
    for (_, token) in tokens {
        match *token {
            "!{" | "{" | "@{" | "?{" | "\\{" => depth += 1,
            "}" if depth <= 1 => return false,
            "}" => depth -= 1,
            ":" if depth == 1 => artifact = true,
            "," if depth == 1 => artifact = false,
            _ => {}
        }
    }
    depth == 1 && !artifact
}
fn semantic(text: &str, analysis: &Analysis, imports: &[naktam_syntax::Import]) -> Value {
    let tokens = naktam_syntax::tokens(text);
    fn highlight(p: &Pattern, kinds: &mut BTreeMap<usize, usize>) {
        if !p.is_record() {
            kinds.insert(p.span.start, if p.constructor { 2 } else { 3 });
        }
        for field in &p.fields {
            kinds.insert(field.span.start, 5);
            // A field pun is itself the parameter definition.
            highlight(&field.pattern, kinds);
        }
        for arg in &p.args {
            highlight(arg, kinds);
        }
    }
    let mut patterns = BTreeMap::new();
    // A renamed selector's left side is an export label. The right side
    // and shorthand references keep the imported declaration's kind.
    for import in imports {
        for field in &import.binding.fields {
            if field.span != field.pattern.span {
                patterns.insert(field.span.start, 5);
            }
        }
    }
    for (_, pat) in braced_lambdas(text, &tokens).values() {
        highlight(pat, &mut patterns);
    }
    let mut data = vec![];
    let (mut prev_line, mut prev_col) = (0, 0);
    for (j, &(start, t)) in tokens.iter().enumerate() {
        let before = j.checked_sub(1).map(|i| tokens[i].1).unwrap_or("");
        let after = tokens.get(j + 1).map(|t| t.1).unwrap_or("");
        let ty = info_at(analysis, start)
            .map(|i| i.ty.as_str())
            .unwrap_or("");
        let kind = match t {
            _ if imports.iter().any(|i| {
                i.artifact.is_none()
                    && !i.binding.is_record()
                    && i.binding.name != "_"
                    && (i.binding.span.start == start || (after == "." && i.binding.name == t))
            }) =>
            {
                0
            }
            _ if t.starts_with('"') => 7,
            _ if t.as_bytes()[0].is_ascii_digit() => 6,
            "(" | ")" | "[" | "]" | "{" | "}" | "," | ";" => continue,
            _ if by_symbol(t).is_some() || by_identifier(t).is_some() => 8,
            _ if !t.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') => 8,
            _ if patterns.contains_key(&start) => patterns[&start],
            _ if after == "::="
                || matches!(ty, "Type" | "Prop" | "#Kind")
                || matches!(t, "Type" | "Prop" | "Nat" | "Text" | "Bool" | "Ref") =>
            {
                1
            }
            _ if ty.contains(" -> ") => 2,
            _ if before == "." => 5,
            _ if matches!(after, "=>" | "<-") => 3,
            _ => 4,
        };
        let pos = position(text, start);
        let mut line = pos["line"].as_u64().unwrap() as usize;
        let mut col = pos["character"].as_u64().unwrap() as usize;
        for part in t.split('\n') {
            let len = part.trim_end_matches('\r').encode_utf16().count();
            if len > 0 {
                data.extend([
                    line - prev_line,
                    if line == prev_line {
                        col - prev_col
                    } else {
                        col
                    },
                    len,
                    kind,
                    0,
                ]);
                (prev_line, prev_col) = (line, col);
            }
            line += 1;
            col = 0;
        }
    }
    json!({"data":data})
}
struct Server {
    db: Database,
    ws: Workspace,
    docs: BTreeMap<String, Document>,
    keys: Option<Vec<String>>,
    local: Option<LocalWorkspace>,
}

// Return the innermost opening brace only in a field-name position. Never
// suggest an outer record's fields while editing a list or a field value.
fn field_position(prefix: &str) -> Option<usize> {
    if !prefix.trim_end().ends_with(['{', ',']) {
        return None;
    }
    let tokens = naktam_syntax::tokens(prefix);
    let mut stack = Vec::new();
    for (at, token) in tokens {
        match token {
            "{" | "!{" | "@{" | "?{" | "\\{" | "[" | "(" => stack.push((at, token)),
            "}" | "]" | ")" => {
                stack.pop()?;
            }
            _ => (),
        }
    }
    let (start, "{") = stack.pop()? else {
        return None;
    };
    Some(start)
}

fn configuration_items(report: &Analysis, start: usize, typed: &str) -> Option<Value> {
    let (_, fields) = report
        .configurations
        .iter()
        .find(|(s, _)| s.start == start)?;
    Some(Value::Array(fields.iter().filter(|(k,_)| k.starts_with(typed))
        .map(|(label,detail)| json!({"label":label, "kind":5, "detail":detail, "insertText":format!("{label} = ")})).collect()))
}

impl Server {
    // Recheck a repaired expression without changing the open document or
    // its Salsa revision. Keep overlays and symbolic input shapes intact.
    fn scratch(&self, uri: &str, src: Source, text: String) -> (Database, Workspace, Source) {
        let mut db = Database::default();
        let ws = Workspace::with_libraries(&mut db, self.ws.libraries(&self.db).clone());
        for (path, other) in self.ws.sources(&self.db) {
            if path != uri {
                ws.put(&mut db, path.clone(), other.text(&self.db).clone(), vec![]);
            }
        }
        let root = ws.put(&mut db, uri.into(), text, vec![]);
        root.update_shape(
            &mut db,
            src.keys(&self.db).clone(),
            src.stores(&self.db).clone(),
        );
        let open = self.docs.keys().cloned().collect();
        ws.load(&mut db, uri, &open);
        (db, ws, root)
    }

    fn refresh(&mut self, conn: &Connection) -> Result<()> {
        let open = self.docs.keys().cloned().collect::<BTreeSet<_>>();
        for (uri, doc) in &mut self.docs {
            if let Some(error) = self.local.as_ref().and_then(|local| local.error.as_ref()) {
                doc.publish(conn, vec![diagnostic(doc.src.text(&self.db), error)])?;
                continue;
            }
            let requirements = self.ws.load(&mut self.db, uri, &open);
            let mut lock_error = None;
            if self.keys.is_none()
                && uri.starts_with("file://")
                && let Some(path) = naktam_db::local_path(uri)
            {
                use naktam_db::lock::{self, external};
                match lock::read_project(path.as_ref()).and_then(|project| {
                    external::bind(
                        path.as_ref(),
                        &requirements,
                        project,
                        external::Bindings::Symbolic,
                    )
                    .map(|(inputs, _)| inputs)
                }) {
                    Ok(inputs) => doc.src.update_inputs(&mut self.db, &inputs),
                    Err(err) => {
                        doc.src.update_inputs(&mut self.db, &Default::default());
                        lock_error = Some(Diagnostic::new(None, format!("{err:#}")));
                    }
                }
            }
            let bundle = link(&self.db, self.ws, doc.src);
            if bundle.program.is_err()
                || doc.last.as_ref() != bundle.program.as_ref().ok()
                || doc.analysis.as_ref().is_none_or(|a| !a.errors.is_empty())
            {
                doc.analysis = Some(bundle.analyze_using(&mut doc.session));
                if let Ok(p) = &bundle.program {
                    doc.last = Some(p.clone())
                }
            }
            let checked = doc.analysis.as_ref().unwrap();
            let diagnostics: Vec<_> = lock_error
                .iter()
                .chain(&checked.errors)
                .map(|d| diagnostic_for(bundle, d))
                .collect();
            doc.publish(conn, diagnostics)?;
        }
        Ok(())
    }
    fn location(&self, bundle: &Bundle, span: &Span) -> Value {
        let (unit, s) = bundle.locate(span);
        let uri = self.docs.get(&unit.path).map_or(&unit.path, |doc| &doc.uri);
        json!({"uri":uri,"range":{"start":position(&unit.text,s.start),"end":position(&unit.text,s.end)}})
    }

    fn references(&self, target: &Value, include: bool, opened: Option<&str>) -> Value {
        let mut locations = vec![];
        for doc in self.docs.values() {
            let bundle = link(&self.db, self.ws, doc.src);
            for info in &doc.checked(&self.db, self.ws, bundle).info {
                if let Some(def) = &info.definition
                    && self.location(bundle, def) == *target
                {
                    let loc = self.location(bundle, &info.span);
                    // All fields introduced by one `...` share a definition site.
                    if let Some(name) = opened
                        && loc != *target
                    {
                        let (file, span) = bundle.locate(&info.span);
                        if file.text.get(span).map(canonical) != Some(canonical(name)) {
                            continue;
                        }
                    }
                    if (include || loc != *target) && !locations.contains(&loc) {
                        locations.push(loc)
                    }
                }
            }
        }
        json!(locations)
    }
    fn request(&self, method: &str, params: &Value) -> Value {
        let Some(uri) = params["textDocument"]["uri"].as_str() else {
            return Value::Null;
        };
        if method == "naktam/stdlibSource" {
            return naktam_db::STANDARD_LIBRARY
                .iter()
                .find(|m| m.uri == uri)
                .map_or(Value::Null, |m| json!(m.source));
        }
        // Never offer definitions or completions from a rejected graph.
        if self
            .local
            .as_ref()
            .is_some_and(|local| local.error.is_some())
        {
            return Value::Null;
        }
        let key = document_key(uri);
        let uri = key.as_str();
        let Some(doc) = self.docs.get(uri) else {
            return Value::Null;
        };
        let text = doc.src.text(&self.db);
        let bundle = link(&self.db, self.ws, doc.src);
        let report = doc.checked(&self.db, self.ws, bundle);
        let at = offset(text, &params["position"]);
        let info = info_at(report, at);
        let fallback = || {
            answer(
                method,
                text,
                at,
                doc.last.as_ref(),
                bundle.exports.keys().chain(&bundle.unqualified).cloned(),
                report,
            )
        };
        match method {
            "textDocument/definition" | "textDocument/references" => {
                let Some(def) = info.and_then(|i| i.definition.as_ref()) else {
                    return Value::Null;
                };
                let loc = self.location(bundle, def);
                if method.ends_with("references") {
                    let (file, span) = bundle.locate(def);
                    let opened = (file.text.get(span) == Some("..."))
                        .then(|| info.and_then(|i| text.get(i.span.clone())))
                        .flatten();
                    self.references(
                        &loc,
                        params["context"]["includeDeclaration"] == true,
                        opened,
                    )
                } else {
                    loc
                }
            }
            "textDocument/semanticTokens/full" => {
                let imports = naktam_db::parse(&self.db, doc.src)
                    .as_ref()
                    .map_or(&[][..], |file| file.imports.as_slice());
                semantic(text, report, imports)
            }
            "textDocument/codeAction" => {
                let start = offset(text, &params["range"]["start"]);
                let end = offset(text, &params["range"]["end"]);
                let mut actions = vec![];
                for i in &report.info {
                    if i.span.start > end || i.span.end < start || i.span.end > text.len() {
                        continue;
                    }
                    for replacement in &i.suggestions {
                        let range = &self.location(bundle, &i.span)["range"];
                        actions.push(json!({"title":format!("Fill hole with {replacement}"),"kind":"quickfix",
                            "edit":{"changes":{(doc.uri.clone()):[{"range":range,"newText":replacement}]}}}));
                    }
                }
                json!(actions)
            }
            "textDocument/hover" => {
                if let Some(goal) = report.errors.iter().find_map(|e| {
                    let r = e.span.as_ref()?;
                    if r.start <= at && at <= r.end {
                        e.goal.as_ref()
                    } else {
                        None
                    }
                }) {
                    return json!({"contents":{"kind":"plaintext","value":goal}});
                }
                if let Some(i) = info {
                    let name = &text[i.span.clone()];
                    let mut value = if by_symbol(name).is_some() || by_identifier(name).is_some() {
                        let qualifier = text[..i.span.start]
                            .strip_suffix('.')
                            .map(|left| {
                                let q = left
                                    .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                                    .next()
                                    .unwrap();
                                format!("{q}.")
                            })
                            .unwrap_or_default();
                        format!("{qualifier}{} : {}", canonical(name), i.ty)
                    } else if name.len() <= 60 && !name.contains('\n') {
                        format!("{name} : {}", i.ty)
                    } else {
                        i.ty.clone()
                    };
                    // The source reference retains its ordinary definition;
                    // inferred implementations add a trace at the same token.
                    for selected in report
                        .info
                        .iter()
                        .filter(|item| item.span == i.span && item.ty != i.ty && item.resolution)
                    {
                        value.push('\n');
                        value.push_str(&selected.ty);
                    }
                    return json!({"contents":{"kind":"plaintext","value":value},"range":self.location(bundle,&i.span)["range"]});
                }
                fallback()
            }
            "textDocument/completion" => {
                let prefix =
                    text[..at].trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
                if let Some(start) = field_position(prefix) {
                    let typed = &text[prefix.len()..at];
                    if let Some(items) = configuration_items(report, start, typed) {
                        return items;
                    }
                    // An unfinished label may parse as an unbound pun. Remove
                    // it and ask the checker for the remaining schema, not a
                    // list of names guessed from the library source.
                    if bundle.program.is_err()
                        && (text[at..].trim().is_empty() || !typed.is_empty())
                    {
                        let mut repaired = text.to_owned();
                        repaired.replace_range(prefix.len()..at, "");
                        if text[at..].trim().is_empty() {
                            repaired.push('}');
                        }
                        let (db, ws, root) = self.scratch(uri, doc.src, repaired);
                        if let Some(items) =
                            configuration_items(check_project(&db, ws, root), start, typed)
                        {
                            return items;
                        }
                    }
                }
                if let Some(before) = prefix.strip_suffix('"')
                    && import_path_position(&naktam_syntax::tokens(before))
                {
                    return json!(
                        std::iter::once("Std")
                            .chain(self.ws.libraries(&self.db).names_for(uri))
                            .map(|name| json!({"label":format!("{name}/")}))
                            .collect::<Vec<_>>()
                    );
                }
                if let Some(before) = prefix.strip_suffix("\"Std/")
                    && let tokens = naktam_syntax::tokens(before)
                    && import_path_position(&tokens)
                {
                    return json!(
                        naktam_db::STANDARD_LIBRARY
                            .iter()
                            .map(|m| json!({"label": m.uri.rsplit('/').next().unwrap()}))
                            .collect::<Vec<_>>()
                    );
                }
                if let Some(left) = prefix.strip_suffix('.') {
                    if let Some(items) =
                        inputs::complete(uri, text, left.len(), at, doc.last.as_ref(), report)
                    {
                        return items;
                    }
                    let name = left
                        .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .next()
                        .unwrap_or("");
                    let complete =
                        |exports: &BTreeSet<String>| {
                            let before = &left[..left.len() - name.len()];
                            let infix = prefix.len() == at
                                && naktam_syntax::tokens(before).last().is_some_and(
                                    |(_, token)| {
                                        matches!(*token, ")" | "]" | "}")
                                            || token.starts_with(|c: char| {
                                                c.is_ascii_alphanumeric() || c == '_' || c == '"'
                                            })
                                    },
                                );
                            let mut names = exports.clone();
                            if infix {
                                names.extend(exports.iter().filter_map(|n| {
                                    by_identifier(n).map(|op| op.symbol.to_string())
                                }));
                            }
                            labels(names.iter())
                        };
                    if let Some(exports) = bundle.exports.get(name) {
                        return complete(exports);
                    }
                    let receiver = report
                        .info
                        .iter()
                        .filter(|i| i.span.end == left.len() && !i.fields.is_empty())
                        .min_by_key(|i| i.span.len());
                    if let Some(i) = receiver {
                        return labels(i.fields.iter());
                    }
                    // An unfinished projection has no AST. Check the same document with
                    // just the trailing dot removed, without changing its Salsa revision.
                    if bundle.program.is_err() {
                        let mut scratch = text.to_owned();
                        scratch.remove(left.len());
                        let (db, ws, root) = self.scratch(uri, doc.src, scratch);
                        let b = link(&db, ws, root);
                        if let Some(exports) = b.exports.get(name) {
                            return complete(exports);
                        }
                        let r = check_project(&db, ws, root);
                        if let Some(i) = r
                            .info
                            .iter()
                            .find(|i| i.span.end == left.len() && !i.fields.is_empty())
                        {
                            return labels(i.fields.iter());
                        }
                    }
                }
                if let Some(i) = info
                    && !i.suggestions.is_empty()
                {
                    return labels(i.suggestions.iter());
                }
                fallback()
            }
            _ => Value::Null,
        }
    }
}
fn canonical(name: &str) -> &str {
    by_symbol(name).map_or(name, |op| op.identifier)
}
fn labels<'a>(items: impl Iterator<Item = &'a String>) -> Value {
    json!(
        items
            .map(|label| json!({"label":label}))
            .collect::<Vec<_>>()
    )
}
fn libraries(options: &Value) -> Result<naktam_db::Libraries> {
    let mut roots = naktam_db::Libraries::default();
    if let Some(value) = options.get("libraries") {
        for (name, dir) in value
            .as_object()
            .context("libraries must map names to directories")?
        {
            let path = std::path::Path::new(dir.as_str().context("expected a library directory")?);
            ensure!(
                path.is_absolute(),
                "library `{name}` needs an absolute path"
            );
            roots.add(name, path)?;
        }
    }
    Ok(roots)
}

fn workspace_libraries(init: &Value) -> Result<naktam_db::Libraries> {
    let mut roots = libraries(&init["initializationOptions"])?;
    if let Some(dir) = init["rootUri"].as_str().and_then(naktam_db::local_path)
        && let Some(package) = naktam_db::packages::discover(std::path::Path::new(&dir))?
    {
        naktam_db::packages::resolve(&package, &mut roots, None)?;
    }
    Ok(roots)
}

struct LocalWorkspace {
    root: PathBuf,
    file: PathBuf,
    error: Option<Diagnostic>,
}

impl LocalWorkspace {
    fn from_init(init: &Value) -> Result<Option<Self>> {
        let options = &init["initializationOptions"];
        let Some(value) = options.get("workspace") else {
            return Ok(None);
        };
        let path = value
            .as_str()
            .filter(|s| !s.is_empty())
            .context("workspace must be a nonempty file path")?;
        ensure!(
            options
                .get("libraries")
                .is_none_or(|v| v.as_object().is_some_and(|m| m.is_empty())),
            "cannot combine workspace and libraries"
        );
        let dir = init["rootUri"]
            .as_str()
            .and_then(naktam_db::local_path)
            .filter(|s| Path::new(s).is_absolute())
            .context("workspace requires a local rootUri")?;
        let root = naktam_db::packages::discover(Path::new(&dir))?
            .context("workspace requires a package at rootUri")?;
        Ok(Some(Self {
            root,
            file: Path::new(&dir).join(path),
            error: None,
        }))
    }

    // A partially saved TOML file or a stale lock is recoverable. Stay alive
    // and surface the resolver diagnostic instead of falling back to pins.
    fn resolve(&mut self) -> naktam_db::Libraries {
        match naktam_db::packages::workspace(&self.root, &self.file) {
            Ok(local) => {
                self.error = None;
                local.libraries
            }
            Err(error) => {
                self.error = Some(Diagnostic::new(
                    None,
                    format!("workspace {}: {error:#}", self.file.display()),
                ));
                Default::default()
            }
        }
    }
}

fn capabilities() -> Value {
    json!({
        "textDocumentSync": 1, "hoverProvider": true,
        "completionProvider": {"triggerCharacters": [".", "?", "/"]},
        "definitionProvider": true, "referencesProvider": true, "codeActionProvider": true,
        "semanticTokensProvider": {"legend": {"tokenTypes": TOKEN_TYPES, "tokenModifiers": []}, "full": true}
    })
}

impl Server {
    fn new(init: Value) -> Result<Self> {
        let keys = serde_json::from_value(init["initializationOptions"]["inputs"].clone())
            .unwrap_or_default();
        let mut db = Database::default();
        let mut local = LocalWorkspace::from_init(&init)?;
        let libraries = match &mut local {
            Some(local) => local.resolve(),
            None => workspace_libraries(&init)?,
        };
        let ws = Workspace::with_libraries(&mut db, libraries);
        Ok(Self {
            db,
            ws,
            docs: BTreeMap::new(),
            keys,
            local,
        })
    }

    fn dispatch(&mut self, conn: &Connection, msg: Message) -> Result<()> {
        match msg {
            Message::Request(req) => {
                let response = if matches!(
                    req.method.as_str(),
                    "textDocument/hover"
                        | "naktam/stdlibSource"
                        | "textDocument/completion"
                        | "textDocument/definition"
                        | "textDocument/references"
                        | "textDocument/codeAction"
                        | "textDocument/semanticTokens/full"
                ) {
                    Response::new_ok(req.id, self.request(&req.method, &req.params))
                } else {
                    Response::new_err(req.id, -32601, "unsupported method".into())
                };
                conn.sender.send(Message::Response(response))?;
            }
            Message::Notification(n) => {
                if n.method == "workspace/didChangeWatchedFiles" {
                    if let Some(local) = &mut self.local
                        && self.ws.update_libraries(&mut self.db, local.resolve())
                    {
                        for doc in self.docs.values_mut() {
                            doc.last = None;
                            doc.session = Default::default();
                            doc.analysis = None;
                        }
                    }
                    self.refresh(conn)?;
                    return Ok(());
                }
                let d = &n.params["textDocument"];
                let Some(uri) = d["uri"].as_str() else {
                    return Ok(());
                };
                let key = document_key(uri);
                let text = match n.method.as_str() {
                    "textDocument/didOpen" => d["text"].as_str(),
                    "textDocument/didChange" => n.params["contentChanges"]
                        .as_array()
                        .and_then(|c| c.last())
                        .and_then(|x| x["text"].as_str()),
                    "textDocument/didClose" => {
                        if let Some(doc) = self.docs.remove(&key) {
                            self.ws.remove(&mut self.db, &key);
                            conn.sender.send(Message::Notification(Notification::new(
                                "textDocument/publishDiagnostics".into(),
                                json!({"uri":doc.uri,"diagnostics":[]}),
                            )))?;
                            self.refresh(conn)?;
                        }
                        return Ok(());
                    }
                    _ => return Ok(()),
                };
                let Some(text) = text else { return Ok(()) };
                let src = if let Some(doc) = self.docs.get(&key) {
                    doc.src.edit(&mut self.db, text.into());
                    doc.src
                } else {
                    self.ws.put(
                        &mut self.db,
                        key.clone(),
                        text.into(),
                        self.keys.clone().unwrap_or_default(),
                    )
                };
                let doc = self.docs.entry(key).or_insert_with(|| Document {
                    uri: uri.into(),
                    src,
                    version: Value::Null,
                    last: None,
                    session: Default::default(),
                    analysis: None,
                    published: None,
                });
                doc.version = d["version"].clone();
                self.refresh(conn)?;
            }
            _ => (),
        }
        Ok(())
    }
}

#[cfg(not(target_os = "wasi"))]
fn main() -> Result<()> {
    let (conn, io) = Connection::stdio();
    let mut server = Server::new(conn.initialize(capabilities())?)?;
    for msg in &conn.receiver {
        if let Message::Request(req) = &msg
            && conn.handle_shutdown(req)?
        {
            break;
        }
        server.dispatch(&conn, msg)?;
    }
    drop(conn);
    io.join()?;
    Ok(())
}

// WASI preview 1 cannot spawn the reader and writer threads used by
// Connection::stdio. Drain all outgoing messages before blocking on stdin.
#[cfg(target_os = "wasi")]
fn main() -> Result<()> {
    let (conn, out) = Connection::memory();
    let mut input = std::io::stdin().lock();
    let mut output = std::io::stdout().lock();
    let Some(Message::Request(init)) = Message::read(&mut input)? else {
        return Ok(());
    };
    ensure!(init.method == "initialize", "expected initialize");
    let mut server = Server::new(init.params)?;
    Message::Response(Response::new_ok(
        init.id,
        json!({"capabilities": capabilities()}),
    ))
    .write(&mut output)?;
    while let Some(msg) = Message::read(&mut input)? {
        match msg {
            Message::Request(req) if req.method == "shutdown" => {
                Message::Response(Response::new_ok(req.id, ())).write(&mut output)?;
            }
            Message::Notification(n) if n.method == "exit" => break,
            msg => server.dispatch(&conn, msg)?,
        }
        for reply in out.receiver.try_iter() {
            reply.write(&mut output)?;
        }
    }
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn local_workspace_requires_an_explicit_file_and_consumer() {
        assert!(LocalWorkspace::from_init(&json!({})).unwrap().is_none());
        for (options, expected) in [
            (json!({"workspace":""}), "nonempty file path"),
            (json!({"workspace":42}), "nonempty file path"),
            (json!({"workspace":"dev.toml"}), "local rootUri"),
            (
                json!({"workspace":"dev.toml", "libraries":{"Math":"/math"}}),
                "cannot combine",
            ),
        ] {
            let err = LocalWorkspace::from_init(&json!({"initializationOptions":options}))
                .err()
                .unwrap();
            assert!(err.to_string().contains(expected), "{err}");
        }
    }

    #[test]
    fn diagnostics_bound_messages_without_moving_utf16_ranges() {
        let prefix = "🍵".repeat(2000);
        let src = format!("{prefix}bad");
        let d = Diagnostic::new(prefix.len()..src.len(), "🍵".repeat(3000));
        let shown = diagnostic(&src, &d);
        assert_eq!(shown["range"]["start"]["character"], 4000);
        assert_eq!(shown["range"]["end"]["character"], 4003);
        let message = shown["message"].as_str().unwrap();
        assert!(message.len() <= 8192 && message.contains("check --verbose"));
    }
    fn scope(text: &str, at: usize, p: Option<&Program>) -> (BTreeMap<String, Expr>, Option<Expr>) {
        checked_scope(text, at, p, &Analysis::default())
    }
    #[test]
    fn configuration_completion_uses_checked_schema_and_omits_supplied_fields() {
        let uri = "untitled:defaults";
        let mut server = Server::new(json!({})).unwrap();
        let src = server
            .ws
            .put(&mut server.db, uri.into(), String::new(), vec![]);
        server.docs.insert(
            uri.into(),
            Document {
                uri: uri.into(),
                src,
                version: json!(1),
                last: None,
                session: Default::default(),
                analysis: None,
                published: None,
            },
        );
        let header = r#"!{ D = "Std/Defaults.nk" }
Result : Type
Result = { name : Text, flags : List Text, parallel : Bool }
main : Result
main = D.complete { flags = ["x"], parallel = True } "#;
        for (tail, names) in [
            ("{ flags = [], |}", vec!["name", "parallel"]),
            ("{ flags = [], pa|", vec!["parallel"]),
            ("{ na| }", vec!["name"]),
        ] {
            let at = header.len() + tail.find('|').unwrap();
            let text = format!("{header}{}", tail.replace('|', ""));
            src.edit(&mut server.db, text.clone());
            let items = server.request(
                "textDocument/completion",
                &json!({"textDocument":{"uri":uri},"position":position(&text,at)}),
            );
            let labels: Vec<_> = items
                .as_array()
                .unwrap()
                .iter()
                .map(|x| x["label"].as_str().unwrap())
                .collect();
            assert_eq!(labels, names, "{tail}: {items}");
            for item in items.as_array().unwrap() {
                assert_eq!(
                    item["detail"],
                    if item["label"] == "name" {
                        "required: Text"
                    } else {
                        "optional: Bool"
                    }
                );
            }
            assert_eq!(src.text(&server.db), &text);
        }
        assert_eq!(field_position("f { flags = [1, "), None);
    }

    #[test]
    fn library_buffers_navigation_diagnostics_and_scratch_completion_agree() {
        let tmp = tempfile::tempdir().unwrap();
        let dir = tmp.path().join("math proofs");
        std::fs::create_dir_all(dir.join("Group")).unwrap();
        let file = dir.join("Group/Basic.nk");
        std::fs::write(&file, "n = 0\n{ n }").unwrap();
        let uri = format!("file://{}/main.nk", tmp.path().display());
        let dep = format!(
            "file://{}/math%20proofs/Group/Basic.nk",
            tmp.path().display()
        );
        let mut db = Database::default();
        std::fs::write(
            tmp.path().join("naktam.toml"),
            "[package]\nname = \"App\"\nsource = \".\"\n\n[dependencies]\nMath = { path = \"math proofs\" }\n",
        )
        .unwrap();
        std::fs::write(
            dir.join("naktam.toml"),
            "[package]\nname = \"Math\"\nsource = \".\"\npublic = [\"Group/Basic.nk\"]\n[dependencies]\nBase = { path = '../base' }\n",
        )
        .unwrap();
        let base = tmp.path().join("base");
        std::fs::create_dir(&base).unwrap();
        std::fs::write(
            base.join("naktam.toml"),
            "[package]\nname='Base'\nsource='.'\npublic=['N.nk']\n",
        )
        .unwrap();
        std::fs::write(base.join("N.nk"), "{ value = 1 }").unwrap();
        let init = json!({"rootUri":format!("file://{}",tmp.path().display())});
        assert!(
            workspace_libraries(&init)
                .unwrap_err()
                .to_string()
                .contains("naktam package resolve")
        );
        naktam_db::packages::resolve(
            tmp.path(),
            &mut Default::default(),
            Some(|_, _| panic!("unexpected fetch")),
        )
        .unwrap();
        let roots = workspace_libraries(&init).unwrap();
        assert!(roots.has_root("Math", &dir).unwrap());
        assert!(roots.package_digest("Math").is_some());
        assert_eq!(roots.names_for(&uri).collect::<Vec<_>>(), ["Math"]);
        assert_eq!(roots.names_for(&dep).collect::<Vec<_>>(), ["Base"]);
        let ws = Workspace::with_libraries(&mut db, roots);
        let text = "!{ B = \"Math/Group/Basic.nk\" }\nmain = B.n + 1";
        let src = ws.put(&mut db, uri.clone(), text.into(), vec![]);
        let doc = |src, uri: &str| Document {
            uri: uri.into(),
            src,
            version: json!(1),
            last: None,
            session: Default::default(),
            analysis: None,
            published: None,
        };
        let mut server = Server {
            db,
            ws,
            docs: BTreeMap::from([(uri.clone(), doc(src, &uri))]),
            keys: None,
            local: None,
        };
        let (conn, _client) = Connection::memory();
        server.refresh(&conn).unwrap();
        let request =
            |server: &Server, method: &str, at| {
                server.request(method,
            &json!({"textDocument":{"uri":uri},"position":position(src.text(&server.db), at)}))
            };
        let def = request(
            &server,
            "textDocument/definition",
            text.find("B.n").unwrap() + 2,
        );
        assert_eq!(def["uri"], dep);
        assert_eq!(def["range"]["start"], json!({"line":0, "character":0}));
        let open = ws.put(
            &mut server.db,
            dep.clone(),
            "n = True\n{ n }".into(),
            vec![],
        );
        server.docs.insert(dep.clone(), doc(open, &dep));
        server.refresh(&conn).unwrap();
        assert!(!check_project(&server.db, ws, src).errors.is_empty());
        open.edit(
            &mut server.db,
            "!{ B = \"Base/N.nk\" }\nn = B.value + 2\nunsaved = 4\n{ n, unsaved }".into(),
        );
        server.refresh(&conn).unwrap();
        link(&server.db, ws, src).verify_reduced().unwrap();
        let unfinished = text.split_once("B.n").unwrap().0.to_owned() + "B.";
        src.edit(&mut server.db, unfinished.clone());
        let items = request(&server, "textDocument/completion", unfinished.len());
        assert!(
            items
                .as_array()
                .unwrap()
                .contains(&json!({"label":"unsaved"})),
            "{items}"
        );
        let items = request(
            &server,
            "textDocument/completion",
            text.find("Math").unwrap(),
        );
        assert!(
            items
                .as_array()
                .unwrap()
                .contains(&json!({"label":"Math/"}))
        );
        src.edit(&mut server.db, text.into());
        server.docs.remove(&dep);
        ws.remove(&mut server.db, &dep);
        std::fs::write(&file, "n : Nat\nn = False\n{ n }").unwrap();
        server.refresh(&conn).unwrap();
        let error = &server.docs[&uri].published.as_ref().unwrap()["diagnostics"][0];
        assert!(
            error["message"].as_str().unwrap().contains("Basic.nk:2:5"),
            "{error}"
        );
        assert_eq!(error["range"]["start"], json!({"line":0, "character":7}));
        std::fs::remove_file(&file).unwrap();
        server.refresh(&conn).unwrap();
        assert!(
            check_project(&server.db, ws, src).errors[0]
                .message
                .contains("missing module")
        );
    }

    #[test]
    fn qualified_operators_share_editor_references() {
        let mut db = Database::default();
        let ws = Workspace::new(&db, BTreeMap::new());
        let uri = "main.nk";
        let text = "!{ F = \"Std/Function.nk\" }\nmain = 3 F.& (F._&_ 1 _+_)";
        let src = ws.put(&mut db, uri.into(), text.into(), vec![]);
        let doc = Document {
            uri: uri.into(),
            src,
            version: Value::Null,
            last: None,
            session: Default::default(),
            analysis: None,
            published: None,
        };
        let server = Server {
            db,
            ws,
            docs: BTreeMap::from([(uri.into(), doc)]),
            keys: None,
            local: None,
        };
        let request = |method, at| {
            server.request(
                method,
                &json!({"textDocument":{"uri":uri}, "position":position(text, at)}),
            )
        };
        let at = text.find('&').unwrap();
        let prefix = text.find("_&_").unwrap();
        let def = request("textDocument/definition", at);
        assert_eq!(def["uri"], "naktam-std:///Std/Function.nk");
        assert_eq!(def, request("textDocument/definition", prefix));
        assert_ne!(def, request("textDocument/definition", at - 2));
        let references = request("textDocument/references", at);
        let sites: Vec<_> = references
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["uri"] == uri)
            .map(|r| r["range"]["start"].clone())
            .collect();
        assert_eq!(sites, [position(text, at), position(text, prefix)]);
        let hover = request("textDocument/hover", at);
        assert_eq!(
            hover["contents"]["value"],
            "F._&_ : Nat -> (Nat -> Nat) -> Nat"
        );
        for (pos, label) in [(at, "&"), (prefix + 1, "_&_")] {
            assert!(
                request("textDocument/completion", pos)
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|x| x["label"] == label)
            );
        }
    }
    #[test]
    fn module_aliases_are_namespaces_and_former_keywords_are_names() {
        let text = "!{ import = \"Lib.nk\" }\nrec = 1\nmodule = import.as\n{ export = rec }";
        let file = naktam_syntax::parse(text).unwrap();
        let result = semantic(text, &Analysis::default(), &file.imports);
        let kinds: Vec<_> = result["data"]
            .as_array()
            .unwrap()
            .chunks_exact(5)
            .map(|token| token[3].as_u64().unwrap())
            .collect();
        assert_eq!(kinds, [8, 0, 8, 7, 4, 8, 6, 4, 8, 0, 8, 5, 4, 8, 4]);
    }
    #[test]
    fn artifact_aliases_are_values_not_module_namespaces() {
        let text = r#"!{ note : Ref Text = "doc" }"#;
        let file = naktam_syntax::parse(text).unwrap();
        let tokens = semantic(text, &Analysis::default(), &file.imports);
        let kinds: Vec<_> = tokens["data"]
            .as_array()
            .unwrap()
            .chunks_exact(5)
            .map(|token| token[3].as_u64().unwrap())
            .collect();
        assert_eq!(kinds, [8, 4, 8, 1, 1, 8, 7]);
        assert!(!import_path_position(&naktam_syntax::tokens(
            "!{ note : Ref Text = "
        )));
        assert!(import_path_position(&naktam_syntax::tokens(
            r#"!{ note : Ref Text = "doc", P = "#
        )));
    }
    #[test]
    fn import_patterns_keep_module_completion_and_highlight_selected_names() {
        let text = r#"!{ {map = transform, sum} = "Std/List.nk", _ = "Std/Maybe.nk" }
main = sum (transform NatSucc [1])"#;
        let file = naktam_syntax::parse(text).unwrap();
        let program = naktam_db::compile(text.into(), vec![]).unwrap();
        let report = naktam_verify::analyze(&program);
        assert!(report.errors.is_empty(), "{:?}", report.errors);
        let tokens = semantic(text, &report, &file.imports);
        let kinds = tokens["data"]
            .as_array()
            .unwrap()
            .chunks_exact(5)
            .map(|t| t[3].as_u64().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(&kinds[..9], &[8, 5, 8, 2, 2, 8, 7, 4, 8]);
        for prefix in ["!{ {...} = ", r#"!{ {map} = "List.nk", M = "#] {
            assert!(import_path_position(&naktam_syntax::tokens(prefix)));
        }
        for prefix in ["!{ {map = ", r#"!{ {map} = "List.nk" } main = "#] {
            assert!(!import_path_position(&naktam_syntax::tokens(prefix)));
        }
    }
    #[test]
    fn inductive_names_and_parameters_are_highlighted_before_checking() {
        let text = "Sum ::= a => b => { Left : a -> Sum a b; }";
        let result = semantic(text, &Analysis::default(), &[]);
        let kinds: Vec<_> = result["data"]
            .as_array()
            .unwrap()
            .chunks_exact(5)
            .take(6)
            .map(|token| TOKEN_TYPES[token[3].as_u64().unwrap() as usize])
            .collect();
        assert_eq!(
            kinds,
            [
                "type",
                "operator",
                "parameter",
                "operator",
                "parameter",
                "operator"
            ]
        );
    }
    #[test]
    fn completion_includes_checked_prelude_and_generated_eliminators() {
        let text = "main = con";
        let suggestions = answer(
            "textDocument/completion",
            text,
            text.len(),
            None,
            std::iter::empty(),
            &Analysis::default(),
        );
        for label in [
            "transport",
            "cast",
            "rewrite",
            "cong",
            "congType",
            "sym",
            "trans",
            "NatZero",
            "NatSucc",
            "ListNil",
            "ListCons",
            "iterNat",
            "recList",
            "inductNat",
            "foldList",
        ] {
            assert!(
                suggestions
                    .as_array()
                    .unwrap()
                    .contains(&json!({"label":label}))
            );
        }
    }
    #[test]
    fn local_scope() {
        let text = "main = { x = 2; { y = x; y }; }";
        let (s, _) = scope(text, text.find("y }").unwrap(), None);
        assert!(s.contains_key("x") && s.contains_key("y"));
        let (s, _) = scope(text, text.len(), None);
        assert!(!s.contains_key("y"));
    }
    #[test]
    fn annotated_scope_in_unfinished_block() {
        let text = "main = { xs : List Nat = []; f : @{a : Type} -> a -> a = x => x; ";
        let (s, _) = scope(text, text.find("[]").unwrap(), None);
        assert!(!s.contains_key("xs"));
        let (s, _) = scope(text, text.len(), None);
        assert_eq!(show(&s["xs"]), "List Nat");
        assert_eq!(show(&s["f"]), "@{a : Type} -> a -> a");
        assert!(!s.contains_key("Nat") && !s.contains_key("a"));
    }
    #[test]
    fn completion_skips_the_symbolic_inputs_of_a_module_helper() {
        let src = r#"!{ p = "input:tools", O = "Std/Object.nk" }
helper : Nat -> O.ProducerRef
helper = count => p.editor"#;
        let program = naktam_db::compile(src.into(), vec!["input:tools#editor".into()]).unwrap();
        let (names, _) = scope(src, src.len(), Some(&program));
        assert_eq!(show(&names["count"]), "Nat");
    }
    #[test]
    fn hidden_binders_use_local_names_in_completion_and_highlighting() {
        let src = "f : @{a : Type} -> ?{d : Equal a} -> Nat\nf = @{t} => ?{impl} => 1";
        let program = naktam_db::compile(src.into(), vec![]).unwrap();
        let (names, _) = scope(src, src.len(), Some(&program));
        assert_eq!(show(&names["t"]), "Type");
        assert!(names.contains_key("impl") && !names.contains_key("d") && !names.contains_key("a"));
        let src = "f = @{t : Type} => ?{impl : Equal t} => ";
        let (names, _) = scope(src, src.len(), None);
        assert_eq!(show(&names["impl"]), "Equal t");
        let result = semantic(src, &Analysis::default(), &[]);
        assert_eq!(
            result["data"]
                .as_array()
                .unwrap()
                .chunks_exact(5)
                .filter(|t| t[3] == 3)
                .count(),
            2
        );
    }
    #[test]
    fn record_pattern_fields_are_local_parameters() {
        let src = r"f : { x : Nat, y : Bool } -> Nat
f = \{ { x, y } => x; }
main = 0";
        let program = naktam_db::compile(src.into(), vec![]).unwrap();
        let (names, _) = scope(src, src.find("x;").unwrap(), Some(&program));
        assert_eq!(show(&names["x"]), "Nat");
        assert_eq!(show(&names["y"]), "Bool");
        assert!(!scope(src, src.len(), Some(&program)).0.contains_key("x"));
        let src = "f = @{_} => ?{{ pure, bind }} => ";
        let (names, _) = scope(src, src.len(), None);
        assert!(names.contains_key("pure") && names.contains_key("bind"));
        assert!(!names.contains_key("{"));
        for src in [src, r"f = \{ { x, y } => x; }"] {
            let result = semantic(src, &Analysis::default(), &[]);
            let params = result["data"]
                .as_array()
                .unwrap()
                .chunks_exact(5)
                .filter(|t| t[3] == 3)
                .count();
            assert_eq!(params, if src.contains("@{") { 3 } else { 2 });
        }
    }
    #[test]
    fn nested_record_patterns_scope_only_their_own_arm() {
        let src = r"f : { opt : Maybe Nat, inner : { x : Nat } } -> Nat
f = \{ { opt = Just n, inner = { x = y } } => n + y; { inner = { x } } => x; }";
        let program = naktam_db::compile(src.into(), vec![]).unwrap();
        let (first, _) = scope(src, src.find("n + y").unwrap(), Some(&program));
        assert_eq!(show(&first["y"]), "Nat");
        assert!(first.contains_key("n"));
        for name in ["opt", "inner", "Just", "x", "="] {
            assert!(!first.contains_key(name));
        }
        let (second, _) = scope(src, src.find("x;").unwrap(), Some(&program));
        assert_eq!(show(&second["x"]), "Nat");
        assert!(!second.contains_key("n") && !second.contains_key("y"));
        let result = semantic(src, &Analysis::default(), &[]);
        assert_eq!(
            result["data"]
                .as_array()
                .unwrap()
                .chunks_exact(5)
                .filter(|t| t[3] == 3)
                .count(),
            3
        );
        let unfinished = "f = @{{ inner = { x = n } } : { inner : { x : Nat } }} => ";
        let (names, _) = scope(unfinished, unfinished.len(), None);
        assert_eq!(show(&names["n"]), "Nat");
        let unfinished = "f = ?{{ inner = { equal = eq } }} => ";
        let (names, _) = scope(unfinished, unfinished.len(), None);
        assert!(names.contains_key("eq") && !names.contains_key("equal"));
    }
    #[test]
    fn record_rest_completes_only_unselected_fields_in_scope() {
        let src = r"f : { name : Text, size : Nat } -> Text
f = \{ { name = alias, ... } => alias; }
main = 0";
        let p = naktam_db::compile(src.into(), vec![]).unwrap();
        let (names, _) = scope(src, src.find("alias;").unwrap(), Some(&p));
        assert_eq!(show(&names["size"]), "Nat");
        assert_eq!(show(&names["alias"]), "Text");
        assert!(!names.contains_key("name") && !names.contains_key("..."));
        assert!(!scope(src, src.len(), Some(&p)).0.contains_key("size"));
        let hidden = "f = @{{...} : { x : Nat }} => ";
        assert_eq!(show(&scope(hidden, hidden.len(), None).0["x"]), "Nat");
        let src = "D : Type\nD = { run : Nat -> Nat }\nf : ?{D} -> Nat\nf = ?{{...}} => run 5";
        let p = naktam_db::compile(src.into(), vec![]).unwrap();
        let report = naktam_verify::analyze(&p);
        assert!(report.errors.is_empty(), "{:?}", report.errors);
        let (names, _) = checked_scope(src, src.len(), Some(&p), &report);
        assert!(names.contains_key("run"));
        let rest = src.find("...").unwrap();
        assert_eq!(
            info_at(&report, src.find("run 5").unwrap())
                .unwrap()
                .definition,
            Some(rest..rest + 3)
        );
    }
    #[test]
    fn dictionary_and_monadic_scope() {
        let src = "f : @{a : Type} -> (x : a) -> ?{p : x === x} -> ?{eq : Equal a} -> Bool\nf = x => eq.equal x x";
        let program = naktam_db::compile(src.into(), vec![]).unwrap();
        let (names, _) = scope(src, src.len(), Some(&program));
        assert_eq!(show(&names["a"]), "Type");
        assert_eq!(show(&names["p"]), "x === x");
        assert_eq!(show(&names["eq"]), "Equal a");
        assert!(show(&program.types["f"]).contains("?{eq : Equal a}"));
        let src = "main = { _ <- Just 0; x : Nat <- Just 1; y <- Just x; ";
        let (names, _) = scope(src, src.find("Just 1").unwrap(), None);
        assert!(!names.contains_key("x"));
        let (names, _) = scope(src, src.len(), None);
        assert_eq!(show(&names["x"]), "Nat");
        assert!(names.contains_key("y") && !names.contains_key("_"));
    }
    #[test]
    fn workspace_completions_follow_the_embedded_library() {
        let mut db = Database::default();
        let workspace = Workspace::new(&db, BTreeMap::new());
        let src = r#"!{ B = "Std/Build.nk", F = "Std/File.nk", Cmd = "Std/Process.nk" }
main = B.workspace"#;
        let source = workspace.put(&mut db, "main.nk".into(), src.into(), vec![]);
        let bundle = link(&db, workspace, source);
        for (module, names) in [
            ("B", &["workspace", "workspaceBytes", "forEach"][..]),
            ("F", &["readLocal", "writeBytes"][..]),
            ("Cmd", &["execute", "capture"][..]),
        ] {
            for &name in names {
                assert!(bundle.exports[module].contains(name));
            }
        }
        assert!(!bundle.exports["B"].contains("Step"));
    }
    #[test]
    fn open_record_completion_uses_only_evidence_for_the_receiver() {
        let text = r#"!{ R = "Std/Record.nk" }
f : @{a : Type} -> @{b : Type} -> @{ks : List Text}
  -> ?{R.Has "name" Text a} -> ?{R.Path "size" Nat b}
  -> a -> R.Row ks b -> Nat
f = x => y => y.size"#;
        let p = naktam_db::compile(text.into(), vec![]).unwrap();
        for (receiver, label) in [("x", "name"), ("y", "size")] {
            let input = text.replace("y.size", &format!("{receiver}."));
            assert_eq!(
                answer(
                    "textDocument/completion",
                    &input,
                    input.len(),
                    Some(&p),
                    std::iter::empty(),
                    &Analysis::default()
                ),
                json!([{"label":label}])
            );
        }
    }

    #[test]
    fn membership() {
        let text = "f : @{k : List Text} -> ?{Requires [\"hello\"] k} -> Packages k -> Text\nf = p => p.hello";
        let program = naktam_db::compile(text.into(), vec![]).unwrap();
        assert_eq!(
            answer(
                "textDocument/completion",
                text,
                text.len() - 5,
                Some(&program),
                std::iter::empty(),
                &Analysis::default()
            ),
            json!([{"label":"hello"}])
        )
    }
}
