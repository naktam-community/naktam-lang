//! Completion for a static provider projection, including an unfinished body.
use super::{Analysis, Program, checked_scope, position};
use naktam_db::lock::discovery::Index;
use naktam_syntax::{module_component, provider_name, tokens};
use serde_json::{Value, json};

// Only parse the completed import map. Walk backwards over static projections
// so `x.plugins.` cannot accidentally match a `plugins` namespace alias.
fn receiver(text: &str, dot: usize) -> Option<(&str, String)> {
    let mut ts = tokens(&text[..=dot]);
    if ts.first()?.1 != "!{" || ts.pop()? != (dot, ".") {
        return None;
    }
    let mut parts = Vec::new();
    let alias = loop {
        let (_, token) = ts.pop()?;
        if token == "]" {
            let key = ts.pop()?.1.strip_prefix('"')?.strip_suffix('"')?;
            if ts.pop()?.1 != "[" || !provider_name(key) {
                return None;
            }
            parts.push(key);
        } else if module_component(token) {
            if ts.last()?.1 != "." {
                break token;
            }
            ts.pop();
            parts.push(token);
        } else {
            return None;
        }
    };
    let mut depth = 0;
    let (end, _) = ts.into_iter().find(|(_, token)| {
        if token.ends_with('{') {
            depth += 1;
        }
        if *token == "}" {
            depth -= 1;
        }
        depth == 0
    })?;
    let file = naktam_syntax::parse(&text[..=end]).ok()?;
    let import = file.imports.iter().find(|i| i.binding.name == alias)?;
    let mut scope = import
        .input_namespace()?
        .split('^')
        .next()?
        .replace('#', ".");
    for member in parts.into_iter().rev() {
        scope.push('.');
        scope.push_str(member);
    }
    Some((alias, scope))
}

pub(super) fn complete(
    uri: &str,
    text: &str,
    dot: usize,
    at: usize,
    program: Option<&Program>,
    report: &Analysis,
) -> Option<Value> {
    let (alias, scope) = receiver(text, dot)?;
    if checked_scope(text, at, program, report)
        .0
        .contains_key(alias)
    {
        return None;
    }
    let path = naktam_db::local_path(uri)?;
    let index = Index::for_document(path.as_ref()).ok()?;
    let mut list = index.list(&scope).ok()?;
    // A damaged optional cache must not hide locked members.
    let _ = list.read_cache();
    let typed = &text[dot + 1..at];
    let end = text.len()
        - text[at..]
            .trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_')
            .len();
    let range = json!({"start":position(text, dot), "end":position(text, end)});
    let items = list
        .names
        .iter()
        .filter(|name| name.starts_with(typed))
        .map(|name| {
            if module_component(name) {
                json!({"label":name})
            } else {
                // Replace the dot as well: p.some-name would parse as subtraction.
                json!({"label":name,"filterText":format!(".{name}"),
                "textEdit":{"range":range,"newText":format!("[\"{name}\"]")}})
            }
        })
        .collect::<Vec<_>>();
    Some(Value::Array(items))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn nested_documents_use_the_entrys_pinned_cache_without_running_nix() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        fs::create_dir_all(root.join("src/ui")).unwrap();
        fs::write(root.join("src/Main.nk"), "main = 0").unwrap();
        fs::write(root.join("naktam.toml"), "[package]\nname='App'\n[targets]\ndefault='Main.nk'\n[inputs.base]\ntype='flake'\nurl='registry'\n[inputs.plugins]\nfrom='base'\nprefix='suite'\n").unwrap();
        fs::write(root.join("src/naktam.lock"), concat!(
            "# naktam.lock v5\n",
            r#"[{"url":"pinned","flakes":["registry"]},{"input":"plugins","source":{"type":"flake","url":"registry","prefix":"suite"}}]"#,
            "\ninput:plugins#editor=drv:/nix/store/editor.drv\n"
        )).unwrap();
        let index = Index::open(&root.join("src/Main.nk")).unwrap();
        let cache = index.list("plugins").unwrap().flake.unwrap().cache;
        let uri = format!("file://{}/src/ui/Editing.nk", root.display());
        let text = "!{ p = \"input:plugins\" }\nmain = p.";
        let suggest = || {
            complete(
                &uri,
                text,
                text.len() - 1,
                text.len(),
                None,
                &Analysis::default(),
            )
            .unwrap()
        };
        assert_eq!(suggest(), json!([{"label":"editor"}]));
        fs::create_dir_all(cache.parent().unwrap()).unwrap();
        fs::write(&cache, r#"["rust", "editor", "invalid.name"]"#).unwrap();
        assert_eq!(suggest(), json!([{"label":"editor"},{"label":"rust"}]));
        fs::write(&cache, "broken").unwrap();
        assert_eq!(suggest(), json!([{"label":"editor"}]));
    }
}
