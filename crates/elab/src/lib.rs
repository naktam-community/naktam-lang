use naktam_core::{ExprKind::*, *};
use std::collections::{BTreeMap, BTreeSet};

pub fn elaborate(file: &naktam_syntax::File, keys: Vec<String>) -> Result<Program, Diagnostic> {
    if let Some(import) = file.imports.first() {
        return Err(Diagnostic::new(
            import.span.clone(),
            format!("module `{}` requires a workspace", import.name),
        ));
    }
    let mut types = BTreeMap::new();
    let mut defined = BTreeSet::new();
    let mut constructors = BTreeMap::new();
    for item in &file.items {
        let error = |message| Diagnostic::new(item.name_span.clone(), message);
        if item.recursive && !matches!(item.kind, ItemKind::Def(..)) {
            return Err(error("rec belongs on a definition".into()));
        }
        match &item.kind {
            ItemKind::Signature(n, t) => {
                if defined.contains(n) || types.insert(n.clone(), t.clone()).is_some() {
                    return Err(error(format!("duplicate signature {n}")));
                }
            }
            ItemKind::Data(n, _, ctors) => {
                if !defined.insert(n.clone()) {
                    return Err(error(format!("duplicate definition {n}")));
                }
                for (c, t) in ctors {
                    if !defined.insert(c.clone()) {
                        return Err(Diagnostic::new(
                            t.span.clone(),
                            format!("duplicate constructor {c}"),
                        ));
                    }
                    constructors.insert(c.clone(), (n.clone(), arity(t)));
                }
            }
            ItemKind::Def(n, e) => {
                if !item.recursive && references(e, n) {
                    return Err(error(format!("recursive definition {n}")));
                }
                if !defined.insert(n.clone()) {
                    return Err(error(format!("duplicate definition {n}")));
                }
                if !types.contains_key(n) {
                    if n == "main"
                        && let Lambda(_, None, _) = &e.kind
                    {
                        types.insert(
                            n.clone(),
                            Pi(
                                Mode::Explicit,
                                String::new(),
                                Box::new(
                                    Expr::from(Var("Packages".into())).app(
                                        List(
                                            keys.iter().cloned().map(|k| Text(k).into()).collect(),
                                        )
                                        .into(),
                                    ),
                                ),
                                Box::new(Hole.into()),
                            )
                            .into(),
                        );
                    } else if let Var(other) = &e.kind
                        && let Some(t) = types.get(other).cloned()
                    {
                        types.insert(n.clone(), t);
                    } else if let Some(t) = simple_type(e) {
                        types.insert(n.clone(), t);
                    }
                }
            }
        }
    }
    for n in types.keys() {
        if !defined.contains(n) {
            return Err(Diagnostic::new(
                types[n].span.clone(),
                format!("missing definition for {n}"),
            ));
        }
    }
    Ok(Program {
        items: file.items.clone(),
        types,
        constructors,
        keys,
    })
}
fn references(e: &Expr, name: &str) -> bool {
    let has = |v: &Expr| references(v, name);
    match &e.kind {
        Var(n) => n == name,
        Pi(_, n, a, b) => has(a) || n != name && has(b),
        Lambda(n, t, b) => t.as_deref().is_some_and(has) || n != name && has(b),
        App(x, y) | Binary(_, x, y) | Lookup(x, y) | Annotated(x, y) => has(x) || has(y),
        Field(x, _) => has(x),
        List(xs) | Concat(xs) => xs.iter().any(has),
        Match(arms) => arms.iter().any(|(pat, rhs)| {
            let mut names = vec![];
            pat.bindings(&mut names);
            !names.iter().any(|n| n == name) && has(rhs)
        }),
        Block(fs, b) => {
            for (k, v) in fs {
                if has(v) {
                    return true;
                }
                if k == name {
                    return false;
                }
            }
            has(b)
        }
        Record(_, fs) => fs.iter().any(|(_, v)| has(v)),
        _ => false,
    }
}
