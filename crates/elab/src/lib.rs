pub mod relocate;
pub mod resolve;

use naktam_core::{ExprKind::*, *};
use naktam_syntax::LambdaBinder;
use std::collections::{BTreeMap, BTreeSet};

pub fn elaborate(file: &naktam_syntax::File, keys: Vec<String>) -> Result<Program, Diagnostic> {
    elaborate_objects(file, keys, Stores::new())
}
/// Only the linker can introduce this binder: `#` is not a source identifier.
pub fn imported_body(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        Lambda(Mode::Explicit, LambdaBinder::Name(n), None, body) if n == "#inputs" => Some(body),
        _ => None,
    }
}

/// Symbolic domain shared by inferred entries and signed artifact imports.
pub fn input_type(keys: &[String], stores: &Stores) -> Expr {
    if stores.is_empty() {
        let names = keys.iter().cloned().map(|k| Text(k).into()).collect();
        Expr::from(Var("Packages".into())).app(List(names).into())
    } else {
        let fields = keys
            .iter()
            .map(|key| {
                let kind = match objects::field_type(stores, key) {
                    "Store" => "#identity.Artifact",
                    "Drv" => "#identity.Producer",
                    _ => unreachable!(),
                };
                let ty = Expr::from(Var("#identity.Handle".into())).app(Var(kind.into()).into());
                (key.clone(), ty)
            })
            .collect();
        Record(true, fields).into()
    }
}

pub fn elaborate_objects(
    file: &naktam_syntax::File,
    keys: Vec<String>,
    stores: Stores,
) -> Result<Program, Diagnostic> {
    if let Some(import) = file.imports.first() {
        return Err(Diagnostic::new(
            import.span.clone(),
            format!("module `{}` requires a workspace", import.name),
        ));
    }
    if let Some((_, value)) = file.exports.first() {
        return Err(Diagnostic::new(
            value.binding.clone(),
            "link the module's export record before elaboration",
        ));
    }
    elaborate_linked(file.items.clone(), keys, stores)
}

/// The workspace linker has already resolved imports and materialized
/// exports. Keep the ordered declarations rather than cloning every body.
pub fn elaborate_linked(
    items: Vec<Item>,
    keys: Vec<String>,
    stores: Stores,
) -> Result<Program, Diagnostic> {
    let mut types = BTreeMap::new();
    let mut defined = BTreeSet::new();
    let mut constructors = BTreeMap::new();
    for item in &items {
        let error = |message| Diagnostic::new(item.name_span.clone(), message);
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
                if !defined.insert(n.clone()) {
                    return Err(error(format!("duplicate definition {n}")));
                }
                if !types.contains_key(n) {
                    // Diagnose unsigned recursion before guessing a type, even
                    // for main. Signed bodies can have implicit binders, so
                    // detect their self-calls only after name resolution.
                    if references(e, n, None) {
                        return Err(error(format!(
                            "recursive definition `{n}` requires a signature"
                        )));
                    }
                    if n == "main" && imported_body(e).is_some() {
                        types.insert(
                            n.clone(),
                            Pi(
                                Mode::Explicit,
                                "#inputs".into(),
                                Box::new(input_type(&keys, &stores)),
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
    Ok(ProgramData {
        export_refs: vec![],
        dictionary_imports: BTreeMap::new(),
        items,
        types,
        constructors,
        keys,
        stores,
    }
    .into())
}
// The typed checker resolves `...` fields. Until then a bare name may be a
// local, not an unsigned self-call. An absent field still needs a binding.
fn may_bind(pat: &Pattern, name: &str) -> bool {
    let mut names = vec![];
    pat.bindings(&mut names);
    pat.opens_fields() || names.iter().any(|n| n == name)
}
fn references(e: &Expr, name: &str, ty: Option<&Expr>) -> bool {
    let mut shadowed = false;
    let result = body_type(e, ty, |n| shadowed |= n == name);
    if shadowed {
        return false;
    }
    let has = |v: &Expr| references(v, name, None);
    let in_body = |v: &Expr| references(v, name, result);
    match &e.kind {
        Var(n) => n == name,
        Pi(_, n, a, b) => has(a) || n != name && has(b),
        Lambda(_, binder, t, b) => {
            let shadows = match binder {
                LambdaBinder::Name(n) => n == name,
                LambdaBinder::Record(pat) => may_bind(pat, name),
            };
            t.as_deref().is_some_and(has) || !shadows && in_body(b)
        }
        Selection(_, x) => has(x),
        App(x, y) | Lookup(x, y) => has(x) || has(y),
        Field(x, _) => has(x),
        List(xs) | Concat(xs) => xs.iter().any(has),
        Match(arms) => arms
            .iter()
            .any(|(pat, rhs)| !may_bind(pat, name) && in_body(rhs)),
        Block(fs, b) => {
            for binding in fs {
                if binding.annotation.as_ref().is_some_and(has)
                    || references(&binding.value, name, binding.annotation.as_ref())
                {
                    return true;
                }
                if binding.binds_name() && binding.name == name {
                    return false;
                }
            }
            in_body(b)
        }
        Record(_, fs) => fs.iter().any(|(_, v)| has(v)),
        _ => false,
    }
}
