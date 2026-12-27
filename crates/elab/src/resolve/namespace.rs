//! Discover only statically selected inputs before binding the project lock.
//! Reuse the resolver's binder walk, but leave module qualification to linking.
use super::Resolver;
use naktam_core::{Diagnostic, Expr, ExprKind, ItemKind, objects::output_name};
use naktam_syntax::{ArtifactImport, File, Import, Pattern};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Namespaces {
    aliases: BTreeMap<String, String>,
    emitted: BTreeSet<String>,
    imports: Vec<Import>,
}

/// Expand projections into the same input slots as handwritten artifact
/// imports. The original import and use spans remain available to the editor.
pub fn expand_inputs(file: &mut File) -> Result<(), Diagnostic> {
    if !file.imports.iter().any(|i| i.input_namespace().is_some()) {
        return Ok(());
    }
    let mut namespaces = Namespaces::default();
    let mut names = BTreeSet::new();
    for import in &file.imports {
        let alias = &import.binding.name;
        if let Some(provider) = import.input_namespace() {
            if let Some((_, output)) = provider.split_once('^')
                && !output_name(output)
            {
                return Err(Diagnostic::new(
                    import.span.clone(),
                    "invalid namespace output selector",
                ));
            }
            namespaces
                .aliases
                .insert(alias.clone(), import.name.clone());
        }
        let mut bindings = Vec::new();
        import.binding.bindings(&mut bindings);
        for name in bindings {
            if !names.insert(name.clone()) && namespaces.aliases.contains_key(&name) {
                return Err(Diagnostic::new(
                    import.binding.span.clone(),
                    format!("duplicate import alias `{name}`"),
                ));
            }
        }
    }
    let mut resolver = Resolver::new(0, BTreeMap::new(), BTreeMap::new());
    resolver.namespaces = Some(namespaces);
    let mut signatures = BTreeMap::new();
    for item in &mut file.items {
        match &mut item.kind {
            ItemKind::Signature(name, ty) => {
                signatures.insert(name.clone(), &*ty);
            }
            ItemKind::Def(name, body) => {
                resolver.typed_expr(body, signatures.get(name).copied())?
            }
            _ => (),
        }
    }
    for (_, value) in &mut file.exports {
        resolver.expr(value)?;
    }
    file.imports.extend(resolver.namespaces.unwrap().imports);
    Ok(())
}

impl Namespaces {
    pub(super) fn project(&mut self, expr: &mut Expr, locals: &[String]) -> Result<(), Diagnostic> {
        use ExprKind::{Field, Lookup, Text, Var};
        let mut parts = Vec::new();
        let mut root = &*expr;
        let alias = loop {
            match &root.kind {
                Field(parent, name) => {
                    parts.push(Some(name.as_str()));
                    root = parent;
                }
                Lookup(parent, index) => {
                    parts.push(match &index.kind {
                        Text(text) => Some(text.as_str()),
                        _ => None,
                    });
                    root = parent;
                }
                Var(name) => break name,
                _ => return Ok(()),
            }
        };
        let Some(provider) = self.aliases.get(alias) else {
            return Ok(());
        };
        if locals.contains(alias) {
            return Ok(());
        }
        let span = expr
            .span
            .clone()
            .ok_or_else(|| Diagnostic::new(None, "input reference requires a source location"))?;
        let (origin, output) = provider
            .split_once('^')
            .map_or((provider.as_str(), None), |(p, o)| (p, Some(o)));
        let mut local = alias.clone();
        let mut key = origin.to_owned();
        for (i, part) in parts.into_iter().rev().enumerate() {
            let Some(name) = part.filter(|s| naktam_syntax::provider_name(s)) else {
                return Err(Diagnostic::new(
                    span,
                    "input namespace requires a static member name; use a field or a literal like [\"some-name\"]",
                ));
            };
            key.push(if i == 0 && !origin.contains('#') {
                '#'
            } else {
                '.'
            });
            key.push_str(name);
            local.push('.');
            local.push_str(name);
        }
        if let Some(output) = output {
            if !key.contains('#') {
                return Err(Diagnostic::new(
                    span,
                    "select a member of the input namespace",
                ));
            }
            key.push('^');
            key.push_str(output);
        }
        let spec = ArtifactImport {
            local,
            key,
            ty: None,
        };
        expr.kind = Var(spec.binder());
        if self.emitted.insert(spec.local.clone()) {
            self.imports.push(Import {
                name: String::new(),
                binding: Pattern::variable(spec.binder(), span.clone()),
                artifact: Some(spec),
                span,
            });
        }
        Ok(())
    }
}
