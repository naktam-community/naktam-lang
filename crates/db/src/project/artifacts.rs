//! One entry-owned set of slots, shared by all workspace modules. Only
//! symbolic names, object kinds and output selectors enter this pass.
use naktam_core::{Diagnostic, Expr, ExprKind::*, Item, ItemKind, Mode, Stores};
use naktam_elab::resolve::globals;
use naktam_syntax::{BindingKind, BlockBinding, LambdaBinder};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Inputs {
    pub keys: BTreeMap<String, String>,
    slots: BTreeMap<String, String>,
    pub adapters: BTreeMap<String, BlockBinding>,
}

impl Inputs {
    pub fn prepare(
        &mut self,
        file: &mut naktam_syntax::File,
        namespace: Option<&str>,
        keys: &[String],
        stores: &Stores,
    ) -> Result<Vec<BlockBinding>, Diagnostic> {
        let mut aliases = Vec::new();
        let mut locals = BTreeSet::new();
        let mut adapters = Vec::new();
        let mut definitions = Vec::new();
        let mut reader_site = None;
        // Opening a module by itself in the editor should give its named
        // imports the same scope as importing that module into an entry.
        let module = namespace.is_some()
            || !file
                .items
                .iter()
                .any(|item| matches!(&item.kind, ItemKind::Def(name, _) if name == "main"));
        for import in &file.imports {
            let Some(spec) = &import.artifact else {
                continue;
            };
            let span = import.span.clone();
            let error = |message| Diagnostic::new(span.clone(), message);
            if !locals.insert(&spec.local) {
                return Err(error(format!("duplicate artifact import `{}`", spec.local)));
            }
            let key = &spec.key;
            if namespace.is_some() && !key.starts_with("input:") {
                return Err(error(format!(
                    "imported modules must request named providers; use input:NAME instead of `{key}`"
                )));
            }
            // The outer annotation requests an adapter. The checked helper's
            // result type and dictionary search determine its payload, not us.
            let applied = |name: &str| matches!(spec.ty.as_ref().map(|ty| &ty.kind), Some(App(head, _)) if matches!(&head.kind, Var(n) if n == name));
            let mut reader = |name: &str| {
                reader_site.get_or_insert_with(|| span.clone());
                let mut reader = Expr::from(Var(format!("Std.Artifact.{name}")));
                reader.span = Some(span.clone());
                reader
            };
            let mut value = if keys.contains(key) {
                // Readers of one key share a slot named by the first local.
                let slot = self.slots.entry(key.clone()).or_insert_with(|| {
                    namespace
                        .map_or_else(|| spec.local.clone(), |ns| format!("{ns}.{}", spec.local))
                });
                if self
                    .keys
                    .insert(slot.clone(), key.clone())
                    .is_some_and(|old| old != *key)
                {
                    return Err(error(format!(
                        "ambiguous artifact slot {slot}; rename an input alias"
                    )));
                }
                let mut input =
                    Expr::from(Field(Box::new(Var("#inputs".into()).into()), slot.clone()));
                input.span = Some(span.clone());
                if applied("Maybe") {
                    reader("present").app(input)
                } else if stores.contains_key(key) || applied("Ref") {
                    reader("reference").app(input)
                } else {
                    input
                }
            } else if applied("Maybe") {
                // No phantom slot: neither the graph nor the frozen binding set
                // may claim an identity for an absent key.
                reader("missing")
            } else {
                return Err(error(format!(
                    "missing artifact input `{}` for `{}`",
                    spec.key, spec.local
                )));
            };
            value.span = Some(span.clone());
            if module
                && key.starts_with("input:")
                && let Some(ty) = &spec.ty
            {
                // A typed module input acts like a signed definition, so even an
                // unused reader is checked in the declaring module's own scope.
                definitions.push(Item {
                    name_span: span.clone(),
                    kind: ItemKind::Signature(spec.local.clone(), ty.clone()),
                });
                definitions.push(Item {
                    name_span: span,
                    kind: ItemKind::Def(spec.local.clone(), value),
                });
                continue;
            }
            let target = if spec.ty.is_none() {
                &mut adapters
            } else {
                &mut aliases
            };
            target.push(BlockBinding {
                kind: BindingKind::Value,
                name: spec.binder(),
                annotation: spec.ty.clone().or_else(|| {
                    stores
                        .contains_key(key)
                        .then(|| Var("Std.Object.StoreRef".into()).into())
                }),
                value,
                name_span: span.clone(),
                operator_span: span.clone(),
                span,
            });
        }

        // Use the normal module linker so the adapter and its dictionaries are
        // checked, deduplicated, and included in frozen source snapshots.
        if let Some(span) = reader_site
            && !file.imports.iter().any(|i| i.name == "Std.Artifact")
        {
            file.imports.push(naktam_syntax::Import {
                name: "Std.Artifact".into(),
                binding: naktam_syntax::Pattern::variable("_".into(), span.clone()),
                artifact: None,
                span,
            });
        }

        if !definitions.is_empty() {
            file.items.splice(..0, definitions);
        }
        if !aliases.is_empty() {
            for item in &mut file.items {
                if let ItemKind::Def(name, body) = &mut item.kind
                    && name == "main"
                {
                    let original = std::mem::replace(body, Hole.into());
                    *body = Block(aliases, Box::new(original)).into();
                    break;
                }
            }
        }
        Ok(adapters)
    }

    /// After qualification, the linker has a dependency-ordered sequence of
    /// definitions. A definition that reads an input (or calls another such
    /// definition) gets an ordinary checked parameter, never a free store
    /// handle. Unrelated values, type declarations and proofs stay unchanged.
    pub fn thread(
        &self,
        items: &mut [Item],
        keys: &[String],
        stores: &Stores,
    ) -> Result<(), Diagnostic> {
        if keys.is_empty() {
            return Ok(());
        }
        let domain = naktam_elab::input_type(keys, stores);
        let mut lifted = BTreeSet::new();
        let mut signatures = BTreeMap::new();
        for item in &mut *items {
            let (name, body) = match &mut item.kind {
                ItemKind::Signature(name, ty) => {
                    signatures.insert(name.clone(), &*ty);
                    continue;
                }
                ItemKind::Def(name, body) if !name.starts_with("Std.") => (name, body),
                _ => continue,
            };
            let signature = signatures.get(name).copied();
            let mut needed = name == "main";
            if !needed {
                globals(body, signature, |e| {
                    if let Var(n) = &e.kind {
                        needed |=
                            n == "#inputs" || lifted.contains(n) || self.adapters.contains_key(n);
                    }
                })?;
            }
            if !needed {
                continue;
            }
            // Include signed recursive calls when threading the new parameter.
            lifted.insert(name.clone());
            globals(body, signature, |e| {
                let Var(n) = &e.kind else { return };
                if let Some(adapter) = self.adapters.get(n) {
                    // Keep the matching lambda outermost so the normal
                    // structural recursion check still sees its constructor arms.
                    let use_site = std::mem::replace(e, Hole.into());
                    *e = Block(vec![adapter.clone()], Box::new(use_site)).into();
                } else if lifted.contains(n) {
                    let callee = std::mem::replace(e, Hole.into());
                    *e = callee.app(Var("#inputs".into()).into());
                }
            })?;
            let value = std::mem::replace(body, Hole.into());
            // `main` is checked against the entry ABI. For unsigned helper
            // definitions give inference a domain, not a guessed result type.
            let annotation =
                (name != "main" && signature.is_none()).then(|| Box::new(domain.clone()));
            *body = Lambda(
                Mode::Explicit,
                LambdaBinder::Name("#inputs".into()),
                annotation,
                Box::new(value),
            )
            .into();
        }
        for item in items {
            if let ItemKind::Signature(name, ty) = &mut item.kind
                && lifted.contains(name)
            {
                let result = std::mem::replace(ty, Hole.into());
                *ty = Pi(
                    Mode::Explicit,
                    "#inputs".into(),
                    Box::new(domain.clone()),
                    Box::new(result),
                )
                .into();
            }
        }
        Ok(())
    }
}
