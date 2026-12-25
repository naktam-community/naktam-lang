//! Elaboration and bootstrap of the private Nix interface. The kernel only
//! sees ordinary applications with explicit layout and evidence arguments.
use super::*;
use naktam_syntax::File;

pub(super) struct Interface {
    pub policy: File,
    pub operations: File,
    pub adapters: Program,
}

// Resolve the private host signatures and checked policy in the same
// namespace. Their names cannot be referenced or shadowed by user code.
fn build_files() -> anyhow::Result<Interface> {
    use naktam_elab::resolve::{Resolver, declarations};
    let mut files = [
        naktam_syntax::parse(include_str!("build-policy.nk"))?,
        naktam_syntax::parse(include_str!("host.nk"))?,
        naktam_syntax::parse(include_str!("build.nk"))?,
    ];
    let mut names: BTreeMap<_, _> = files
        .iter()
        .flat_map(|f| declarations(f, Some("#nix")))
        .collect();
    names.extend(product_host_bindings());
    names.extend(identity_bindings());
    names.insert("hasPrefix".into(), "#cmp.hasPrefix".into());
    let mut resolver = Resolver::new(0, names, BTreeMap::new());
    for file in &mut files {
        resolver.items(file)?;
    }
    let [policy, operations, adapters] = files;
    Ok(Interface {
        policy,
        operations,
        adapters: naktam_elab::elaborate(&adapters, vec![])?,
    })
}
pub(super) static BUILD: LazyLock<Interface> =
    LazyLock::new(|| build_files().expect("bundled build interface"));

fn product_keys(ty: &Term) -> Option<BTreeSet<String>> {
    let (records::GADT_ROW, [List(keys), _]) = ty.named() else {
        return None;
    };
    keys.iter()
        .map(|key| match key {
            Text(k) => Some(k.clone()),
            _ => None,
        })
        .collect()
}

// A literal needs context for fields like args = []. Leave the field that
// determines a layout open until its product type is known.
#[derive(Clone)]
pub(super) struct Adapter {
    name: String,
    fixed: BTreeMap<String, Term>,
    layout_field: Option<String>,
}

impl Checker {
    // The checked input types are the registry. Only this private library
    // can supply adapters, never a user definition with a similar signature.
    pub(super) fn build_adapters(&mut self, p: &Program) -> anyhow::Result<()> {
        let mut checked = self.checked_library(p)?;
        for item in &p.items {
            let ItemKind::Def(name, _) = &item.kind else {
                continue;
            };
            let (args, result) = inductive::peel(checked.nf(&checked.globals[name].ty));
            let Some(((Mode::Explicit, _, _, domain), prefix)) = args.split_last() else {
                anyhow::bail!("missing input for `{name}`")
            };
            anyhow::ensure!(
                result.is_producer() && prefix.iter().all(|(mode, ..)| *mode != Mode::Explicit),
                "invalid build adapter `{name}`"
            );
            let Some(keys) = product_keys(domain) else {
                anyhow::bail!("expected record input for `{name}`")
            };
            let mut fixed = BTreeMap::new();
            let mut layout_field = None;
            for key in &keys {
                let Some(ty) = Self::gadt_field_type(domain, key) else {
                    anyhow::bail!("invalid field `{key}` in `{name}`")
                };
                if prefix.iter().any(|(_, id, ..)| ty.free(*id)) {
                    anyhow::ensure!(
                        matches!(prefix, [(Mode::Implicit, id, _, t), ..] if *t == c("#product.Layout") && ty.free(*id))
                            && layout_field.is_none(),
                        "ambiguous layout for `{name}`"
                    );
                    layout_field = Some(key.clone());
                } else {
                    fixed.insert(key.clone(), ty.clone());
                }
            }
            let adapter = Adapter {
                name: name.clone(),
                fixed,
                layout_field,
            };
            anyhow::ensure!(
                checked.hints.adapters.insert(keys, adapter).is_none(),
                "duplicate build adapter shape for `{name}`"
            );
        }
        *self = checked;
        Ok(())
    }

    // Build evidence for a concrete row, not for a particular source call.
    // The same checked signature constrains empty lists and validates env.
    pub(super) fn recipe_adapter(&mut self, row: &Term, span: Option<Span>) -> Result<Term> {
        let mut site: Expr = E::Var("evidence".into()).into();
        site.span = span;
        let ty = self.nf(row);
        let keys = product_keys(&ty)
            .ok_or_else(|| self.error(&site, "expected a concrete recipe record"))?;
        let id = self.id();
        let (body, _) = self.apply_recipe(&site, keys, Some((Local(id, String::new()), ty)))?;
        Ok(call(
            "Std.Build.Adapt",
            [self.zonk(row), Lam(id, String::new(), Box::new(body))],
        ))
    }

    fn apply_recipe(
        &mut self,
        x: &Expr,
        keys: BTreeSet<String>,
        known: Option<Judgment>,
    ) -> Result<Judgment> {
        let Adapter {
            name,
            mut fixed,
            layout_field,
        } = self.hints.adapters.get(&keys).cloned().ok_or_else(|| {
            // Suggest the closest signature; never use it to accept a call.
            if let Some(shape) = self
                .hints
                .adapters
                .keys()
                .min_by_key(|s| s.symmetric_difference(&keys).count())
            {
                if let Some(key) = keys.difference(shape).next() {
                    return self.error(x, format!("unexpected derivation field `{key}`"));
                }
                if let Some(key) = shape.difference(&keys).next() {
                    return self.error(x, format!("missing derivation field `{key}`"));
                }
            }
            self.error(x, "expected a derivation specification")
        })?;
        let (value, ty) = if let Some(spec) = known {
            spec
        } else {
            if let Some(key) = &layout_field {
                fixed.insert(key.clone(), self.implicit(&c("Type")));
            }
            let (value, ty) = self.judge(x, Some(&self.product_type(fixed)))?;
            (value, self.nf(&ty))
        };
        let (op, signature) = if let Some(key) = layout_field {
            Self::gadt_field_type(&ty, &key)
                .and_then(|row| self.layout_operation(&name, row))
                .ok_or_else(|| {
                    self.error(
                        x,
                        format!("expected a record with a known layout for `{key}`"),
                    )
                })?
        } else {
            (c(&name), self.globals[&name].ty.clone())
        };
        let mut obligations = infer::Arguments::default();
        let (adapter, ty_op) = self.instantiate(op, signature, &mut obligations)?;
        let Pi(Mode::Explicit, id, _, input, result) = ty_op else {
            return Err(self.error(x, "invalid build adapter"));
        };
        let input = self.nf(&input);
        let value = if input == ty {
            value
        } else {
            let (value, ty) = self
                .adapter_product(value, ty)
                .ok_or_else(|| self.error(x, "invalid build adapter layout"))?;
            if !self.unify(&input, &ty) {
                return Err(self.mismatch(x, &input, &ty));
            }
            value
        };
        self.discharge(&obligations, x).map_err(|d| {
            let Some(key) = obligations
                .proofs
                .iter()
                .find_map(|(_, goal)| self.failed_element(goal))
            else {
                return d;
            };
            self.error(
                x,
                format!("invalid or reserved environment variable `{key}`"),
            )
        })?;
        let result = self.subst(&result, id, &value);
        Ok((adapter.app(value), result))
    }
}
