//! Elaboration and bootstrap of the private Nix interface. The kernel only
//! sees ordinary applications with explicit schema and evidence arguments.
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
    names.insert("schemaKeys".into(), "#row.schemaKeys".into());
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

// Preserve indexed map membership for derivation-only collections.
pub(super) fn inputs(keys: &[String], stores: &Stores) -> Term {
    if !stores.is_empty() {
        let fields = keys
            .iter()
            .map(|key| {
                (
                    key.clone(),
                    c(naktam_core::objects::field_type(stores, key)),
                )
            })
            .collect();
        return call("Record", [Row(fields)]);
    }
    call(
        "KnownMap",
        [c("Drv"), List(keys.iter().cloned().map(Text).collect())],
    )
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
                result == c("Drv") && prefix.iter().all(|(mode, ..)| *mode != Mode::Explicit),
                "invalid build adapter `{name}`"
            );
            let ("Record", [Row(fields)]) = domain.named() else {
                anyhow::bail!("expected record input for `{name}`")
            };
            let keys = fields.keys().cloned().collect();
            anyhow::ensure!(
                checked.hints.adapters.insert(keys, name.clone()).is_none(),
                "duplicate build adapter shape for `{name}`"
            );
        }
        *self = checked;
        Ok(())
    }

    // Select a checked adapter by the exact field names in the source.
    // For literals its argument type guides empty lists. Infer other specs
    // only once; the elaborated term occurs once in the adapter call.
    pub(super) fn derivation(&mut self, x: &Expr) -> Result<Judgment> {
        let (keys, known): (BTreeSet<String>, _) = if let E::Record(false, fields) = &x.kind {
            (fields.iter().map(|(k, _)| k.clone()).collect(), None)
        } else {
            let (value, ty) = self.judge(x, None)?;
            let ty = self.nf(&ty);
            let ("Record", [Row(fields)]) = ty.named() else {
                return Err(self.error(x, "expected a derivation specification"));
            };
            (fields.keys().cloned().collect(), Some((value, ty)))
        };
        let name = self.hints.adapters.get(&keys).ok_or_else(|| {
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
        let mut obligations = vec![];
        let (adapter, ty) =
            self.instantiate(c(name), self.globals[name].ty.clone(), &mut obligations);
        let Pi(Mode::Explicit, id, _, input, result) = ty else {
            return Err(self.error(x, "invalid build adapter"));
        };
        let value = if let Some((value, ty)) = known {
            if !self.unify(&input, &ty) {
                return Err(self.mismatch(x, &input, &ty));
            }
            value
        } else {
            self.check(x, &input)?
        };
        self.discharge(&obligations, x).map_err(|d| {
            let Some(key) = obligations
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
