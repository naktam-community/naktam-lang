//! Resolve package-local views before lock comparison. Locks contain only
//! concrete providers, so equivalent `from` refactors don't invalidate pins.
use crate::lock::named::Provider;
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Deserializer, de::Error};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct View {
    from: String,
    prefix: Option<String>,
    output: Option<String>,
}

pub(super) fn deserialize<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<BTreeMap<String, Provider>, D::Error> {
    let tables = BTreeMap::<String, toml::Table>::deserialize(deserializer)?;
    resolve(tables).map_err(|e| D::Error::custom(format!("{e:#}")))
}

fn resolve(tables: BTreeMap<String, toml::Table>) -> Result<BTreeMap<String, Provider>> {
    let mut providers = BTreeMap::<String, Provider>::new();
    let mut views = BTreeMap::<String, View>::new();
    for (name, table) in tables {
        let context = || format!("invalid [inputs.{name}]");
        if table.contains_key("from") {
            let view = table.try_into().with_context(context)?;
            views.insert(name, view);
        } else {
            let source = table.try_into().with_context(context)?;
            providers.insert(name, source);
        }
    }

    // Follow each chain iteratively, then materialize it parent first. This
    // handles forward references and resolves shared ancestors only once.
    for start in views.keys() {
        let mut chain = Vec::new();
        let mut seen = BTreeSet::new();
        let mut name = start;
        while !providers.contains_key(name) {
            ensure!(
                seen.insert(name),
                "cyclic input reference at [inputs.{name}]"
            );
            let view = views
                .get(name)
                .with_context(|| format!("[inputs.{start}] refers to unknown input `{name}`"))?;
            chain.push((name, view));
            name = &view.from;
        }
        for (name, view) in chain.into_iter().rev() {
            let mut source = providers[&view.from].clone();
            let (prefix, output) = match &mut source {
                Provider::Flake { prefix, output, .. }
                | Provider::Manifest { prefix, output, .. } => (prefix, output),
                Provider::Git { .. } => anyhow::bail!(
                    "[inputs.{name}] cannot derive from Git input `{}`: it is a single store object",
                    view.from
                ),
            };
            if let Some(child) = &view.prefix {
                *prefix = Some(match prefix {
                    Some(parent) => format!("{parent}.{child}"),
                    None => child.clone(),
                });
            }
            if let Some(child) = &view.output {
                *output = Some(child.clone());
            }
            providers.insert(name.clone(), source);
        }
    }
    Ok(providers)
}
