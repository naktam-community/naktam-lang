//! Explicit, offline development against local package checkouts. Select an
//! instance in the verified graph, never a global import spelling.
use super::{Graph, LOCK_VERSION, Libraries, Resolver, graph, read_manifest};
use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Spec {
    replace: BTreeMap<String, PathBuf>,
}

pub struct Workspace {
    pub libraries: Libraries,
    pub graph: Graph,
    pub roots: BTreeMap<String, PathBuf>,
}

struct Replacement {
    route: String,
    local: PathBuf,
    used: bool,
}

#[derive(Default)]
pub(super) struct Replacements(BTreeMap<PathBuf, Replacement>);

impl Replacements {
    pub(super) fn redirect(&mut self, checkout: &Path) -> Option<PathBuf> {
        let replacement = self.0.get_mut(checkout)?;
        replacement.used = true;
        Some(replacement.local.clone())
    }
}

/// Resolve a workspace without fetching, relaxing the baseline lock check,
/// or writing the candidate graph back as an approved package lock.
pub fn workspace(dir: &Path, file: &Path) -> Result<Workspace> {
    let text = fs::read_to_string(file)
        .with_context(|| format!("cannot read workspace {}", file.display()))?;
    let spec: Spec =
        toml::from_str(&text).with_context(|| format!("invalid workspace {}", file.display()))?;
    ensure!(
        !spec.replace.is_empty(),
        "workspace needs at least one replacement"
    );
    let root = dir.canonicalize()?;
    let locked = graph(&root).context("checking the locked graph before workspace replacements")?;
    ensure!(
        locked.lock_version == Some(LOCK_VERSION),
        "workspace requires a version 2 source lock"
    );
    let mut libraries = Libraries::default();
    let mut resolver = Resolver::new(&root, &libraries, None);
    let base = file.parent().unwrap_or(Path::new("."));
    for (route, path) in spec.replace {
        let edge = locked
            .follow(&route)
            .with_context(|| format!("unknown workspace route `{route}`"))?;
        let rev = edge
            .rev
            .as_ref()
            .with_context(|| format!("workspace route `{route}` is not a Git pin"))?;
        let checkout = resolver.cache.join(rev).canonicalize()?;
        ensure!(
            !path.as_os_str().is_empty(),
            "empty replacement path for `{route}`"
        );
        let local = super::checkout_path(base, &path)?
            .canonicalize()
            .with_context(|| {
                format!(
                    "cannot resolve workspace replacement `{route}` at {}",
                    path.display()
                )
            })?;
        ensure!(
            local != root && !local.starts_with(&resolver.cache),
            "expected a local checkout outside the package cache for `{route}`"
        );
        let name = read_manifest(&local)?.package.name;
        let expected = &locked.packages[&edge.id].name;
        ensure!(
            &name == expected,
            "workspace route `{route}` expects package `{expected}`, found `{name}`"
        );
        if let Some(previous) = resolver.replacements.0.get(&checkout) {
            anyhow::bail!(
                "workspace routes `{}` and `{route}` select the same instance",
                previous.route
            );
        }
        resolver.replacements.0.insert(
            checkout,
            Replacement {
                route,
                local,
                used: false,
            },
        );
    }

    resolver.visit(&root, read_manifest(&root)?, false)?;
    let ids = resolver.routes(&root, None, &mut libraries.origins)?;
    let (candidate, roots) = resolver.install(&ids, &mut libraries, None)?;
    let mut graph = resolver.report(&ids, &candidate, None);
    for replacement in resolver.replacements.0.values() {
        ensure!(
            replacement.used,
            "unused workspace replacement `{}`",
            replacement.route
        );
        let id = &ids[replacement.local.as_path()];
        libraries.origins.mark_workspace(id);
        graph.replacements.insert(id.clone());
    }
    Ok(Workspace {
        libraries,
        graph,
        roots,
    })
}
