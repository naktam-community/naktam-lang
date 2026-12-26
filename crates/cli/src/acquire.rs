//! The only boundary that evaluates flake installables. Never run this as
//! part of linking, verification, registration or realization.
use anyhow::{Context, Result, ensure};
use naktam_db::lock::{self, Objects, external::External};
use std::{collections::BTreeMap, path::Path, process::Command};

fn nix(dir: &Path, args: &[&str], target: &str) -> Result<String> {
    let output = Command::new("nix")
        .current_dir(dir)
        .args(args)
        .args([
            "--no-write-lock-file",
            "--option",
            "allow-import-from-derivation",
            "false",
            "--",
            target,
        ])
        .output()
        .context("failed to run nix for external import")?;
    ensure!(
        output.status.success(),
        "cannot resolve `{target}`: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(String::from_utf8(output.stdout)?.trim_end().to_owned())
}

fn pin(dir: &Path, flake: &str) -> Result<String> {
    #[derive(serde::Deserialize)]
    struct Metadata {
        url: String,
    }
    let data = nix(dir, &["flake", "metadata", "--json"], flake)?;
    let Metadata { url } = serde_json::from_str(&data).context("expected locked flake URL")?;
    ensure!(
        !url.is_empty() && !url.starts_with('-') && !url.contains(['#', '\n', '\r', '\0']),
        "invalid locked flake URL"
    );
    Ok(url)
}

pub fn lock(bundle: &naktam_db::Bundle, update: bool) -> Result<()> {
    let file = &bundle.files[0].path;
    let entry = Path::new(file);
    let dir = std::path::absolute(entry)?
        .parent()
        .context("missing entry directory")?
        .to_owned();
    let mut sources = BTreeMap::new();
    for key in bundle.artifact_keys.values() {
        if let Some(source) = External::parse(key)? {
            sources.insert(key.as_str(), source);
        }
    }
    ensure!(
        !sources.is_empty(),
        "no external imports in {file}; use `naktam lock KEY=OBJECT ...` for ordinary keys"
    );
    let mut project = lock::read_project(entry)?;
    let mut urls = BTreeMap::new();
    if !update {
        for (key, source) in &sources {
            if let External::Nix { flake, .. } = source
                && let Some(url) = project.urls.get(*key)
            {
                ensure!(
                    urls.insert(*flake, url.clone())
                        .is_none_or(|old| old == *url),
                    "inconsistent pins for `{flake}`; run `naktam lock --update`"
                );
            }
        }
    }
    let mut drvs = BTreeMap::new();
    let mut resolved = Objects::new();
    for (key, source) in sources {
        let object = match &source {
            External::Literal(obj) => obj.clone(),
            External::Nix { flake, attr, .. } => {
                let url = match urls.entry(*flake) {
                    std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                    std::collections::btree_map::Entry::Vacant(e) => e.insert(pin(&dir, flake)?),
                };
                let target = format!("{url}#{attr}");
                let drv = match drvs.entry(target) {
                    std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                    std::collections::btree_map::Entry::Vacant(e) => {
                        let path =
                            nix(&dir, &["eval", "--raw", "--apply", "p: p.drvPath"], e.key())
                                .with_context(|| format!("input `{key}`"))?;
                        e.insert(path)
                    }
                };
                let object = source.object(drv.clone());
                if !update && let Some(old) = project.objects.get(key) {
                    ensure!(
                        old == &object,
                        "identity of `{key}` changed; use `naktam lock --update` to accept it"
                    );
                }
                project.urls.insert(key.into(), url.clone());
                object
            }
        };
        resolved.insert(key.into(), object);
    }
    naktam_nix::validate_inputs(&resolved).context("cannot pin external inputs")?;
    project.objects.extend(resolved);
    super::write_manifest(&entry.with_file_name(lock::FILE), &project.encode()?)
}
