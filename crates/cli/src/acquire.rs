//! The only boundary that evaluates flake installables. Never run this as
//! part of linking, verification, registration or realization.
use anyhow::{Context, Result, ensure};
use naktam_db::lock::{
    self, Objects,
    external::External,
    named::{Catalog, Provider},
};
use std::{collections::BTreeMap, path::Path, process::Command, time::Instant};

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

// Restrict generated Nix to quoted, literal components. Let the installable
// parser handle quoted names, list indices, absolute selectors and escapes.
pub(super) fn simple_attr(attr: &str) -> bool {
    attr.split('.').all(|part| {
        matches!(
            part.as_bytes().first(),
            Some(b'a'..=b'z' | b'A'..=b'Z' | b'_')
        ) && part
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
    })
}

fn nix_system(dir: &Path) -> Result<String> {
    // Flake installable prefixes use Nix's `system`, not the Rust host or
    // builtins.currentSystem (which is unavailable in pure evaluation).
    let output = Command::new("nix")
        .current_dir(dir)
        .args(["config", "show", "system"])
        .output()
        .context("failed to query Nix system")?;
    ensure!(
        output.status.success(),
        "cannot query Nix system: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let system = String::from_utf8(output.stdout)?.trim().to_owned();
    ensure!(simple_attr(&system), "invalid Nix system `{system}`");
    Ok(system)
}

/// Enumerate just the selected level in the same three lookup scopes as
/// installables. `attrNames` leaves every member value (including throws) lazy.
pub(super) fn discover(dir: &Path, url: &str, prefix: &str) -> Result<Vec<String>> {
    let system = nix_system(dir)?;
    // Discovery accepts only validated static paths, never raw Nix expressions.
    let mut path = String::new();
    if !prefix.is_empty() {
        for part in prefix.split('.') {
            ensure!(
                !part.is_empty()
                    && part
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-')),
                "invalid discovery prefix"
            );
            path.push_str(&format!(".\"{part}\""));
        }
    }
    let root = if path.is_empty() {
        "f".into()
    } else {
        format!("(f{path} or null)")
    };
    let expr = format!(
        r#"f: let
      scopes = builtins.filter builtins.isAttrs [
        (f.packages."{system}"{path} or null)
        (f.legacyPackages."{system}"{path} or null)
        {root}
      ];
    in if scopes == [] then throw "no such input namespace"
       else builtins.concatMap builtins.attrNames scopes"#
    );
    let data = nix(
        dir,
        &["eval", "--json", "--apply", &expr],
        &format!("{url}#."),
    )?;
    serde_json::from_str(&data).context("expected a list of flake member names")
}

#[derive(Default)]
struct Evaluator {
    system: Option<String>,
    calls: usize,
}

impl Evaluator {
    fn evaluate<'a>(
        &mut self,
        dir: &Path,
        url: &str,
        attrs: impl Iterator<Item = &'a str>,
    ) -> Result<BTreeMap<&'a str, String>> {
        use std::fmt::Write;
        let (simple, single): (Vec<_>, Vec<_>) = attrs.partition(|a| simple_attr(a));
        let mut paths = BTreeMap::new();
        // Bound the generated --apply argument below the per-argument OS limit.
        let mut remaining = simple.as_slice();
        while !remaining.is_empty() {
            let mut body = String::new();
            let mut len = 0;
            for attr in remaining {
                let path = attr.replace('.', "\".\"");
                let before = body.len();
                writeln!(
                    body,
                    r#"  (builtins.addErrorContext "resolving #{attr}" (p."{path}" or l."{path}" or f."{path}").drvPath)"#
                )?;
                if body.len() > 64 * 1024 {
                    body.truncate(before);
                    break;
                }
                len += 1;
            }
            let (batch, rest) = remaining.split_at(len.max(1));
            remaining = rest;
            if batch.len() == 1 {
                paths.insert(batch[0], self.one(dir, url, batch[0])?);
                continue;
            }
            if self.system.is_none() {
                self.system = Some(nix_system(dir)?);
            }
            let system = self.system.as_deref().unwrap();
            // #. selects the flake outputs. Match `nix eval FLAKE#ATTR`'s
            // prefix order; select the package *before* requesting drvPath.
            let expr = format!(
                "f: let p = f.packages.\"{system}\" or {{}}; l = f.legacyPackages.\"{system}\" or {{}}; in [\n{body}]"
            );
            self.calls += 1;
            let json = nix(
                dir,
                &["eval", "--json", "--apply", &expr],
                &format!("{url}#."),
            )?;
            // Use a list, not a set: Nix coerces sets with outPath or __toString
            // during JSON serialization, and those are valid package names.
            let drvs: Vec<String> = serde_json::from_str(&json)
                .with_context(|| format!("expected derivation paths from `{url}`"))?;
            ensure!(
                drvs.len() == batch.len(),
                "expected {} derivation paths from `{url}`, got {}",
                batch.len(),
                drvs.len()
            );
            paths.extend(batch.iter().copied().zip(drvs));
        }
        for attr in single {
            paths.insert(attr, self.one(dir, url, attr)?);
        }
        Ok(paths)
    }

    fn one(&mut self, dir: &Path, url: &str, attr: &str) -> Result<String> {
        self.calls += 1;
        nix(
            dir,
            &["eval", "--raw", "--apply", "p: p.drvPath"],
            &format!("{url}#{attr}"),
        )
    }
}

fn snapshot(url: &str, rev: &str, name: &str) -> Result<String> {
    let tmp = tempfile::tempdir()?;
    let tree = tmp.path().join("tree");
    super::source::fetch(url, rev, &tree)?;
    let result = Command::new("nix")
        .args(["store", "add-path", "--name", name, "--"])
        .arg(tree)
        .output()
        .context("cannot run nix store add-path")?;
    ensure!(
        result.status.success(),
        "cannot add Git snapshot `{name}`: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(String::from_utf8(result.stdout)?.trim_end().to_owned())
}

type Groups<'a> = BTreeMap<&'a str, BTreeMap<&'a str, Vec<&'a str>>>;

fn group<'a>(
    sources: &'a BTreeMap<&'a str, External<'a>>,
    project: &'a lock::ProjectLock,
) -> Result<Groups<'a>> {
    let mut groups = Groups::new();
    for (&key, source) in sources {
        if let External::Nix { attr, .. } = source {
            let url = project
                .urls
                .get(key)
                .with_context(|| format!("no pinned provider for `{key}`; run `naktam lock`"))?;
            groups
                .entry(url)
                .or_default()
                .entry(attr)
                .or_default()
                .push(key);
        }
    }
    Ok(groups)
}

// Both locking and restoration evaluate the same pinned targets. The caller
// decides which providers to pin and which (if any) identities may change.
fn evaluate(
    dir: &Path,
    sources: &BTreeMap<&str, External<'_>>,
    groups: &Groups<'_>,
) -> Result<(Objects, usize)> {
    let mut resolved = Objects::new();
    let mut evaluator = Evaluator::default();
    for (url, attrs) in groups {
        let paths = evaluator.evaluate(dir, url, attrs.keys().copied())?;
        for (attr, keys) in attrs {
            for &key in keys {
                resolved.insert(key.into(), sources[key].object(paths[attr].clone()));
            }
        }
    }
    for (&key, source) in sources {
        match source {
            External::Literal(obj) => {
                resolved.insert(key.into(), obj.clone());
            }
            External::Git { url, rev, name } => {
                let path =
                    snapshot(url, rev, name).with_context(|| format!("cannot acquire `{key}`"))?;
                resolved.insert(key.into(), source.object(path));
            }
            External::Nix { .. } => {}
        }
    }
    Ok((resolved, evaluator.calls))
}

pub fn restore(
    bundle: &naktam_db::Bundle,
    catalog: &Catalog,
    inputs: &Objects,
    offline: bool,
) -> Result<()> {
    let required: Objects = bundle
        .artifact_keys
        .iter()
        .map(|(local, key)| (key.clone(), inputs[local].clone()))
        .collect();
    let missing = naktam_nix::missing_inputs(&required)?;
    if !missing.is_empty() {
        ensure!(
            !offline,
            "missing local inputs: {}; run `naktam sync --locked` or provision manual objects",
            missing.iter().cloned().collect::<Vec<_>>().join(", ")
        );
        let entry = std::path::absolute(&bundle.files[0].path)?;
        let project = lock::read_project(&entry)?;
        let mut sources = BTreeMap::new();
        for key in &missing {
            match catalog.source(key)? {
                Some(source @ (External::Nix { .. } | External::Git { .. })) => {
                    sources.insert(key.as_str(), source);
                }
                _ => anyhow::bail!(
                    "missing `{key}` has no acquisition recipe; provision {} manually",
                    lock::format_object(&required[key])
                ),
            }
        }
        let groups = group(&sources, &project)?;
        let dir = entry.parent().context("missing entry directory")?;
        let (restored, _) = evaluate(dir, &sources, &groups)?;
        for key in &missing {
            ensure!(
                restored.get(key) == Some(&required[key]),
                "restored identity of `{key}` differs from {}",
                lock::format_object(&required[key])
            );
        }
    }
    naktam_nix::validate_local_inputs(&required).context("cannot validate locked inputs")
}

// Resolve each origin once. Relative URLs in naktam.toml are based at the
// package root, whereas an inline reference is relative to the entry file.
fn pin_flakes(
    entry_dir: &Path,
    catalog: &Catalog,
    sources: &BTreeMap<&str, External<'_>>,
    project: &mut lock::ProjectLock,
    update: bool,
) -> Result<()> {
    use std::collections::BTreeSet;
    let mut requested = BTreeMap::<_, Vec<_>>::new();
    for (&key, source) in sources {
        if let External::Nix { flake, .. } = source {
            let base = if project.named.contains_key(key) {
                catalog.root.as_path()
            } else {
                entry_dir
            };
            requested.entry((base, *flake)).or_default().push(key);
        }
    }
    // Replacing every selector should not silently upgrade the provider.
    // Prefer pins on requested keys, then an unambiguous sibling pin.
    let mut existing = BTreeMap::<_, BTreeSet<_>>::new();
    if !update {
        for key in project.objects.keys() {
            let Some(url) = project.urls.get(key) else {
                continue;
            };
            let origin = match project.named.get(key) {
                Some(Provider::Flake { url, .. }) => (catalog.root.as_path(), url.as_str()),
                _ => {
                    let Some(External::Nix { flake, .. }) = External::parse(key)? else {
                        continue;
                    };
                    (entry_dir, flake)
                }
            };
            if requested.contains_key(&origin) {
                existing.entry(origin).or_default().insert(url.clone());
            }
        }
    }
    for ((dir, flake), keys) in requested {
        let mut pins = BTreeSet::new();
        if !update {
            pins.extend(
                keys.iter()
                    .filter_map(|key| project.urls.get(*key))
                    .cloned(),
            );
            if pins.is_empty() {
                pins = existing.remove(&(dir, flake)).unwrap_or_default();
            }
        }
        ensure!(
            pins.len() <= 1,
            "inconsistent pins for `{flake}`; run `naktam lock --update`"
        );
        let url = match pins.pop_first() {
            Some(url) => url,
            None => pin(dir, flake)?,
        };
        for key in keys {
            project.urls.insert(key.into(), url.clone());
        }
    }
    Ok(())
}

pub fn lock(
    bundle: &naktam_db::Bundle,
    catalog: &Catalog,
    update: bool,
    timings: bool,
) -> Result<()> {
    let start = Instant::now();
    let file = &bundle.files[0].path;
    let entry = Path::new(file);
    let dir = std::path::absolute(entry)?
        .parent()
        .context("missing entry directory")?
        .to_owned();
    let mut sources = BTreeMap::new();
    for key in bundle.artifact_keys.values() {
        if let Some(source) = catalog.source(key)? {
            sources.insert(key.as_str(), source);
        }
    }
    ensure!(
        !sources.is_empty() || !catalog.absent.is_empty(),
        "no external imports in {file}; use `naktam lock KEY=OBJECT ...` for ordinary keys"
    );
    let mut project = lock::read_project(entry)?;
    for (key, provider) in &catalog.absent {
        ensure!(
            update
                || (!project.objects.contains_key(key)
                    && project.absent.get(key).is_none_or(|old| old == provider)),
            "manifest input `{key}` changed; run `naktam lock --update` to accept its absence"
        );
        project.objects.remove(key);
        project.named.remove(key);
        project.urls.remove(key);
        project.absent.insert(key.clone(), provider.clone());
    }
    for &key in sources.keys() {
        if let Some(provider) = catalog.provider(key)? {
            ensure!(
                update || !project.absent.contains_key(key),
                "input `{key}` was locked absent; run `naktam lock --update` to accept it"
            );
            project.absent.remove(key);
            ensure!(
                update || project.named.get(key).is_none_or(|old| old == provider),
                "provider for `{key}` changed; run `naktam lock --update`"
            );
            project.named.insert(key.into(), provider.clone());
            if update {
                project.urls.remove(key);
            }
        }
    }
    pin_flakes(&dir, catalog, &sources, &mut project, update)?;
    let groups = group(&sources, &project)?;
    let providers = groups.len();
    let pinned = Instant::now();
    let count: usize = groups.values().map(BTreeMap::len).sum();
    let (resolved, calls) = evaluate(&dir, &sources, &groups)?;
    for (key, object) in &resolved {
        if !update && let Some(old) = project.objects.get(key) {
            ensure!(
                old == object,
                "identity of `{key}` changed; use `naktam lock --update` to accept it"
            );
        }
    }
    let evaluated = Instant::now();
    naktam_nix::validate_inputs(&resolved).context("cannot pin external inputs")?;
    project.objects.extend(resolved);
    super::write_manifest(&entry.with_file_name(lock::FILE), &project.encode()?)?;
    if timings {
        eprintln!(
            "lock: {} flakes, {count} targets, {} nix eval calls; pin {:.2?}, evaluate {:.2?}, validate/write {:.2?}",
            providers,
            calls,
            pinned - start,
            evaluated - pinned,
            evaluated.elapsed()
        );
    }
    Ok(())
}
