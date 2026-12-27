//! Offline suggestions, never an authority for input types or identities.
//! Only the CLI can refresh the optional, package-local flake name cache.
use super::{named::Provider, read_project};
use crate::packages;
use anyhow::{Context, Result, bail, ensure};
use naktam_syntax::provider_name;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

pub struct Index {
    pub root: PathBuf,
    pub providers: BTreeMap<String, Provider>,
    entry: PathBuf,
}

pub struct Flake {
    pub url: String,
    pub prefix: String,
    pub cache: PathBuf,
}

pub struct Listing {
    pub names: BTreeSet<String>,
    pub flake: Option<Flake>,
}

impl Listing {
    /// Discard names that cannot be referenced by a static projection. Never
    /// interpolate unvalidated upstream or cached strings into editor edits.
    pub fn extend(&mut self, names: Vec<String>) {
        self.names
            .extend(names.into_iter().filter(|s| provider_name(s)));
    }

    pub fn read_cache(&mut self) -> Result<bool> {
        if let Some(flake) = &self.flake
            && flake.cache.try_exists()?
        {
            let names = serde_json::from_slice(&fs::read(&flake.cache)?)
                .context("invalid input name cache; rerun with --refresh")?;
            self.extend(names);
            return Ok(true);
        }
        Ok(false)
    }
}

fn child<'a>(path: &'a str, prefix: &str) -> Option<&'a str> {
    let rest = if prefix.is_empty() {
        path
    } else {
        path.strip_prefix(prefix)?.strip_prefix('.')?
    };
    let name = rest.split('.').next()?;
    provider_name(name).then_some(name)
}

impl Index {
    pub fn open(entry: &Path) -> Result<Self> {
        let entry = std::path::absolute(entry)?;
        let root = packages::discover(entry.parent().context("missing entry directory")?)?
            .context("no naktam.toml found")?;
        let providers = packages::read_manifest(&root)?.inputs;
        Ok(Self {
            root,
            providers,
            entry,
        })
    }

    /// An editor can open a nested module separately from its entry. If it
    /// has no sibling lock, use the default target's pins for suggestions only.
    pub fn for_document(file: &Path) -> Result<Self> {
        let mut index = Self::open(file)?;
        if !file.with_file_name(super::FILE).try_exists()? {
            index.entry = packages::target(&index.root, "default")
                .unwrap_or_else(|_| index.root.join("main.nk"));
        }
        Ok(index)
    }

    /// List one level only. `scope` is a logical provider plus optional path,
    /// not a Nix expression. Resolve derived prefixes just as locking does.
    pub fn list(&self, scope: &str) -> Result<Listing> {
        ensure!(
            scope.split('.').all(provider_name),
            "expected NAME[.MEMBER...]"
        );
        let (alias, path) = scope.split_once('.').unwrap_or((scope, ""));
        let provider = self
            .providers
            .get(alias)
            .with_context(|| format!("unknown input `{alias}`"))?;
        let prefix = match (provider.defaults().0, path) {
            (Some(base), "") => base.to_owned(),
            (Some(base), _) => format!("{base}.{path}"),
            (None, _) => path.to_owned(),
        };
        let project = read_project(&self.entry)?;
        let mut names = BTreeSet::new();
        let mut pins = BTreeSet::new();
        let mut siblings = BTreeSet::new();
        for (key, source) in &project.named {
            let (name, member) = super::named::split(key)?;
            if name == alias && source == provider {
                if let Some(member) = member
                    && let Some(name) = child(member.split('^').next().unwrap(), path)
                {
                    names.insert(name.to_owned());
                }
                if let Some(pin) = project.urls.get(key) {
                    pins.insert(pin);
                }
            } else if let (Provider::Flake { url, .. }, Provider::Flake { url: other, .. }) =
                (provider, source)
                && url == other
                && let Some(pin) = project.urls.get(key)
            {
                siblings.insert(pin);
            }
        }
        let flake = match provider {
            Provider::Git { .. } => {
                bail!("Git input `{alias}` is a single store object; it has no members")
            }
            Provider::Manifest { path, .. } => {
                let file = self.root.join(path);
                let locked = !names.is_empty()
                    || project.absent.iter().any(|(key, source)| {
                        source == provider
                            && super::named::split(key).is_ok_and(|(name, _)| name == alias)
                    });
                if !locked || file.try_exists()? {
                    for key in super::manifest(&file)?.keys() {
                        if let Some(name) = child(key, &prefix) {
                            names.insert(name.to_owned());
                        }
                    }
                }
                None
            }
            Provider::Flake { url, .. } => {
                if pins.is_empty() {
                    pins = siblings;
                }
                ensure!(
                    pins.len() <= 1,
                    "ambiguous pins for `{alias}`; run `naktam lock --update`"
                );
                let pin = pins.pop_first();
                // Include both the declaration and the effective revision. A
                // moved pin or a changed view must not reuse unrelated names.
                let digest = Sha256::digest(serde_json::to_vec(&(url, pin, &prefix))?);
                let cache = self
                    .root
                    .join(".naktam/inputs")
                    .join(format!("{digest:x}.json"));
                Some(Flake {
                    url: pin.unwrap_or(url).clone(),
                    prefix,
                    cache,
                })
            }
        };
        Ok(Listing { names, flake })
    }
}
