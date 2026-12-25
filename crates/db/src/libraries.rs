//! Explicit source roots. Filesystem discovery happens at the CLI/editor
//! boundary; linking uses only this immutable mapping and package metadata.
use anyhow::{Context, Result, ensure};
use naktam_syntax::module_component;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Libraries(BTreeMap<String, Root>);

#[derive(Clone, Debug, PartialEq, Eq)]
struct Root {
    path: String,
    public: Option<BTreeSet<String>>,
    digest: Option<String>,
}

impl Libraries {
    pub fn validate_name(name: &str) -> Result<()> {
        ensure!(
            module_component(name) && name != "Std",
            "invalid or reserved library name `{name}`"
        );
        Ok(())
    }

    /// Add an unrestricted development root. This remains useful to the LSP
    /// and explicit local overrides; package manifests use `add_package`.
    pub fn add(&mut self, name: &str, dir: &Path) -> Result<()> {
        self.insert(name, dir, None, None)
    }

    pub fn add_package(
        &mut self,
        name: &str,
        dir: &Path,
        public: &[String],
        digest: &str,
    ) -> Result<()> {
        let public = public
            .iter()
            .map(|module| normalize_module(module))
            .collect::<Result<BTreeSet<_>>>()?;
        self.insert(name, dir, Some(public), Some(digest.into()))
    }

    fn insert(
        &mut self,
        name: &str,
        dir: &Path,
        public: Option<BTreeSet<String>>,
        digest: Option<String>,
    ) -> Result<()> {
        Self::validate_name(name)?;
        ensure!(!self.0.contains_key(name), "duplicate library `{name}`");
        let root = dir
            .canonicalize()
            .with_context(|| format!("cannot resolve library `{name}` at {}", dir.display()))?;
        ensure!(root.is_dir(), "library `{name}` must be a directory");
        for (other, entry) in &self.0 {
            ensure!(
                !root.starts_with(&entry.path) && !Path::new(&entry.path).starts_with(&root),
                "overlapping library roots `{other}` and `{name}`"
            );
        }
        let path = root.to_str().context("library path must be UTF-8")?;
        self.0.insert(
            name.into(),
            Root {
                path: format!("{}/", path.trim_end_matches('/')),
                public,
                digest,
            },
        );
        Ok(())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.0.keys().map(String::as_str)
    }

    pub fn is_public(&self, module: &str) -> bool {
        let Some((package, rest)) = module.split_once('.') else {
            return true;
        };
        let Some(public) = self.0.get(package).and_then(|root| root.public.as_ref()) else {
            return true;
        };
        public.contains(module) || public.contains(rest)
    }

    pub fn package_digest(&self, name: &str) -> Option<&str> {
        self.0.get(name)?.digest.as_deref()
    }

    pub fn has_root(&self, name: &str, dir: &Path) -> Result<bool> {
        let Some(root) = self.0.get(name) else {
            return Ok(false);
        };
        Ok(Path::new(&root.path).canonicalize()? == dir.canonicalize()?)
    }

    pub fn root_path(&self, name: &str) -> Option<&str> {
        self.0.get(name).map(|root| root.path.as_str())
    }

    /// Label a linked unit without exposing checkout paths.
    pub fn source_name(&self, entry: &str, path: &str) -> Option<String> {
        if path != entry {
            if let Some(module) = path.strip_prefix("naktam-std:///") {
                return Some(module.into());
            }
            for (name, root) in &self.0 {
                if let Some(relative) = path.strip_prefix(&root.path) {
                    return Some(format!("library/{name}/{relative}"));
                }
            }
        }
        Some(format!("project/{}", path.strip_prefix(directory(entry))?))
    }

    pub(crate) fn resolve(&self, importer: &str, name: &str) -> String {
        if let Some((prefix, rest)) = name.split_once('.')
            && let Some(root) = self.0.get(prefix)
        {
            let base = if importer.starts_with("file://") {
                file_uri(Path::new(&root.path))
            } else {
                root.path.clone()
            };
            return format!("{base}{}.nk", rest.replace('.', "/"));
        }
        format!("{}{}.nk", directory(importer), name.replace('.', "/"))
    }

    pub(crate) fn namespace(&self, entry: &str, path: &str) -> Option<String> {
        let stem = path.strip_suffix(".nk")?;
        for (name, root) in &self.0 {
            let relative = if stem.starts_with("file://") {
                stem.strip_prefix(&file_uri(Path::new(&root.path)))
            } else {
                stem.strip_prefix(&root.path)
            };
            if let Some(relative) = relative {
                return relative
                    .split('/')
                    .all(module_component)
                    .then(|| format!("{name}.{}", relative.replace('/', ".")));
            }
        }
        Some(stem.strip_prefix(directory(entry))?.replace('/', "."))
    }
}

fn normalize_module(module: &str) -> Result<String> {
    let module = module.strip_suffix(".nk").unwrap_or(module);
    ensure!(
        !module.is_empty() && module.split('/').all(module_component),
        "invalid public module `{module}`"
    );
    Ok(module.replace('/', "."))
}

fn directory(path: &str) -> &str {
    path.rfind('/').map_or("", |i| &path[..=i])
}

fn file_uri(path: &Path) -> String {
    use std::fmt::Write;
    let mut uri = String::from("file://");
    for b in path.to_string_lossy().bytes() {
        if b.is_ascii_alphanumeric() || b"/-._~".contains(&b) {
            uri.push(b as char);
        } else {
            write!(uri, "%{b:02X}").unwrap();
        }
    }
    uri
}

pub fn local_path(path: &str) -> Option<String> {
    let Some(uri) = path.strip_prefix("file://") else {
        return (!path.contains("://")).then(|| path.to_owned());
    };
    if !uri.starts_with('/') {
        return None;
    }
    let mut bytes = uri.bytes();
    let mut decoded = Vec::new();
    while let Some(b) = bytes.next() {
        decoded.push(if b == b'%' {
            let hi = (bytes.next()? as char).to_digit(16)?;
            let lo = (bytes.next()? as char).to_digit(16)?;
            (hi * 16 + lo) as u8
        } else {
            b
        });
    }
    String::from_utf8(decoded).ok()
}
