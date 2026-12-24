//! Explicit local source roots. Only configuration and workspace refresh
//! touch the filesystem; Salsa linking uses the same pure path calculation.
use anyhow::{Context, Result, ensure};
use naktam_syntax::module_component;
use std::{collections::BTreeMap, path::Path};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Libraries(BTreeMap<String, String>);

impl Libraries {
    pub(crate) fn validate_name(name: &str) -> Result<()> {
        ensure!(
            module_component(name) && name != "Std",
            "invalid or reserved library name `{name}`"
        );
        Ok(())
    }

    pub fn add(&mut self, name: &str, dir: &Path) -> Result<()> {
        Self::validate_name(name)?;
        ensure!(!self.0.contains_key(name), "duplicate library `{name}`");
        let root = dir
            .canonicalize()
            .with_context(|| format!("cannot resolve library `{name}` at {}", dir.display()))?;
        ensure!(root.is_dir(), "library `{name}` must be a directory");
        for (other, path) in &self.0 {
            ensure!(
                !root.starts_with(path) && !Path::new(path).starts_with(&root),
                "overlapping library roots `{other}` and `{name}`"
            );
        }
        let path = root.to_str().context("library path must be UTF-8")?;
        self.0
            .insert(name.into(), format!("{}/", path.trim_end_matches('/')));
        Ok(())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.0.keys().map(String::as_str)
    }

    /// Label a linked CLI unit without exposing checkout paths. A local
    /// directory and an explicitly mapped source root are different origins.
    pub fn source_name(&self, entry: &str, path: &str) -> Option<String> {
        if path != entry {
            if let Some(module) = path.strip_prefix("naktam-std:///") {
                return Some(module.into());
            }
            for (name, root) in &self.0 {
                if let Some(relative) = path.strip_prefix(root) {
                    return Some(format!("library/{name}/{relative}"));
                }
            }
        }
        Some(format!("project/{}", path.strip_prefix(directory(entry))?))
    }

    // The first component selects a configured directory only for paths
    // with a slash. A sibling Foo.nk is never captured by a library Foo.
    pub(crate) fn resolve(&self, importer: &str, name: &str) -> String {
        if let Some((prefix, rest)) = name.split_once('.')
            && let Some(root) = self.0.get(prefix)
        {
            let base = if importer.starts_with("file://") {
                file_uri(root)
            } else {
                root.clone()
            };
            return format!("{base}{}.nk", rest.replace('.', "/"));
        }
        format!("{}{}.nk", directory(importer), name.replace('.', "/"))
    }

    // Derive the declaration prefix from the resolved path, not whichever
    // import spelling was visited first in a diamond.
    pub(crate) fn namespace(&self, entry: &str, path: &str) -> Option<String> {
        let stem = path.strip_suffix(".nk")?;
        for (name, root) in &self.0 {
            let relative = if stem.starts_with("file://") {
                stem.strip_prefix(&file_uri(root))
            } else {
                stem.strip_prefix(root)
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

fn directory(path: &str) -> &str {
    path.rfind('/').map_or("", |i| &path[..=i])
}

// Keep editor keys as file URIs, including for library directories with spaces.
fn file_uri(path: &str) -> String {
    use std::fmt::Write;
    let mut uri = String::from("file://");
    for b in path.bytes() {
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
