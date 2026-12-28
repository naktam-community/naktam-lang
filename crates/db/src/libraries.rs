//! Explicit source roots. Filesystem discovery happens at the CLI/editor
//! boundary; linking uses only this immutable mapping and package metadata.
use anyhow::{Context, Result, ensure};
use naktam_syntax::module_component;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Libraries {
    // IDs label linked modules and frozen sources. They are not import aliases.
    roots: BTreeMap<String, Root>,
    entry: Imports,
    pub(crate) origins: crate::packages::Origins,
    // Only the in-memory consumer used to check a package's public modules
    // sees this alias. Real modules retain their usual dependency scope.
    consumer: Option<Consumer>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Consumer {
    path: String,
    alias: String,
}

pub(crate) type Imports = BTreeMap<String, String>;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Root {
    path: String,
    uri: String,
    public: Option<BTreeSet<String>>,
    digest: Option<String>,
    // Unrestricted development libraries and v1 packages use the entry map.
    imports: Option<Imports>,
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
        Self::validate_name(name)?;
        self.insert(name, dir, None, None, None)?;
        self.entry.insert(name.into(), name.into());
        Ok(())
    }

    pub(crate) fn add_package(
        &mut self,
        name: &str,
        dir: &Path,
        public: &[String],
        digest: &str,
        imports: Option<Imports>,
    ) -> Result<()> {
        for alias in name.split(':') {
            Self::validate_name(alias)?;
        }
        let public = public
            .iter()
            .map(|module| normalize_module(module))
            .collect::<Result<BTreeSet<_>>>()?;
        self.insert(name, dir, Some(public), Some(digest.into()), imports)
    }

    fn insert(
        &mut self,
        name: &str,
        dir: &Path,
        public: Option<BTreeSet<String>>,
        digest: Option<String>,
        imports: Option<Imports>,
    ) -> Result<()> {
        ensure!(!self.roots.contains_key(name), "duplicate library `{name}`");
        let root = dir
            .canonicalize()
            .with_context(|| format!("cannot resolve library `{name}` at {}", dir.display()))?;
        ensure!(root.is_dir(), "library `{name}` must be a directory");
        for (other, entry) in &self.roots {
            ensure!(
                !root.starts_with(&entry.path) && !Path::new(&entry.path).starts_with(&root),
                "overlapping library roots `{other}` and `{name}`"
            );
        }
        let path = root.to_str().context("library path must be UTF-8")?;
        let path = format!("{}/", path.trim_end_matches('/'));
        self.roots.insert(
            name.into(),
            Root {
                uri: file_uri(Path::new(&path)),
                path,
                public,
                digest,
                imports,
            },
        );
        Ok(())
    }

    pub fn is_empty(&self) -> bool {
        self.roots.is_empty()
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.entry.keys().map(String::as_str)
    }

    pub(crate) fn bind_entry(&mut self, imports: Imports) {
        self.entry.extend(imports);
    }

    /// Import the advertised modules together, as a downstream client would.
    /// Do not install the source directory as another dependency root: a flat
    /// package can contain its own .naktam/deps checkouts.
    pub(crate) fn public_consumer(
        &mut self,
        source: &Path,
        package: &crate::packages::Package,
    ) -> Result<(String, String)> {
        Self::validate_name(&package.name)?;
        let mut alias = package.name.clone();
        while self.roots.contains_key(&alias) {
            alias.push('_');
        }
        let mut imports = Vec::new();
        for (i, module) in package.public.iter().enumerate() {
            let file = format!("{}.nk", normalize_module(module)?.replace('.', "/"));
            let path = source.join(&file);
            ensure!(path.is_file(), "missing public module `{file}`");
            ensure!(
                path.canonicalize()? == path,
                "symbolic link in public module `{file}`"
            );
            ensure!(
                !self.roots.values().any(|r| path.starts_with(&r.path)),
                "public module `{file}` belongs to a dependency"
            );
            imports.push(format!(r#"Public{i} = "{alias}/{file}""#));
        }
        ensure!(!imports.is_empty(), "no public modules declared");
        let path = source
            .join("<public>")
            .into_os_string()
            .into_string()
            .map_err(|_| anyhow::anyhow!("package source path must be UTF-8"))?;
        self.consumer = Some(Consumer {
            path: path.clone(),
            alias,
        });
        Ok((path, format!("!{{ {} }}\n{{}}\n", imports.join(", "))))
    }

    fn imports(&self, importer: &str) -> &Imports {
        self.roots
            .values()
            .find(|root| root.relative(importer).is_some())
            .and_then(|root| root.imports.as_ref())
            .unwrap_or(&self.entry)
    }

    pub fn names_for(&self, importer: &str) -> impl Iterator<Item = &str> {
        self.imports(importer).keys().map(String::as_str)
    }

    /// Check the resolved owner, not the import spelling. A vendored module
    /// may also be reachable relative to the consumer's own entry file.
    pub(crate) fn can_import(&self, importer: &str, target: &str) -> bool {
        for (id, root) in &self.roots {
            let Some(public) = &root.public else { continue };
            let Some(relative) = root.relative(target) else {
                continue;
            };
            return root.relative(importer).is_some()
                || (self.imports(importer).values().any(|target| target == id)
                    && relative
                        .strip_suffix(".nk")
                        .is_some_and(|path| public.contains(&path.replace('/', "."))));
        }
        true
    }

    pub fn package_digest(&self, name: &str) -> Option<&str> {
        self.roots.get(name)?.digest.as_deref()
    }

    pub fn has_root(&self, name: &str, dir: &Path) -> Result<bool> {
        let Some(path) = self.root_path(name) else {
            return Ok(false);
        };
        Ok(Path::new(path).canonicalize()? == dir.canonicalize()?)
    }

    pub fn root_path(&self, name: &str) -> Option<&str> {
        let id = self.entry.get(name).map_or(name, String::as_str);
        self.roots.get(id).map(|root| root.path.as_str())
    }

    /// Label a linked unit without exposing checkout paths.
    pub fn source_name(&self, entry: &str, path: &str) -> Option<String> {
        if path != entry {
            if let Some(module) = path.strip_prefix("naktam-std:///") {
                return Some(module.into());
            }
            for (name, root) in &self.roots {
                if let Some(relative) = path.strip_prefix(&root.path) {
                    return Some(format!("library/{name}/{relative}"));
                }
            }
        }
        Some(format!("project/{}", path.strip_prefix(directory(entry))?))
    }

    pub(crate) fn resolve(&self, importer: &str, name: &str) -> String {
        if let Some(consumer) = &self.consumer
            && importer == consumer.path
            && let Some((prefix, rest)) = name.split_once('.')
            && prefix == consumer.alias
        {
            return format!("{}{}.nk", directory(importer), rest.replace('.', "/"));
        }
        if let Some((prefix, rest)) = name.split_once('.')
            && let Some(id) = self.imports(importer).get(prefix)
            && let Some(root) = self.roots.get(id)
        {
            let base = if importer.starts_with("file://") {
                &root.uri
            } else {
                &root.path
            };
            return format!("{base}{}.nk", rest.replace('.', "/"));
        }
        format!("{}{}.nk", directory(importer), name.replace('.', "/"))
    }

    pub(crate) fn namespace(&self, entry: &str, path: &str) -> Option<String> {
        let stem = path.strip_suffix(".nk")?;
        for (name, root) in &self.roots {
            if let Some(relative) = root.relative(stem) {
                return relative
                    .split('/')
                    .all(module_component)
                    .then(|| format!("{name}.{}", relative.replace('/', ".")));
            }
        }
        let local = stem.strip_prefix(directory(entry))?.replace('/', ".");
        if let Some(consumer) = &self.consumer
            && entry == consumer.path
        {
            return Some(format!("{}.{local}", consumer.alias));
        }
        Some(local)
    }
}

impl Root {
    fn relative<'a>(&self, path: &'a str) -> Option<&'a str> {
        if path.starts_with("file://") {
            path.strip_prefix(&self.uri)
        } else {
            path.strip_prefix(&self.path)
        }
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

pub fn file_uri(path: &Path) -> String {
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
