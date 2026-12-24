//! A snapshot is evidence about an ordinary linked project, never instructions
//! to resolve a path or a substitute for verification. Hash the same strings
//! that were linked; never reopen the source files after checking them.
use anyhow::{Context, Result, ensure};
use naktam_db::{
    Bundle, Libraries,
    lock::{Object, Objects},
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

const FILE: &str = "naktam.sources";
const VERSION: u32 = 1;

#[derive(Default)]
pub(super) enum Mode {
    #[default]
    Off,
    Verify(Option<PathBuf>),
    Write(Option<PathBuf>),
}

impl Mode {
    pub fn set_frozen(&mut self, path: Option<&str>) -> Result<()> {
        ensure!(matches!(self, Self::Off), "duplicate --frozen");
        ensure!(path != Some(""), "expected --frozen=FILE");
        *self = Self::Verify(path.map(PathBuf::from));
        Ok(())
    }

    pub fn apply(self, bundle: &Bundle, libraries: &Libraries, inputs: &Objects) -> Result<()> {
        let file = match &self {
            Self::Off => return Ok(()),
            Self::Verify(file) | Self::Write(file) => file
                .clone()
                .unwrap_or_else(|| Path::new(&bundle.files[0].path).with_file_name(FILE)),
        };
        let actual = Snapshot::capture(bundle, libraries, inputs)?;
        if matches!(self, Self::Write(_)) {
            let mut text = serde_json::to_string_pretty(&actual)?;
            text.push('\n');
            return super::write_manifest(&file, &text);
        }
        let bytes = fs::read(&file).with_context(|| format!("cannot read {}", file.display()))?;
        let expected: Snapshot = serde_json::from_slice(&bytes)
            .with_context(|| format!("invalid source snapshot {}", file.display()))?;
        expected
            .check(&actual)
            .with_context(|| format!("frozen project mismatch: {}", file.display()))
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Snapshot {
    version: u32,
    checker: String,
    entry: String,
    inputs_sha256: String,
    modules: Vec<Module>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Module {
    name: String,
    sha256: String,
    imports: Vec<String>,
}

fn digest(bytes: impl AsRef<[u8]>) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

impl Snapshot {
    fn capture(bundle: &Bundle, libraries: &Libraries, inputs: &Objects) -> Result<Self> {
        let entry = &bundle.files[0].path;
        let logical = |path: &str| {
            libraries
                .source_name(entry, path)
                .with_context(|| format!("cannot identify source {path}"))
        };
        let mut modules = BTreeMap::new();
        for unit in &bundle.files {
            let name = logical(&unit.path)?;
            let module = Module {
                name: name.clone(),
                sha256: digest(&unit.text),
                imports: unit
                    .imports
                    .iter()
                    .map(|path| logical(path))
                    .collect::<Result<_>>()?,
            };
            ensure!(
                modules.insert(name.clone(), module).is_none(),
                "ambiguous source identity {name}"
            );
        }
        // Bind the normalized typed identities (including every selector),
        // not lock file whitespace, ordering, or store availability.
        let bindings: Vec<_> = inputs
            .iter()
            .map(|(k, v)| match v {
                Object::Drv(path) => (k, "drv", path, None),
                Object::Store(path) => (k, "store", path, None),
                Object::Output { drv, name } => (k, "output", drv, Some(name)),
            })
            .collect();
        Ok(Self {
            version: VERSION,
            checker: concat!("naktam/", env!("CARGO_PKG_VERSION"), "/reduced").into(),
            entry: logical(entry)?,
            inputs_sha256: digest(serde_json::to_vec(&bindings)?),
            modules: modules.into_values().collect(),
        })
    }

    fn check(&self, actual: &Self) -> Result<()> {
        ensure!(
            self.version == VERSION,
            "unsupported source snapshot version {}",
            self.version
        );
        ensure!(
            self.checker == actual.checker,
            "checker mismatch: expected {}, found {}",
            self.checker,
            actual.checker
        );
        ensure!(
            self.entry == actual.entry,
            "entry mismatch: expected {}, found {}",
            self.entry,
            actual.entry
        );
        ensure!(
            self.inputs_sha256 == actual.inputs_sha256,
            "object bindings changed"
        );
        let mut expected = BTreeMap::new();
        for module in &self.modules {
            ensure!(
                expected.insert(&module.name, module).is_none(),
                "duplicate source {}",
                module.name
            );
        }
        for module in &actual.modules {
            let pinned = expected
                .remove(&module.name)
                .with_context(|| format!("unexpected source {}", module.name))?;
            ensure!(
                pinned.sha256 == module.sha256,
                "source changed: {}",
                module.name
            );
            ensure!(
                pinned.imports == module.imports,
                "resolved imports changed: {}",
                module.name
            );
        }
        if let Some((name, _)) = expected.first_key_value() {
            anyhow::bail!("missing source {name}");
        }
        Ok(())
    }
}
