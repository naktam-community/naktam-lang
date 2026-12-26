//! Object manifests describe identities, not availability. Parsing never calls Nix.
pub mod external;
use anyhow::{Context, Result, bail, ensure};
pub use naktam_core::objects::{Object, Objects};
use std::{fs, io::ErrorKind, path::Path};

pub const FILE: &str = "naktam.lock";
const RECURSIVE: &str = "# naktam.lock v3";
const HEADER: &str = "# naktam.lock v2";
const SOURCES: &str = "# naktam.lock v4";

/// Ordinary object manifests need no acquisition metadata. A project lock
/// additionally remembers the pinned flake URL used for each source key.
#[derive(Default)]
pub struct ProjectLock {
    pub objects: Objects,
    pub urls: std::collections::BTreeMap<String, String>,
}

impl ProjectLock {
    pub fn encode(&self) -> Result<String> {
        let manifest = encode(&self.objects)?;
        if self.urls.is_empty() {
            return Ok(manifest);
        }
        let (_, objects) = manifest.split_once('\n').unwrap();
        Ok(format!(
            "{SOURCES}\n{}\n{objects}",
            serde_json::to_string(&self.urls)?
        ))
    }
}

fn validate(key: &str, object: &Object) -> Result<()> {
    ensure!(
        naktam_core::objects::valid_key(key),
        "invalid input name {key:?}"
    );
    match object {
        Object::Store(path) => ensure!(
            naktam_core::objects::store_name(path).is_some(),
            "expected {key}=store:/nix/store/…"
        ),
        Object::Drv(path) | Object::Output { drv: path, .. } => {
            ensure!(
                naktam_core::objects::deriving_path(path).is_some()
                    && (!path.contains('^') || matches!(object, Object::Output { .. })),
                "expected {key}=/nix/store/….drv"
            );
            if let Object::Output { name, .. } = object {
                ensure!(
                    naktam_core::objects::output_name(name),
                    "{key}: invalid output name {name:?}"
                );
            }
        }
    }
    Ok(())
}

pub fn binding(value: &str) -> Result<Object> {
    if let Some(path) = value.strip_prefix("store:") {
        return Ok(Object::Store(path.into()));
    }
    let value = value
        .strip_prefix("drv:")
        .context("expected drv: or store: object kind")?;
    Ok(match value.rsplit_once('^') {
        Some((drv, name)) => Object::Output {
            drv: drv.into(),
            name: name.into(),
        },
        None => Object::Drv(value.into()),
    })
}

pub fn format_object(object: &Object) -> String {
    match object {
        Object::Drv(path) => format!("drv:{path}"),
        Object::Store(path) => format!("store:{path}"),
        Object::Output { drv, name } => format!("drv:{drv}^{name}"),
    }
}

pub fn encode(inputs: &Objects) -> Result<String> {
    let header = if inputs
        .values()
        .any(|o| matches!(o,Object::Output{drv,..} if drv.contains('^')))
    {
        RECURSIVE
    } else {
        HEADER
    };
    let mut text = format!("{header}\n");
    for (key, object) in inputs {
        validate(key, object)?;
        text.push_str(&format!("{key}={}\n", format_object(object)));
    }
    Ok(text)
}

fn parse_project(text: &str) -> Result<ProjectLock> {
    let mut lines = text.lines();
    let version = match lines.next() {
        Some("# naktam.lock v1") => 1,
        Some(HEADER) => 2,
        Some(RECURSIVE) => 3,
        Some(SOURCES) => 4,
        _ => bail!("expected {HEADER}, v1, v3 or v4"),
    };
    let mut project = ProjectLock::default();
    if version == 4 {
        project.urls = serde_json::from_str(lines.next().context("missing flake pins")?)
            .context("invalid flake pins")?;
    }
    let mut inputs = Objects::new();
    for (i, line) in lines.enumerate() {
        let (key, value) = line.split_once('=').with_context(|| {
            format!(
                "line {}: expected KEY=OBJECT",
                i + 2 + usize::from(version == 4)
            )
        })?;
        let object = if version == 1 {
            Object::Drv(value.into())
        } else {
            binding(value).with_context(|| format!("input `{key}`"))?
        };
        ensure!(
            version >= 3 || !matches!(&object,Object::Output{drv,..} if drv.contains('^')),
            "recursive selectors require a v3 manifest"
        );
        validate(key, &object)?;
        ensure!(
            inputs.insert(key.into(), object).is_none(),
            "duplicate input {key}"
        );
    }
    for (key, url) in &project.urls {
        ensure!(
            inputs.contains_key(key)
                && matches!(
                    external::External::parse(key)?,
                    Some(external::External::Nix { .. })
                )
                && !url.is_empty()
                && !url.starts_with('-')
                && !url.contains(['#', '\n', '\r', '\0']),
            "invalid flake pin for `{key}`"
        );
    }
    project.objects = inputs;
    Ok(project)
}

fn project_manifest(path: &Path) -> Result<ProjectLock> {
    let text =
        fs::read_to_string(path).with_context(|| format!("cannot read {}", path.display()))?;
    parse_project(&text).with_context(|| format!("invalid {}", path.display()))
}

pub fn manifest(path: &Path) -> Result<Objects> {
    Ok(project_manifest(path)?.objects)
}

/// Only a missing implicit sibling manifest means no inputs.
pub fn read(entry: &Path) -> Result<Objects> {
    Ok(read_project(entry)?.objects)
}

pub fn read_project(entry: &Path) -> Result<ProjectLock> {
    match project_manifest(&entry.with_file_name(FILE)) {
        Err(err)
            if err
                .downcast_ref::<std::io::Error>()
                .is_some_and(|e| e.kind() == ErrorKind::NotFound) =>
        {
            Ok(ProjectLock::default())
        }
        result => result,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn parse(text: &str) -> Result<Objects> {
        Ok(parse_project(text)?.objects)
    }
    #[test]
    fn recursive_selection_round_trip_and_shape() {
        let lock = "# naktam.lock v3\nlib=drv:/nix/store/tool.drv^out^nested^bin\n";
        let pins = parse(lock).unwrap();
        assert_eq!(encode(&pins).unwrap(), lock);
        assert_eq!(
            pins["lib"].store_input(),
            Some(naktam_core::StoreInput::Selected("bin".into()))
        );
        for bad in [
            "out^^bin",
            "out^nested^",
            "out^a,b^out",
            "out^../dir^bin",
            "out^drvPath^out",
        ] {
            assert!(parse(&lock.replace("out^nested^bin", bad)).is_err());
        }
    }
    #[test]
    fn versions_kinds_and_selection_round_trip_without_store_access() {
        let old = parse("# naktam.lock v1\na=/nix/store/tool.drv\n").unwrap();
        assert_eq!(old["a"], Object::Drv("/nix/store/tool.drv".into()));
        let text = "# naktam.lock v2\na=drv:/nix/store/tool.drv\nb=store:/nix/store/tool.drv\nc=drv:/nix/store/tool.drv^bin\n";
        let pins = parse(text).unwrap();
        assert_ne!(pins["a"], pins["b"]);
        assert_eq!(encode(&pins).unwrap(), text);
        for bad in [
            "a=drv:/nix/store/a.drv",
            "x=/nix/store/a.drv",
            "d=store:/nix/store/..",
            "d=store:/nix/store/dir/file",
            "d=drv:/nix/store/tool.drv^dev,out",
            "d=drv:/nix/store/tool.drv^out^bin",
            "d=drv:/nix/store/tool.drv^",
            "d=store:/tmp/tool",
        ] {
            assert!(parse(&format!("{text}{bad}\n")).is_err(), "{bad}");
        }
    }
}
