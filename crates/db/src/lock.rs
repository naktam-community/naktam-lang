//! Object manifests describe identities, not availability. Parsing never calls Nix.
pub mod discovery;
pub mod external;
pub mod named;
use anyhow::{Context, Result, bail, ensure};
pub use naktam_core::objects::{Object, Objects};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::ErrorKind,
    path::Path,
};

pub const FILE: &str = "naktam.lock";
const RECURSIVE: &str = "# naktam.lock v3";
const HEADER: &str = "# naktam.lock v2";
const SOURCES: &str = "# naktam.lock v4";
const PROVIDERS: &str = "# naktam.lock v5";

// Usually one provider covers every key for a flake. For shared locks with
// different revisions (or manually bound keys), record exact keys instead.
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct FlakePin {
    url: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    flakes: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    keys: Vec<String>,
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Provider {
    Pin(FlakePin),
    Absent {
        absent: String,
        source: named::Provider,
    },
    Named {
        input: String,
        source: named::Provider,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        keys: Vec<String>,
    },
}

fn flake_keys<'a>(
    objects: &'a Objects,
    named: &'a BTreeMap<String, named::Provider>,
) -> BTreeMap<&'a str, Vec<&'a str>> {
    let mut flakes = BTreeMap::<_, Vec<_>>::new();
    for key in objects.keys() {
        if let Some(named::Provider::Flake { url, .. }) = named.get(key) {
            flakes.entry(url.as_str()).or_default().push(key.as_str());
        } else if let Ok(Some(external::External::Nix { flake, .. })) =
            external::External::parse(key)
        {
            flakes.entry(flake).or_default().push(key.as_str());
        }
    }
    flakes
}

/// Ordinary object manifests need no acquisition metadata. A project lock
/// additionally remembers provider declarations and pinned flake URLs per key.
#[derive(Default)]
pub struct ProjectLock {
    pub objects: Objects,
    pub urls: BTreeMap<String, String>,
    pub named: BTreeMap<String, named::Provider>,
    /// Negative manifest lookups are acquisition facts, never artifacts.
    pub absent: BTreeMap<String, named::Provider>,
}

impl ProjectLock {
    pub fn encode(&self) -> Result<String> {
        let manifest = encode(&self.objects)?;
        if self.urls.is_empty() && self.named.is_empty() && self.absent.is_empty() {
            return Ok(manifest);
        }
        let mut providers = BTreeMap::new();
        let mut remaining = self.urls.len();
        for (flake, keys) in flake_keys(&self.objects, &self.named) {
            let shared = keys
                .iter()
                .all(|k| self.urls.get(*k) == self.urls.get(keys[0]));
            for key in &keys {
                let Some(url) = self.urls.get(*key) else {
                    continue;
                };
                let provider = providers.entry(url).or_insert_with(|| FlakePin {
                    url: url.clone(),
                    flakes: vec![],
                    keys: vec![],
                });
                if shared {
                    provider.flakes.push(flake.into());
                    remaining -= keys.len();
                    break;
                }
                provider.keys.push((*key).into());
                remaining -= 1;
            }
        }
        ensure!(remaining == 0, "orphan flake pins");
        let mut table: Vec<_> = providers.into_values().map(Provider::Pin).collect();
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for (key, source) in &self.named {
            let (alias, _) = named::split(key)?;
            groups.entry((alias, source)).or_default().push(key.clone());
        }
        let aliases = input_keys(&self.objects);
        for ((alias, source), mut keys) in groups {
            if aliases
                .get(alias)
                .is_some_and(|all| all.len() == keys.len())
            {
                keys.clear();
            }
            table.push(Provider::Named {
                input: alias.into(),
                source: source.clone(),
                keys,
            });
        }
        for (key, source) in &self.absent {
            validate_absence(key, source, &self.objects)?;
            table.push(Provider::Absent {
                absent: key.clone(),
                source: source.clone(),
            });
        }
        let (_, objects) = manifest.split_once('\n').unwrap();
        Ok(format!(
            "{PROVIDERS}\n{}\n{objects}",
            serde_json::to_string(&table)?
        ))
    }
}

fn validate_absence(key: &str, source: &named::Provider, objects: &Objects) -> Result<()> {
    ensure!(
        matches!(source, named::Provider::Manifest { .. })
            && naktam_core::objects::valid_key(key)
            && !objects.contains_key(key),
        "invalid absent manifest member `{key}`"
    );
    source.validate(named::split(key)?.0)?;
    source.member(key)?;
    Ok(())
}

fn input_keys(objects: &Objects) -> BTreeMap<&str, Vec<&str>> {
    let mut aliases = BTreeMap::<_, Vec<_>>::new();
    for key in objects.keys() {
        if key.starts_with("input:")
            && let Ok((alias, _)) = named::split(key)
        {
            aliases.entry(alias).or_default().push(key.as_str());
        }
    }
    aliases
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
        Some(PROVIDERS) => 5,
        _ => bail!("expected {HEADER}, v1, v3, v4 or v5"),
    };
    let mut project = ProjectLock::default();
    let mut providers: Vec<Provider> = Vec::new();
    if version == 5 {
        providers = serde_json::from_str(lines.next().context("missing providers")?)
            .context("invalid input providers")?;
        ensure!(!providers.is_empty(), "empty provider table");
    } else if version == 4 {
        project.urls = serde_json::from_str(lines.next().context("missing flake pins")?)
            .context("invalid flake pins")?;
    }
    let mut inputs = Objects::new();
    for (i, line) in lines.enumerate() {
        let (key, value) = line.split_once('=').with_context(|| {
            format!(
                "line {}: expected KEY=OBJECT",
                i + 2 + usize::from(version >= 4)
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
    if !providers.is_empty() {
        let aliases = input_keys(&inputs);
        let mut pins = Vec::new();
        for provider in providers {
            match provider {
                Provider::Pin(pin) => pins.push(pin),
                Provider::Absent { absent, source } => {
                    validate_absence(&absent, &source, &inputs)?;
                    ensure!(
                        project.absent.insert(absent.clone(), source).is_none(),
                        "duplicate absence for `{absent}`"
                    );
                }
                Provider::Named {
                    input,
                    source,
                    mut keys,
                } => {
                    source.validate(&input)?;
                    let all = aliases
                        .get(input.as_str())
                        .with_context(|| format!("unused provider `{input}`"))?;
                    if keys.is_empty() {
                        keys.extend(all.iter().map(|k| (*k).to_owned()));
                    }
                    for key in keys {
                        ensure!(
                            inputs.contains_key(&key) && named::split(&key)?.0 == input,
                            "invalid provider member `{key}`"
                        );
                        ensure!(
                            project.named.insert(key.clone(), source.clone()).is_none(),
                            "duplicate provider for `{key}`"
                        );
                    }
                }
            }
        }
        let flakes = flake_keys(&inputs, &project.named);
        let mut seen = BTreeSet::new();
        for FlakePin {
            url,
            flakes: names,
            mut keys,
        } in pins
        {
            ensure!(seen.insert(url.clone()), "duplicate flake provider `{url}`");
            for name in names {
                let group = flakes
                    .get(name.as_str())
                    .with_context(|| format!("unknown flake `{name}`"))?;
                keys.extend(group.iter().map(|k| (*k).to_owned()));
            }
            ensure!(!keys.is_empty(), "unused flake provider `{url}`");
            for key in keys {
                ensure!(
                    project.urls.insert(key.clone(), url.clone()).is_none(),
                    "duplicate flake pin for `{key}`"
                );
            }
        }
    }
    for (key, url) in &project.urls {
        ensure!(
            inputs.contains_key(key)
                && (matches!(project.named.get(key), Some(named::Provider::Flake { .. }))
                    || matches!(
                        external::External::parse(key)?,
                        Some(external::External::Nix { .. })
                    ))
                && !url.is_empty()
                && !url.starts_with('-')
                && !url.contains(['#', '\n', '\r', '\0']),
            "invalid flake pin for `{key}`"
        );
    }
    for (key, source) in &project.named {
        source.select(key, &inputs, true)?;
        ensure!(
            !matches!(source, named::Provider::Flake { .. }) || project.urls.contains_key(key),
            "missing flake pin for `{key}`"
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
    fn v4_migration_shares_providers_without_conflating_sibling_pins() {
        let old = concat!(
            "# naktam.lock v4\n",
            r#"{"nix:p#a":"url1","nix:p#b^dev":"url1","nix:alias#x":"url1","nix:q#a":"url1","nix:q#b":"url2"}"#,
            "\n",
            "nix:p#a=drv:/nix/store/a.drv\nnix:p#b^dev=drv:/nix/store/b.drv^dev\n",
            "nix:alias#x=drv:/nix/store/x.drv\nnix:q#a=drv:/nix/store/a.drv\n",
            "nix:q#b=drv:/nix/store/other.drv\nnix:q#manual=drv:/nix/store/m.drv\n",
            "src=store:/nix/store/source\n"
        );
        let original = parse_project(old).unwrap();
        let text = original.encode().unwrap();
        assert!(text.starts_with(PROVIDERS));
        assert_eq!(text.matches("url1").count(), 1);
        assert!(text.contains(r#""flakes":["alias","p"]"#));
        let new = parse_project(&text).unwrap();
        assert_eq!(new.objects, original.objects);
        assert_eq!(new.urls, original.urls);
        assert_eq!(new.encode().unwrap(), text);
    }

    #[test]
    fn absence_is_manifest_metadata_not_an_object() {
        let entry = r#"{"absent":"input:tools#editor^bin","source":{"type":"manifest","path":"tools.lock"}}"#;
        let text = format!("{PROVIDERS}\n[{entry}]\n");
        let project = parse_project(&text).unwrap();
        assert!(project.objects.is_empty());
        assert_eq!(project.encode().unwrap(), text);
        assert!(
            parse(&format!(
                "{text}input:tools#editor^bin=drv:/nix/store/e.drv^bin\n"
            ))
            .is_err()
        );
        assert!(parse(&format!("{PROVIDERS}\n[{entry},{entry}]\n")).is_err());
        assert!(parse(&text.replace("^bin", "^bin^dev")).is_err());
        assert!(parse(&text.replace("#editor^bin", "")).is_err());
        assert!(parse(&text.replace(r#""manifest","path""#, r#""flake","url""#)).is_err());
    }

    #[test]
    fn shared_named_providers_keep_sibling_revisions_and_source_kinds() {
        let text = concat!(
            "# naktam.lock v5\n",
            r#"[{"url":"pinned","flakes":["registry"]},{"input":"tools","source":{"type":"flake","url":"registry"},"keys":["input:tools#a"]},{"input":"tools","source":{"type":"manifest","path":"objects"},"keys":["input:tools#b^dev"]}]"#,
            "\n",
            "input:tools#a=drv:/nix/store/a.drv\ninput:tools#b^dev=drv:/nix/store/b.drv^out^dev\n"
        );
        let project = parse_project(text).unwrap();
        assert_eq!(project.encode().unwrap(), text);
        assert_eq!(project.urls.len(), 1);
        assert_eq!(project.urls["input:tools#a"], "pinned");
        assert!(parse_project(&text.replace("#b^dev=", "#b^bin=")).is_err());
        assert!(
            parse_project(&text.replace("\"keys\":[\"input:tools#a\"]", "\"keys\":[]")).is_err()
        );
    }

    #[test]
    fn reject_ambiguous_or_orphan_providers() {
        for table in [
            r#"[]"#,
            r#"[{"url":"u"}]"#,
            r#"[{"url":"u","flakes":["other"]}]"#,
            r#"[{"url":"u","keys":["nix:p#missing"]}]"#,
            r#"[{"url":"--help","flakes":["p"]}]"#,
            r#"[{"url":"u","flakes":["p"],"keys":["nix:p#a"]}]"#,
            r#"[{"url":"u","flakes":["p"]},{"url":"u","flakes":["q"]}]"#,
        ] {
            let text = format!(
                "{PROVIDERS}\n{table}\nnix:p#a=drv:/nix/store/a.drv\nnix:q#b=drv:/nix/store/b.drv\n"
            );
            assert!(parse(&text).is_err(), "{table}");
        }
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
