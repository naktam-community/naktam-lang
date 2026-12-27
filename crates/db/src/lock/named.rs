//! Named inputs belong to the entry package. Only manifest metadata is read
//! here; acquiring Git trees and evaluating flake references are CLI policy.
use super::{
    Object, Objects, ProjectLock,
    external::{Bindings, External},
};
use crate::packages;
use anyhow::{Context, Result, bail, ensure};
use naktam_core::objects::output_name;
use naktam_syntax::provider_name as valid_name;
use serde::{Deserialize, Serialize};
use std::{
    borrow::Cow,
    collections::BTreeMap,
    path::{Path, PathBuf},
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)]
pub enum Provider {
    Flake {
        url: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        prefix: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        output: Option<String>,
    },
    Git {
        url: String,
        rev: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        name: Option<String>,
    },
    Manifest {
        path: PathBuf,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        prefix: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        output: Option<String>,
    },
}

pub(super) fn split(key: &str) -> Result<(&str, Option<&str>)> {
    let body = key.strip_prefix("input:").context("expected input:NAME")?;
    let (name, member) = match body.split_once('#') {
        Some((name, member)) => (name, Some(member)),
        None => (body, None),
    };
    ensure!(valid_name(name), "invalid provider name in `{key}`");
    Ok((name, member))
}

impl Provider {
    pub(super) fn defaults(&self) -> (Option<&str>, Option<&str>) {
        match self {
            Self::Flake { prefix, output, .. } | Self::Manifest { prefix, output, .. } => {
                (prefix.as_deref(), output.as_deref())
            }
            Self::Git { .. } => (None, None),
        }
    }

    pub(crate) fn validate(&self, alias: &str) -> Result<()> {
        ensure!(valid_name(alias), "invalid input name `{alias}`");
        let (prefix, output) = self.defaults();
        ensure!(
            prefix.is_none_or(|path| path.split('.').all(valid_name)),
            "invalid input prefix: expected dot-separated member names"
        );
        ensure!(
            output.is_none_or(output_name),
            "invalid default output selector"
        );
        match self {
            Self::Flake { url, .. } => ensure!(
                !url.is_empty()
                    && !url.starts_with('-')
                    && !url.contains('#')
                    && !url.contains(char::is_control)
                    && !url.contains(char::is_whitespace),
                "expected a flake reference without a selector"
            ),
            Self::Git { url, rev, name } => {
                super::external::validate_git(url, rev, name.as_deref().unwrap_or(alias))?
            }
            Self::Manifest { path, .. } => ensure!(
                path.is_relative() && !path.as_os_str().is_empty(),
                "expected a relative manifest path"
            ),
        }
        Ok(())
    }

    pub(super) fn select<'a>(
        &'a self,
        key: &'a str,
        objects: &Objects,
        pinned: bool,
    ) -> Result<External<'a>> {
        let (alias, member) = split(key)?;
        if let Self::Git { url, rev, name } = self {
            ensure!(
                member.is_none(),
                "Git input `{alias}` is a single store object; use `input:{alias}`"
            );
            return Ok(External::Git {
                url,
                rev,
                name: name.as_deref().unwrap_or(alias),
            });
        }
        let selector = member.with_context(|| format!("expected input:{alias}#MEMBER[^OUTPUT]"))?;
        let (attr, output) = super::external::selector(selector, key)?;
        // Keep the logical key unchanged. Only the upstream lookup uses the
        // configured prefix; a written output takes precedence over the default.
        let (prefix, default_output) = self.defaults();
        let output = output.or(default_output);
        let attr = if let Some(prefix) = prefix {
            ensure!(
                !attr.starts_with('.'),
                "absolute member `{attr}` cannot be used with input prefix `{prefix}`"
            );
            Cow::Owned(format!("{prefix}.{attr}"))
        } else {
            Cow::Borrowed(attr)
        };
        if let Self::Flake { url, .. } = self {
            return Ok(External::Nix {
                flake: url,
                attr,
                output,
            });
        }
        // During discovery the manifest is authoritative. Afterwards the
        // copied identity is sufficient even if the upstream file disappears.
        let object = objects
            .get(if pinned { key } else { attr.as_ref() })
            .with_context(|| {
                if pinned {
                    format!("unresolved external input `{key}`; run `naktam lock`")
                } else {
                    format!("manifest `{alias}` has no member `{attr}`")
                }
            })?;
        let object = match (output, object) {
            (None, obj) => obj.clone(),
            (Some(name), Object::Drv(drv)) if !pinned => Object::Output {
                drv: drv.clone(),
                name: name.into(),
            },
            (Some(name), Object::Output { name: selected, .. }) if selected == name => {
                object.clone()
            }
            _ => bail!("output selection does not match `{key}`"),
        };
        Ok(External::Literal(object))
    }
}

#[derive(Default)]
pub struct Catalog {
    pub root: PathBuf,
    providers: BTreeMap<String, Provider>,
    members: Objects,
}

impl Catalog {
    pub(super) fn load(
        entry: &Path,
        imports: &[naktam_syntax::Import],
        project: &ProjectLock,
        mode: Bindings,
    ) -> Result<Self> {
        let mut keys = imports
            .iter()
            .filter_map(|i| i.artifact.as_ref())
            .map(|s| s.key.as_str())
            .filter(|k| k.starts_with("input:"))
            .peekable();
        let mut namespaces = imports
            .iter()
            .filter_map(|i| i.input_namespace())
            .peekable();
        if mode == Bindings::Explicit || (keys.peek().is_none() && namespaces.peek().is_none()) {
            return Ok(Self::default());
        }
        let entry = std::path::absolute(entry)?;
        let root = packages::discover(entry.parent().context("missing entry directory")?)?
            .context("named inputs require a naktam.toml package")?;
        let providers = packages::read_manifest(&root)?.inputs;
        let lookup = |alias: &str| {
            providers.get(alias).with_context(|| {
                format!("unknown input `{alias}`; declare [inputs.{alias}] in naktam.toml")
            })
        };
        for namespace in namespaces {
            let alias = namespace.split(['#', '^']).next().unwrap();
            let provider = lookup(alias)?;
            ensure!(
                namespace == alias || !matches!(provider, Provider::Git { .. }),
                "Git input `{alias}` is a single store object; use `input:{alias}`"
            );
        }
        let mut manifests = BTreeMap::new();
        let mut members = Objects::new();
        for key in keys {
            let (alias, _) = split(key)?;
            let provider = lookup(alias)?;
            let pinned = mode != Bindings::Discover && project.objects.contains_key(key);
            if pinned {
                ensure!(
                    project.named.get(key) == Some(provider),
                    "provider for `{key}` changed; run `naktam lock --update`"
                );
            }
            if let Provider::Manifest { path, .. } = provider {
                if pinned || mode == Bindings::Locked {
                    let object = project.objects.get(key).with_context(|| {
                        format!("unresolved external input `{key}`; run `naktam lock`")
                    })?;
                    members.insert(key.into(), object.clone());
                    continue;
                }
                let objects = match manifests.entry(path) {
                    std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                    std::collections::btree_map::Entry::Vacant(e) => {
                        e.insert(super::manifest(&root.join(path))?)
                    }
                };
                let source = provider.select(key, objects, false)?;
                if let External::Literal(object) = source {
                    members.insert(key.into(), object);
                }
            }
        }
        Ok(Self {
            root,
            providers,
            members,
        })
    }

    pub fn provider(&self, key: &str) -> Result<Option<&Provider>> {
        if !key.starts_with("input:") {
            return Ok(None);
        }
        let (name, _) = split(key)?;
        let provider = self
            .providers
            .get(name)
            .with_context(|| format!("unknown input `{name}`"))?;
        Ok(Some(provider))
    }

    pub fn source<'a>(&'a self, key: &'a str) -> Result<Option<External<'a>>> {
        let Some(provider) = self.provider(key)? else {
            return External::parse(key);
        };
        Ok(Some(provider.select(key, &self.members, true)?))
    }
}
