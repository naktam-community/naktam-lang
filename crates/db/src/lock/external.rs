//! External source strings are manifest keys. Only the acquisition command
//! resolves flakes; checking a source needs just the shape of its selection.
use super::{Object, Objects, ProjectLock, binding, named::Catalog, validate};
use anyhow::{Context, Result, ensure};
use naktam_core::objects::output_name;
use std::{borrow::Cow, collections::BTreeSet, path::Path};

pub(super) fn validate_git(url: &str, rev: &str, name: &str) -> Result<()> {
    ensure!(
        (url.starts_with("https://") || url.starts_with("file:///"))
            && !url.contains(char::is_whitespace)
            && !url.contains(char::is_control)
            && !url.contains('#')
            && crate::packages::git_revision(rev)
            && naktam_core::objects::derivation_name(name),
        "expected an HTTPS or file URL, full lowercase Git commit ID and store name"
    );
    Ok(())
}

pub(super) fn selector<'a>(value: &'a str, key: &str) -> Result<(&'a str, Option<&'a str>)> {
    let (attr, output) = match value.split_once('^') {
        Some((base, name)) => {
            ensure!(output_name(name), "invalid output selector in `{key}`");
            (base, Some(name))
        }
        None => (value, None),
    };
    ensure!(
        !attr.is_empty()
            && !attr.contains('#')
            && !attr.contains(char::is_whitespace)
            && !attr.contains(char::is_control),
        "invalid member in `{key}`"
    );
    Ok((attr, output))
}

#[derive(Debug)]
pub enum External<'a> {
    Literal(Object),
    Git {
        url: &'a str,
        rev: &'a str,
        name: &'a str,
    },
    Nix {
        flake: &'a str,
        attr: Cow<'a, str>,
        output: Option<&'a str>,
    },
}

impl<'a> External<'a> {
    pub fn parse(key: &'a str) -> Result<Option<Self>> {
        if key.starts_with("drv:") || key.starts_with("store:") {
            let object = binding(key)?;
            validate(key, &object)?;
            return Ok(Some(Self::Literal(object)));
        }
        if let Some(source) = key.strip_prefix("git:") {
            let (url, snapshot) = source.split_once('#').unwrap_or_default();
            let (rev, name) = snapshot.split_once('/').unwrap_or_default();
            validate_git(url, rev, name)
                .with_context(|| format!("expected git:URL#COMMIT/NAME, got `{key}`"))?;
            return Ok(Some(Self::Git { url, rev, name }));
        }
        let Some(source) = key.strip_prefix("nix:") else {
            return Ok(None);
        };
        let (flake, member) = source.split_once('#').unwrap_or_default();
        ensure!(
            !flake.is_empty()
                && !flake.starts_with('-')
                && !flake.contains('^')
                && !flake.contains(char::is_whitespace)
                && !flake.contains(char::is_control),
            "expected nix:FLAKE#ATTR or nix:FLAKE#ATTR^OUTPUT, got `{key}`"
        );
        let (attr, output) = selector(member, key)?;
        Ok(Some(Self::Nix {
            flake,
            attr: Cow::Borrowed(attr),
            output,
        }))
    }

    pub fn object(&self, path: String) -> Object {
        match self {
            Self::Literal(obj) => obj.clone(),
            Self::Git { .. } => Object::Store(path),
            Self::Nix { output: None, .. } => Object::Drv(path),
            Self::Nix {
                output: Some(name), ..
            } => Object::Output {
                drv: path,
                name: (*name).into(),
            },
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Bindings {
    Symbolic,
    Discover,
    Locked,
    Explicit,
}

/// Fill in symbolic shapes for the editor and pure commands, never for
/// registration, realization or snapshots. Explicit overrides may use the
/// local name instead of spelling a full source string on the command line.
pub fn bind(
    entry: &Path,
    imports: &[naktam_syntax::Import],
    project: ProjectLock,
    mode: Bindings,
) -> Result<(Objects, Catalog)> {
    let catalog = Catalog::load(entry, imports, &project, mode)?;
    let mut inputs = project.objects;
    let mut seen = BTreeSet::new();
    for spec in imports.iter().filter_map(|i| i.artifact.as_ref()) {
        let key = spec.key.as_str();
        if !seen.insert(key) {
            continue;
        }
        if mode == Bindings::Explicit {
            if key.starts_with("input:") {
                let (_, member) = super::named::split(key)?;
                if let Some(member) = member {
                    selector(member, key)?;
                }
            } else if External::parse(key)?.is_none() {
                continue;
            }
            let mut optional = key.starts_with("input:");
            for spec in imports
                .iter()
                .filter_map(|i| i.artifact.as_ref())
                .filter(|s| s.key == key)
            {
                optional &= spec.optional();
                if let Some(obj) = inputs.get(&spec.local).cloned() {
                    ensure!(
                        inputs.get(key).is_none_or(|v| *v == obj),
                        "conflicting overrides for `{key}`"
                    );
                    inputs.insert(key.into(), obj);
                }
            }
            ensure!(
                optional || inputs.contains_key(key),
                "missing explicit input `{key}`"
            );
            continue;
        }
        if catalog.absent.contains_key(key) {
            // Discovery must check the new shape, not a formerly present pin.
            inputs.remove(key);
            continue;
        }
        let Some(source) = catalog
            .source(key)
            .with_context(|| format!("input `{}`", spec.local))?
        else {
            continue;
        };
        let expected = source.object(key.split('^').next().unwrap().into());
        if mode == Bindings::Discover {
            inputs.insert(key.into(), expected);
            continue;
        }
        if let Some(pin) = inputs.get(key) {
            ensure!(
                match &source {
                    External::Literal(_) => pin == &expected,
                    External::Git { .. } | External::Nix { .. } =>
                        pin.store_input() == expected.store_input()
                            && !matches!(pin, Object::Output { drv, .. } if drv.contains('^')),
                },
                "pin does not match `{key}`; run `naktam lock --update`"
            );
        } else {
            ensure!(
                mode == Bindings::Symbolic || matches!(source, External::Literal(_)),
                "unresolved external input `{key}`; run `naktam lock` for this entry"
            );
            inputs.insert(key.into(), expected);
        }
    }
    Ok((inputs, catalog))
}
