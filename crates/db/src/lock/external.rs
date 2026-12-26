//! External source strings are manifest keys. Only the acquisition command
//! resolves flakes; checking a source needs just the shape of its selection.
use super::{Object, Objects, binding, validate};
use anyhow::{Context, Result, ensure};
use naktam_core::objects::output_name;
use std::collections::BTreeMap;

#[derive(Debug)]
pub enum External<'a> {
    Literal(Object),
    Nix {
        flake: &'a str,
        attr: &'a str,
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
        let Some(source) = key.strip_prefix("nix:") else {
            return Ok(None);
        };
        let (installable, output) = match source.split_once('^') {
            Some((base, name)) => {
                ensure!(output_name(name), "invalid output selector in `{key}`");
                (base, Some(name))
            }
            None => (source, None),
        };
        let (flake, attr) = installable.split_once('#').unwrap_or_default();
        ensure!(
            !flake.is_empty()
                && !flake.starts_with('-')
                && !attr.is_empty()
                && !attr.contains('#')
                && !source.contains(char::is_whitespace)
                && !source.contains(char::is_control),
            "expected nix:FLAKE#ATTR or nix:FLAKE#ATTR^OUTPUT, got `{key}`"
        );
        Ok(Some(Self::Nix {
            flake,
            attr,
            output,
        }))
    }

    pub fn object(&self, drv: String) -> Object {
        match self {
            Self::Literal(obj) => obj.clone(),
            Self::Nix { output: None, .. } => Object::Drv(drv),
            Self::Nix {
                output: Some(name), ..
            } => Object::Output {
                drv,
                name: (*name).into(),
            },
        }
    }
}

fn declarations(file: &naktam_syntax::File) -> Result<BTreeMap<&str, External<'_>>> {
    let mut sources = BTreeMap::new();
    for spec in file.imports.iter().filter_map(|i| i.artifact.as_ref()) {
        if let Some(source) =
            External::parse(&spec.key).with_context(|| format!("input `{}`", spec.local))?
        {
            sources.insert(spec.key.as_str(), source);
        }
    }
    Ok(sources)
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
pub fn bind(file: &naktam_syntax::File, inputs: &mut Objects, mode: Bindings) -> Result<()> {
    for (key, source) in declarations(file)? {
        if mode == Bindings::Explicit {
            for spec in file
                .imports
                .iter()
                .filter_map(|i| i.artifact.as_ref())
                .filter(|s| s.key == key)
            {
                if let Some(obj) = inputs.get(&spec.local).cloned() {
                    ensure!(
                        inputs.get(key).is_none_or(|v| *v == obj),
                        "conflicting overrides for `{key}`"
                    );
                    inputs.insert(key.into(), obj);
                }
            }
            ensure!(inputs.contains_key(key), "missing explicit input `{key}`");
            continue;
        }
        let expected = source.object(key.split('^').next().unwrap().into());
        if mode == Bindings::Discover {
            inputs.insert(key.into(), expected);
            continue;
        }
        if let Some(pin) = inputs.get(key) {
            ensure!(
                match &source {
                    External::Literal(_) => pin == &expected,
                    External::Nix { .. } =>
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
    Ok(())
}
