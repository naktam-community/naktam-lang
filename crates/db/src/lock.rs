//! Project input pins. Reading the lock never consults Nix or the store.
use anyhow::{Context, Result, ensure};
use std::{collections::BTreeMap, fs, io::ErrorKind, path::Path};

pub const FILE: &str = "naktam.lock";
const HEADER: &str = "# naktam.lock v1";

fn validate(key: &str, drv: &str) -> Result<()> {
    ensure!(
        !key.is_empty() && !key.starts_with('-') && !key.contains(['=', '\r', '\n']),
        "invalid input name {key:?}"
    );
    ensure!(
        drv.strip_prefix("/nix/store/").is_some_and(|name| {
            name.ends_with(".drv")
                && name
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b"+-._?=".contains(&c))
        }),
        "expected {key}=/nix/store/….drv"
    );
    Ok(())
}

pub fn encode(inputs: &BTreeMap<String, String>) -> Result<String> {
    let mut text = format!("{HEADER}\n");
    for (key, drv) in inputs {
        validate(key, drv)?;
        text.push_str(&format!("{key}={drv}\n"));
    }
    Ok(text)
}

fn parse(text: &str) -> Result<BTreeMap<String, String>> {
    let mut lines = text.lines();
    ensure!(lines.next() == Some(HEADER), "expected {HEADER}");
    let mut inputs = BTreeMap::new();
    for (i, line) in lines.enumerate() {
        let (key, drv) = line
            .split_once('=')
            .with_context(|| format!("line {}: expected KEY=DRV", i + 2))?;
        validate(key, drv)?;
        ensure!(
            inputs.insert(key.into(), drv.into()).is_none(),
            "duplicate input {key}"
        );
    }
    Ok(inputs)
}

/// Only the entry file's directory supplies inputs. Never search parents or
/// accidentally use a lock from the caller's working directory.
pub fn read(entry: &Path) -> Result<BTreeMap<String, String>> {
    let path = entry.with_file_name(FILE);
    match fs::read_to_string(&path) {
        Ok(text) => parse(&text).with_context(|| format!("invalid {}", path.display())),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(BTreeMap::new()),
        Err(err) => Err(err).with_context(|| format!("cannot read {}", path.display())),
    }
}
