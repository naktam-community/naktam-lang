//! In the bundled editors, sibling repositories can be separate WASI
//! preopens. Resolve `../member` in the host layout without ever opening the
//! host parent. Only paths under an existing preopen can become guest paths.
use anyhow::{Context, Result, ensure};
use std::{
    collections::BTreeMap,
    path::{Component, Path, PathBuf},
};

pub(super) fn translate(
    roots: &BTreeMap<PathBuf, PathBuf>,
    base: &Path,
    path: &Path,
) -> Result<PathBuf> {
    let mut target = roots
        .iter()
        .find_map(|(guest, host)| {
            base.strip_prefix(guest)
                .ok()
                .map(|suffix| host.join(suffix))
        })
        .context("workspace base directory is not mounted")?;
    for component in path.components() {
        match component {
            Component::CurDir => (),
            Component::ParentDir => {
                ensure!(target.pop(), "invalid checkout path {}", path.display())
            }
            part => target.push(part),
        }
    }
    roots
        .iter()
        .find_map(|(guest, host)| {
            target
                .strip_prefix(host)
                .ok()
                .map(|suffix| guest.join(suffix))
        })
        .with_context(|| {
            format!(
                "checkout `{}` is outside the mounted folders; add it to the editor workspace",
                path.display()
            )
        })
}
