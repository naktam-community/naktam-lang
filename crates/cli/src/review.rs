use super::{library, load};
use anyhow::{Context, Result, bail, ensure};
use naktam_db::{Libraries, lock};
use naktam_nix::review::{Construction, analyze, diff};
use std::path::Path;

#[derive(Default)]
struct Project {
    libraries: Libraries,
    manifest: Option<String>,
}
impl Project {
    fn read(self, path: &str) -> Result<Construction> {
        let file = if Path::new(path).is_dir() {
            Path::new(path).join("main.nk").display().to_string()
        } else {
            path.to_owned()
        };
        let inputs = self
            .manifest
            .as_ref()
            .map(|p| lock::manifest(Path::new(p)))
            .transpose()?;
        let mut db = naktam_db::Database::default();
        let (bundle, inputs) = load(&mut db, file, self.libraries, inputs)?;
        analyze(&bundle.verify_with_diagnostics(false)?, &inputs)
    }
}

pub(super) fn run(cmd: &str, mut args: impl Iterator<Item = String>) -> Result<()> {
    let mut projects = [Project::default(), Project::default()];
    let mut paths = vec![];
    let mut json = false;
    let mut all = false;
    while let Some(arg) = args.next() {
        let sides = match arg.as_str() {
            "--all" if cmd == "why" => {
                ensure!(!all, "duplicate --all");
                all = true;
                continue;
            }
            "--json" => {
                ensure!(!json, "duplicate --json");
                json = true;
                continue;
            }
            "--inputs" | "--library" if cmd == "why" => &mut projects[..1],
            "--inputs" | "--library" => &mut projects[..],
            "--left-inputs" | "--left-library" if cmd == "diff" => &mut projects[..1],
            "--right-inputs" | "--right-library" if cmd == "diff" => &mut projects[1..],
            _ if arg.starts_with('-') => bail!("unknown {cmd} option `{arg}`"),
            _ => {
                paths.push(arg);
                continue;
            }
        };
        let value = args
            .next()
            .with_context(|| format!("expected value for {arg}"))?;
        for project in sides {
            if arg.ends_with("-inputs") {
                ensure!(
                    project.manifest.is_none(),
                    "duplicate input manifest: {arg}"
                );
                project.manifest = Some(value.clone());
            } else {
                library(&mut project.libraries, Some(value.clone()))?;
            }
        }
    }
    let [a, b] = projects;
    if cmd == "why" {
        let [file, export, dependency] = paths.as_slice() else {
            bail!("usage: naktam why FILE EXPORT DEP [--all] [--json]");
        };
        let graph = a.read(file)?;
        let report = graph.why(export, dependency, all)?;
        if json {
            println!("{}", serde_json::to_string_pretty(&report)?);
        } else {
            print!("{report}");
        }
        return Ok(());
    }
    let [left, right] = paths.as_slice() else {
        bail!("usage: naktam diff LEFT RIGHT [--json]");
    };
    let a = a
        .read(left)
        .with_context(|| format!("left project: {left}"))?;
    let b = b
        .read(right)
        .with_context(|| format!("right project: {right}"))?;
    let report = diff(&a, &b);
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        print!("{report}");
    }
    Ok(())
}
