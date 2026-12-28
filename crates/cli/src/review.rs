use super::{library, load, snapshot};
use anyhow::{Context, Result, bail, ensure};
use naktam_db::{Libraries, lock};
use naktam_nix::review::{Construction, analyze, diff, diff_all};
use std::path::Path;

#[derive(Default)]
struct Project {
    libraries: Libraries,
    manifest: Option<String>,
    workspace: Option<String>,
    snapshot: snapshot::Mode,
}
impl Project {
    fn read(self, path: &str) -> Result<Construction> {
        let inputs = self
            .manifest
            .as_ref()
            .map(|p| lock::manifest(Path::new(p)))
            .transpose()?;
        let mut db = naktam_db::Database::default();
        let super::Loaded {
            inputs, verified, ..
        } = load(
            &mut db,
            path.to_owned(),
            self.libraries,
            inputs,
            super::LoadOptions {
                snapshot: self.snapshot,
                workspace: self.workspace,
                verbose: false,
                mode: lock::external::Bindings::Symbolic,
                fetch: None,
            },
        )?;
        analyze(&verified, &inputs)
    }
}

pub(super) fn run(cmd: &str, mut args: impl Iterator<Item = String>) -> Result<()> {
    let mut projects = [Project::default(), Project::default()];
    let mut paths = vec![];
    let mut json = false;
    let mut all = false;
    let mut dependents = None;
    while let Some(arg) = args.next() {
        let (flag, path) = arg
            .split_once('=')
            .map_or((arg.as_str(), None), |(f, p)| (f, Some(p)));
        let frozen = match flag {
            "--frozen" if cmd == "why" => &mut projects[..1],
            "--frozen" => &mut projects[..],
            "--left-frozen" if cmd == "diff" => &mut projects[..1],
            "--right-frozen" if cmd == "diff" => &mut projects[1..],
            _ => &mut projects[..0],
        };
        if !frozen.is_empty() {
            for project in frozen {
                project.snapshot.set_frozen(path)?;
            }
            continue;
        }
        let sides = match arg.as_str() {
            "--dependents" if cmd == "why" => {
                ensure!(dependents.is_none(), "duplicate --dependents");
                dependents = Some(args.next().context("expected --dependents DEP")?);
                continue;
            }
            "--all" => {
                ensure!(!all, "duplicate --all");
                all = true;
                continue;
            }
            "--json" => {
                ensure!(!json, "duplicate --json");
                json = true;
                continue;
            }
            "--inputs" | "--library" | "--workspace" if cmd == "why" => &mut projects[..1],
            "--inputs" | "--library" => &mut projects[..],
            "--left-inputs" | "--left-library" | "--left-workspace" if cmd == "diff" => {
                &mut projects[..1]
            }
            "--right-inputs" | "--right-library" | "--right-workspace" if cmd == "diff" => {
                &mut projects[1..]
            }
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
            if arg.ends_with("-workspace") {
                super::workspace_arg(&mut project.workspace, Some(value.clone()))?;
            } else if arg.ends_with("-inputs") {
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
    if let Some(dependency) = dependents {
        let [file] = paths.as_slice() else {
            bail!("usage: naktam why FILE --dependents DEP [--json]")
        };
        ensure!(!all, "--all is only for paths, not --dependents");
        let graph = a.read(file)?;
        let report = graph.dependents(&dependency)?;
        if json {
            println!("{}", serde_json::to_string_pretty(&report)?);
        } else {
            print!("{report}");
        }
        return Ok(());
    }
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
        bail!("usage: naktam diff LEFT RIGHT [--all] [--json]");
    };
    let a = a
        .read(left)
        .with_context(|| format!("left project: {left}"))?;
    let b = b
        .read(right)
        .with_context(|| format!("right project: {right}"))?;
    let report = if all { diff_all(&a, &b) } else { diff(&a, &b) };
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        print!("{report}");
    }
    Ok(())
}
