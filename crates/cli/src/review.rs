use super::{explain, library, load, snapshot};
use anyhow::{Context, Result, bail, ensure};
use naktam_db::{Libraries, lock};
use naktam_nix::review::{Construction, analyze, diff, diff_all};

#[derive(Clone, Copy, PartialEq)]
enum Resolutions {
    Off,
    Entry,
    All,
}

#[derive(serde::Serialize)]
struct Report<'a> {
    #[serde(flatten)]
    construction: naktam_nix::review::Report,
    #[serde(skip_serializing_if = "Option::is_none")]
    resolutions: Option<explain::Changes<'a>>,
}

#[derive(Default)]
struct Project {
    libraries: Libraries,
    manifests: Vec<String>,
    workspace: Option<String>,
    snapshot: snapshot::Mode,
}
impl Project {
    fn read(self, path: &str, mode: Resolutions) -> Result<(Construction, explain::Report)> {
        let inputs = super::read_manifests(&self.manifests)?;
        let mut db = naktam_db::DiskProject::default();
        let super::Loaded {
            inputs,
            verified,
            bundle,
            libraries,
            ..
        } = load(
            &mut db,
            path.to_owned(),
            self.libraries,
            inputs,
            super::LoadOptions {
                snapshot: self.snapshot,
                workspace: self.workspace,
                verification: naktam_verify::VerifyOptions {
                    explain: mode != Resolutions::Off,
                    verbose: false,
                },
                mode: lock::external::Bindings::Symbolic,
                fetch: None,
            },
        )?;
        let graph = analyze(&verified, &inputs)?;
        let choices = match mode {
            Resolutions::Off => explain::Report::default(),
            _ => explain::Report::collect(
                bundle,
                libraries,
                verified.resolutions,
                mode == Resolutions::All,
            )?,
        };
        Ok((graph, choices))
    }
}

pub(super) fn run(cmd: &str, mut args: impl Iterator<Item = String>) -> Result<()> {
    let mut projects = [Project::default(), Project::default()];
    let mut paths = vec![];
    let mut json = false;
    let mut all = false;
    let mut resolutions = false;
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
            "--resolutions" if cmd == "diff" => {
                ensure!(!resolutions, "duplicate --resolutions");
                resolutions = true;
                continue;
            }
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
                project.manifests.push(value.clone());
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
        let (graph, _) = a.read(file, Resolutions::Off)?;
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
        let (graph, _) = a.read(file, Resolutions::Off)?;
        let report = graph.why(export, dependency, all)?;
        if json {
            println!("{}", serde_json::to_string_pretty(&report)?);
        } else {
            print!("{report}");
        }
        return Ok(());
    }
    let [left, right] = paths.as_slice() else {
        bail!("usage: naktam diff LEFT RIGHT [--resolutions] [--all] [--json]");
    };
    let mode = if !resolutions {
        Resolutions::Off
    } else if all {
        Resolutions::All
    } else {
        Resolutions::Entry
    };
    // Each side owns its database and returns only the finished analysis.
    let mut sides = naktam_core::parallel::map(vec![(a, left), (b, right)], |(project, path)| {
        project.read(path, mode)
    })
    .into_iter();
    let (a, left_choices) = sides
        .next()
        .unwrap()
        .with_context(|| format!("left project: {left}"))?;
    let (b, right_choices) = sides
        .next()
        .unwrap()
        .with_context(|| format!("right project: {right}"))?;
    let report = Report {
        construction: if all { diff_all(&a, &b) } else { diff(&a, &b) },
        resolutions: resolutions.then(|| left_choices.compare(&right_choices)),
    };
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        if let Some(changes) = report.resolutions {
            print!("{changes}");
        }
        print!("{}", report.construction);
    }
    Ok(())
}
