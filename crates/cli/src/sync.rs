use super::publication::fetch;
use anyhow::{Context, Result, ensure};
use naktam_db::{Libraries, packages};
use std::{fs, io::Write, path::Path};

pub fn run(args: impl Iterator<Item = String>) -> Result<()> {
    let (mut locked, mut offline, mut entry) = (false, false, None);
    for arg in args {
        match arg.as_str() {
            "--locked" if !locked => locked = true,
            "--offline" if !offline => offline = true,
            _ if !arg.starts_with('-') && entry.is_none() => entry = Some(arg),
            _ => anyhow::bail!(
                "usage: naktam sync [DIR] or naktam sync [--locked] [--offline] [FILE]"
            ),
        }
    }
    if !locked && !offline {
        return package(std::iter::once("resolve".to_owned()).chain(entry));
    }
    let mut db = naktam_db::DiskProject::default();
    let super::Loaded {
        bundle,
        inputs,
        catalog,
        ..
    } = super::load(
        &mut db,
        entry.unwrap_or_else(|| ".".into()),
        Libraries::default(),
        None,
        super::LoadOptions {
            snapshot: super::snapshot::Mode::Off,
            workspace: None,
            verification: Default::default(),
            mode: super::Bindings::Locked,
            fetch: (!offline).then_some(fetch),
        },
    )?;
    super::acquire::restore(bundle, &catalog, &inputs, offline)
}

pub fn package(mut args: impl Iterator<Item = String>) -> Result<()> {
    let action = args.next().unwrap_or_else(|| "resolve".into());
    if action == "publish" {
        return publish(args);
    }
    if action == "check" {
        return check(args);
    }
    if action == "pin" {
        return pin(args);
    }
    if matches!(action.as_str(), "add" | "remove") {
        return edit(&action, args);
    }
    const CHECKOUT: &str = "usage: naktam package checkout ENTRY DIR";
    const WHY: &str = "usage: naktam package why ROUTE [DIR] [--json] [--workspace FILE]";
    let (mut positional, mut json) = (Vec::new(), false);
    let (mut workspace, mut right_workspace) = (None, None);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--workspace" if matches!(action.as_str(), "graph" | "why") => {
                super::workspace_arg(&mut workspace, args.next())?
            }
            "--left-workspace" if action == "diff" => {
                super::workspace_arg(&mut workspace, args.next())?
            }
            "--right-workspace" if action == "diff" => {
                super::workspace_arg(&mut right_workspace, args.next())?
            }
            "--json" if matches!(action.as_str(), "graph" | "why" | "diff") && !json => json = true,
            _ if !arg.starts_with('-') => positional.push(arg),
            _ if action == "checkout" => anyhow::bail!(CHECKOUT),
            _ if action == "why" => anyhow::bail!(WHY),
            _ => anyhow::bail!(
                "usage: naktam package init|resolve|update|restore [DIR], package graph [DIR] [--json] [--workspace FILE] or package diff LEFT RIGHT [--json]"
            ),
        }
    }
    let read = |dir: &str, workspace: Option<String>| {
        let root = packages::discover(Path::new(dir))?.context("no naktam.toml found")?;
        package_graph(&root, workspace)
    };
    if action == "checkout" {
        let [entry, dest] = positional.as_slice() else {
            anyhow::bail!(CHECKOUT);
        };
        return super::publication::checkout(Path::new(entry), Path::new(dest));
    }
    if action == "why" {
        let (route, dir) = match positional.as_slice() {
            [route] => (route, "."),
            [route, dir] => (route, dir.as_str()),
            _ => anyhow::bail!(WHY),
        };
        return print_report(&read(dir, workspace)?.why(route)?, json);
    }
    if action == "diff" {
        let [left, right] = positional.as_slice() else {
            anyhow::bail!("usage: naktam package diff LEFT RIGHT [--json]");
        };
        let a = read(left, workspace).with_context(|| format!("left package: {left}"))?;
        let b = read(right, right_workspace).with_context(|| format!("right package: {right}"))?;
        return print_report(&a.diff(&b), json);
    }
    ensure!(
        positional.len() <= 1,
        "usage: naktam package {action} [DIR]"
    );
    let dir = Path::new(positional.first().map_or(".", String::as_str));
    match action.as_str() {
        "init" => init(dir),
        "resolve" | "update" | "restore" => {
            let root = packages::discover(dir)?.context("no naktam.toml found")?;
            let mut libraries = Libraries::default();
            if action == "restore" {
                return packages::restore(&root, &mut libraries, fetch);
            }
            let roots = packages::resolve(&root, &mut libraries, Some(fetch))?;
            for (name, path) in roots {
                println!("{name}={}", path.display());
            }
            Ok(())
        }
        "graph" => {
            let root = packages::discover(dir)?.context("no naktam.toml found")?;
            if json {
                let graph = package_graph(&root, workspace)?;
                println!("{}", serde_json::to_string_pretty(&graph)?);
                return Ok(());
            }
            let (libraries, roots) = if let Some(file) = workspace {
                let local = packages::workspace(&root, Path::new(&file))?;
                (local.libraries, local.roots)
            } else {
                let mut libraries = Libraries::default();
                let roots = packages::resolve(&root, &mut libraries, None)?;
                (libraries, roots)
            };
            for (name, path) in roots {
                let digest = libraries
                    .package_digest(&name)
                    .context("missing package digest")?;
                println!("{name} {digest} {}", path.display());
            }
            Ok(())
        }
        _ => {
            anyhow::bail!(
                "unknown package command `{action}`; use init, add, pin, remove, resolve, update, publish, checkout, restore, check, graph, why or diff"
            )
        }
    }
}

fn package_graph(root: &Path, workspace: Option<String>) -> Result<packages::Graph> {
    match workspace {
        Some(file) => Ok(packages::workspace(root, Path::new(&file))?.graph),
        None => packages::graph(root),
    }
}

fn print_report(report: &(impl serde::Serialize + std::fmt::Display), json: bool) -> Result<()> {
    if json {
        println!("{}", serde_json::to_string_pretty(report)?);
    } else {
        print!("{report}");
    }
    Ok(())
}

fn pin(mut args: impl Iterator<Item = String>) -> Result<()> {
    const USAGE: &str = "usage: naktam package pin NAME --rev REV [NAME --rev REV ...] [--dry-run] [--check [--inputs FILE]] [--json]";
    let mut pins = std::collections::BTreeMap::new();
    let (mut alias, mut dry_run, mut json) = (None, false, false);
    let (mut check, mut inputs) = (false, None);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--dry-run" if !dry_run => dry_run = true,
            "--check" if !check => check = true,
            "--inputs" if inputs.is_none() => {
                inputs = Some(args.next().filter(|s| !s.starts_with('-')).context(USAGE)?);
            }
            "--json" if !json => json = true,
            "--rev" => {
                let name = alias.take().context(USAGE)?;
                let rev = args.next().filter(|s| !s.starts_with('-')).context(USAGE)?;
                pins.insert(name, rev);
            }
            _ if !arg.starts_with('-') && alias.is_none() => {
                ensure!(!pins.contains_key(&arg), "duplicate pin `{arg}`");
                alias = Some(arg);
            }
            _ => anyhow::bail!(USAGE),
        }
    }
    ensure!(alias.is_none() && !pins.is_empty(), USAGE);
    ensure!(check || inputs.is_none(), USAGE);
    let root = packages::discover(Path::new("."))?.context("no naktam.toml found")?;
    let pin = packages::prepare_pin(&root, &pins, fetch)?;
    if check
        && let Err(error) = read_inputs(inputs)
            .and_then(|pins| check_resolved(&root, &pin.libraries, false, pins.as_ref()))
    {
        // A complete graph diff is useful even when the consumer rejects it.
        print_report(&pin.diff, json)?;
        let candidate = pins
            .iter()
            .map(|(name, rev)| format!("`{name}` at {rev}"))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(error).context(format!("checking candidate {candidate}; pin not applied"));
    }
    let diff = if dry_run { pin.diff } else { pin.apply()? };
    print_report(&diff, json)
}

fn edit(action: &str, mut args: impl Iterator<Item = String>) -> Result<()> {
    use packages::Change;
    let usage = if action == "add" {
        "usage: naktam package add NAME (--path DIR | --git URL --rev REV)"
    } else {
        "usage: naktam package remove NAME"
    };
    let alias = args
        .next()
        .filter(|name| !name.starts_with('-'))
        .context(usage)?;
    let args = args.collect::<Vec<_>>();
    let change = match (action, args.as_slice()) {
        ("remove", []) => Change::Remove,
        ("add", [flag, path]) if flag == "--path" => Change::AddPath(Path::new(path)),
        ("add", [git, url, rev_flag, rev] | [rev_flag, rev, git, url])
            if git == "--git" && rev_flag == "--rev" =>
        {
            Change::AddGit { url, rev }
        }
        _ => anyhow::bail!(usage),
    };
    let root = packages::discover(Path::new("."))?.context("no naktam.toml found")?;
    packages::edit(&root, &alias, change, fetch)
}

fn publish(mut args: impl Iterator<Item = String>) -> Result<()> {
    const USAGE: &str = "usage: naktam package publish PLAN DIR [--inputs FILE]";
    let mut paths = Vec::new();
    let mut inputs = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--inputs" if inputs.is_none() => inputs = Some(args.next().context(USAGE)?),
            _ if !arg.starts_with('-') => paths.push(arg),
            _ => anyhow::bail!(USAGE),
        }
    }
    let [plan, dest] = paths.as_slice() else {
        anyhow::bail!(USAGE);
    };
    let inputs = read_inputs(inputs)?;
    let dest = Path::new(dest);
    ensure!(
        !dest.try_exists()? && !dest.is_symlink(),
        "{} already exists",
        dest.display()
    );
    let sources = super::publication::Sources::open()?;
    let publication = packages::publish(
        Path::new(plan),
        dest,
        super::publication::address,
        &|store, dest| sources.link(store, dest),
        |root, libraries| check_resolved(root, libraries, false, inputs.as_ref()),
    )?;
    super::publication::publish(&publication, dest)?;
    for (name, path) in publication.paths {
        println!("{name} {path}");
    }
    Ok(())
}

fn check(mut args: impl Iterator<Item = String>) -> Result<()> {
    let (mut dir, mut lib, mut inputs) = (None, false, None);
    let mut workspace = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--lib" if !lib => lib = true,
            "--workspace" => super::workspace_arg(&mut workspace, args.next())?,
            "--inputs" if inputs.is_none() => {
                inputs = Some(args.next().context("expected --inputs FILE")?)
            }
            _ if !arg.starts_with('-') && dir.is_none() => dir = Some(arg),
            _ => anyhow::bail!(
                "usage: naktam package check [DIR] [--lib] [--inputs FILE] [--workspace FILE]"
            ),
        }
    }
    let dir = Path::new(dir.as_deref().unwrap_or("."));
    let root = packages::discover(dir)?.context("no naktam.toml found")?;
    let mut libraries = Libraries::default();
    if let Some(file) = workspace {
        libraries = packages::workspace(&root, Path::new(&file))?.libraries;
    } else {
        packages::resolve(&root, &mut libraries, None)?;
    }
    check_resolved(&root, &libraries, lib, read_inputs(inputs)?.as_ref())
}

fn read_inputs(file: Option<String>) -> Result<Option<super::Objects>> {
    file.map(|file| super::lock::manifest(Path::new(&file)))
        .transpose()
}

// Read the consumer's public list and targets as usual. For workspaces and
// candidate pins, re-resolving imports here would discard the proposed graph.
fn check_resolved(
    root: &Path,
    libraries: &Libraries,
    lib: bool,
    inputs: Option<&super::Objects>,
) -> Result<()> {
    let manifest = packages::read_manifest(root)?;
    let verify = |file, text, libraries| -> Result<()> {
        super::verify_source(
            &mut naktam_db::DiskProject::default(),
            file,
            text,
            libraries,
            inputs.cloned(),
            super::LoadOptions {
                snapshot: super::snapshot::Mode::Off,
                workspace: None,
                verification: Default::default(),
                mode: super::Bindings::Symbolic,
                fetch: None,
            },
            naktam_db::Bundle::verify_with_options,
        )?;
        Ok(())
    };
    // Resolve aliases once. Queue lookup errors in place so they cannot hide
    // an earlier verification failure (public surface, named targets, main).
    enum Entry {
        Public,
        File(std::path::PathBuf, String),
    }
    let mut jobs = Vec::new();
    if lib || !manifest.package.public.is_empty() {
        jobs.push(Ok(Entry::Public));
    }
    if !lib {
        let mut checked = std::collections::BTreeSet::new();
        for name in manifest.targets.keys() {
            match manifest.target(root, name) {
                Ok(path) if checked.insert(path.clone()) => {
                    jobs.push(Ok(Entry::File(path, format!("checking target `{name}`"))));
                }
                Ok(_) => (),
                Err(e) => {
                    jobs.push(Err(e));
                    break;
                }
            }
        }
        if !manifest.targets.contains_key("default") {
            let path = root.join("main.nk");
            match path.try_exists() {
                Ok(true) if !checked.contains(&path) => {
                    jobs.push(Ok(Entry::File(path, "checking main.nk".into())))
                }
                Ok(_) => (),
                Err(e) => jobs.push(Err(e.into())),
            }
        }
    }
    ensure!(
        !jobs.is_empty(),
        "no public modules, targets or main.nk to check"
    );
    naktam_core::parallel::map(jobs, |job| match job? {
        Entry::Public => {
            let mut consumer = libraries.clone();
            let (file, text) = manifest.public_entry(root, &mut consumer)?;
            verify(file, text, consumer).context("checking public modules")
        }
        Entry::File(path, label) => {
            let check = || {
                let file = path.to_str().context("target path must be UTF-8")?;
                let text =
                    fs::read_to_string(&path).with_context(|| format!("cannot read {file}"))?;
                verify(file.to_owned(), text, libraries.clone())
            };
            check().context(label)
        }
    })
    .into_iter()
    .collect()
}

fn init(dir: &Path) -> Result<()> {
    let root = if dir.exists() {
        dir.canonicalize()?
    } else {
        fs::create_dir_all(dir)?;
        dir.canonicalize()?
    };
    let manifest = root.join(packages::MANIFEST_FILE);
    ensure!(!manifest.exists(), "{} already exists", manifest.display());
    let name = root
        .file_name()
        .and_then(|s| s.to_str())
        .context("package directory must have a UTF-8 name")?
        .replace('-', "_");
    naktam_db::Libraries::validate_name(&name)?;
    fs::create_dir_all(root.join("src"))?;
    let entry = root.join("src/Main.nk");
    if !entry.try_exists()? {
        fs::File::create_new(entry)?.write_all(b"main = store (pure \"Hello, world!\")\n")?;
    }
    fs::write(
        manifest,
        format!(
            "[package]\nname = {name:?}\nsource = \"src\"\npublic = []\n\n[targets]\ndefault = \"Main.nk\"\n"
        ),
    )?;
    println!("initialized package `{name}`");
    Ok(())
}
