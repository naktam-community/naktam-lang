use anyhow::{Context, Result, bail, ensure};
use naktam_db::lock::{
    self, Object, Objects,
    external::{self, Bindings},
};
use std::{collections::BTreeMap, io::Write, path::Path};

mod acquire;
mod explain;
mod export;
mod inputs;
mod publication;
mod review;
mod snapshot;
mod source;
mod sync;

const HELP: &str = "Usage: naktam COMMAND ...
  build [FILE] [KEY=OBJECT ...] [--output NAME]
                                        Build an export (default: default) and link its result
  native [FILE] --output PATH          Extract the default Linux x86-64 ELF and print its argv as JSON
  lock [FILE] [--update] [--timings]    Pin external imports beside FILE; --update refreshes flakes
  lock KEY=OBJECT ...                   Validate and replace naktam.lock in this directory
  inputs [NAME[.PATH]] [--search TEXT] [--json] [--entry FILE]
                                        List providers or known members offline
  inputs NAME[.PATH] --refresh          Discover flake names and refresh the local cache
  package init|resolve|update [DIR]      Initialize or resolve a naktam.toml package
  package add NAME --path DIR           Add a local source dependency and resolve
  package add NAME --git URL --rev REV  Add a pinned Git source dependency and resolve
  package pin NAME --rev REV [NAME --rev REV ...] [--dry-run] [--check [--inputs FILE]] [--json]
                                        Preview or apply Git pins together; optionally check the consumer first
  package remove NAME                   Remove a direct dependency and resolve
  package publish PLAN DIR [--inputs FILE]
                                        Publish checked source closures as Nix store links in DIR
  package checkout ENTRY DIR            Copy the editable root and link its dependencies from Nix
  package restore [DIR]                 Restore missing locked sources without loading a target
  package check [DIR] [--lib] [--inputs FILE] [--workspace FILE]
                                        Check public modules and, unless --lib, targets offline
  package graph [DIR] [--json] [--workspace FILE]
                                        Inspect packages or their dependency edges offline
  package why ROUTE [DIR] [--json] [--workspace FILE]
                                        Trace all declared routes to one source package instance
  package diff LEFT RIGHT [--json] [--left-workspace FILE] [--right-workspace FILE]
                                        Compare source dependencies and sharing offline
  sync [DIR]                            Resolve a package (alias for package resolve)
  sync --locked [FILE]                  Restore missing inputs without changing locks
  sync --offline [FILE]                 Check locked inputs locally without fetching
  freeze [FILE] [--output PATH]         Check and snapshot sources and bindings (naktam.sources)
  check|eval|types [FILE] [KEY ...]     Verify, evaluate or show inferred types
  check --reduced [FILE] [KEY ...]      Require reduced replay (the default)
  check --verbose [FILE] [KEY ...]      Show full diagnostics and expanded types
  check --timings [FILE] [KEY ...]      Print phase and declaration times as JSON on stderr
  check --batch [--reduced] FILE ...    Share elaboration; one JSON result per file on stdout
  check --cache [FILE]                  Reuse local compiled proposals; still replay every header
  explain [FILE] [KEY ...] [--json] [--all]
                                        Show dictionary choices and prerequisites (--all includes imports)
  graph|inspect [FILE] [KEY ...]       Print JSON graph or readable dependencies
  why FILE EXPORT DEP [--all] [--json] Explain a dependency on an export, input:KEY or node:N
  why FILE --dependents DEP [--json]   List direct and transitive dependent exports
  diff LEFT RIGHT [--all] [--json]     Compare checked constructions (FILE or DIR)
    --all                              Show all known edits, not just one cause per export
    --resolutions                      Compare dictionary choices too (--all includes imports)
    --left-inputs/--right-inputs FILE   Override one side's naktam.lock
    --left-frozen[=FILE]/--right-frozen[=FILE]   Verify one side's source snapshot
    --left-library/--right-library NAME=DIR
                                        Map imports on one side only
  emit [FILE] [KEY ...]                 Print a Nix wrapper for the graph
  export nix [FILE] --output FILE [--check]
                                        Export a pure Nix function and its builders
  export flake [FILE] --output DIR [--check] [--system SYSTEM] [--main-program KEY=CMD]...
                                        Export a packages-only flake (default x86_64-linux)
  add [FILE] [KEY=OBJECT ...] [--output NAME]
                                        Register and print objects as JSON
  std [Std.MODULE]                      List or print bundled modules

FILE can be a path, a directory, or Package:target in the current package.
The default entry is the package's default target or main.nk.
Explicit inputs replace the file's sibling naktam.lock.
--library NAME=DIR maps NAME/ imports to a local source directory as a development override.
--workspace FILE substitutes local packages for Git instances in check, explain, eval, types, graph,
inspect and why. Use --left-workspace or --right-workspace with diff.
--frozen[=FILE] checks a project against its sibling naktam.sources or an explicit file.
--inputs FILE reads an explicit manifest instead. Repeat for disjoint bindings on
entry commands (including diff and why). add --manifest FILE writes one.
OBJECT: drv:/nix/store/….drv, drv:/nix/store/….drv^NAME or store:/nix/store/…
Typed imports also accept input:NAME[#MEMBER[^OUTPUT]] from naktam.toml,
nix:FLAKE#ATTR[^OUTPUT] and git:URL#COMMIT/NAME.
Import a namespace with tools = \"input:NAME[#PREFIX][^OUTPUT]\" and use tools.editor.
Imported modules may request input: keys from the entry package's providers and lock.
Only lock, sync --locked and inputs --refresh evaluate flakes.
Recursive selectors use drv:/nix/store/….drv^out^NAME (manifest v3).
For deferred exports, add registers a manifest target unless --output is given.
Bare .drv paths are also accepted. Names alone denote symbolic Drv inputs.";

// An explicit empty manifest differs from no override. Compose object bindings,
// never provider discovery or the implicit sibling lock. No last-writer wins.
fn read_manifests(paths: &[String]) -> Result<Option<Objects>> {
    let Some((first, rest)) = paths.split_first() else {
        return Ok(None);
    };
    let mut objects = lock::manifest(Path::new(first))?;
    for path in rest {
        for (key, object) in lock::manifest(Path::new(path))? {
            ensure!(
                !objects.contains_key(&key),
                "duplicate input `{key}` in {path} and an earlier manifest"
            );
            objects.insert(key, object);
        }
    }
    Ok(Some(objects))
}

fn write_manifest(path: &Path, text: &str) -> Result<()> {
    let mut tmp = tempfile::NamedTempFile::new_in(path.parent().unwrap_or(Path::new(".")))?;
    tmp.write_all(text.as_bytes())?;
    tmp.persist(path)
        .with_context(|| format!("cannot replace {}", path.display()))?;
    Ok(())
}

fn library(libraries: &mut naktam_db::Libraries, arg: Option<String>) -> Result<()> {
    let (name, dir) = arg
        .as_deref()
        .and_then(|s| s.split_once('='))
        .filter(|(_, dir)| !dir.is_empty())
        .context("expected --library NAME=DIR")?;
    libraries.add(name, Path::new(dir))
}

fn workspace_arg(workspace: &mut Option<String>, arg: Option<String>) -> Result<()> {
    ensure!(workspace.is_none(), "duplicate --workspace");
    *workspace = Some(
        arg.filter(|s| !s.starts_with('-') && !s.is_empty())
            .context("expected --workspace FILE")?,
    );
    Ok(())
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let cmd = args.next().unwrap_or_default();
    if matches!(cmd.as_str(), "" | "-h" | "--help" | "help") {
        println!("{HELP}");
        return Ok(());
    }
    if matches!(cmd.as_str(), "diff" | "why") {
        return review::run(&cmd, args);
    }
    if cmd == "sync" {
        return sync::run(args);
    }
    if cmd == "package" {
        return sync::package(args);
    }
    if cmd == "inputs" {
        return inputs::run(args);
    }
    if cmd == "export" {
        return export::run(args);
    }
    if cmd == "std" {
        if let Some(name) = args.next() {
            ensure!(args.next().is_none(), "usage: naktam std [Std.MODULE]");
            let module = naktam_db::standard_module(&name)
                .with_context(|| format!("unknown standard module `{name}`"))?;
            print!("{}", module.source);
        } else {
            for module in naktam_db::STANDARD_LIBRARY {
                println!("{}", module.name);
            }
        }
        return Ok(());
    }
    let mut args = args.peekable();
    let mut verbose = false;
    let mut batch = false;
    let mut cache = false;
    let mut reduced = false;
    let mut json = false;
    let mut all = false;
    let mut set_flag = |flag: &str| -> Result<()> {
        let seen = match flag {
            "--verbose" => &mut verbose,
            "--reduced" => &mut reduced,
            "--json" => &mut json,
            "--all" => &mut all,
            _ => bail!("unknown flag {flag}"),
        };
        ensure!(!*seen, "duplicate {flag}");
        *seen = true;
        Ok(())
    };
    let mut libraries = naktam_db::Libraries::default();
    let mut snapshot = snapshot::Mode::Off;
    let mut update = false;
    let mut timings = false;
    let mut workspace = None;
    while let Some(flag) = args.next_if(|a| {
        a == "--library"
            || a == "--workspace"
            || (cmd == "lock" && matches!(a.as_str(), "--update" | "--timings"))
            || a == "--frozen"
            || a.starts_with("--frozen=")
            || (cmd == "check"
                && matches!(
                    a.as_str(),
                    "--reduced" | "--verbose" | "--timings" | "--batch" | "--cache"
                ))
            || (cmd == "explain" && matches!(a.as_str(), "--json" | "--all"))
    }) {
        if flag == "--cache" {
            ensure!(!cache, "duplicate --cache");
            cache = true;
        } else if flag == "--batch" {
            ensure!(!batch, "duplicate --batch");
            batch = true;
        } else if flag == "--timings" {
            ensure!(!timings, "duplicate --timings");
            timings = true;
        } else if flag == "--update" {
            ensure!(!update, "duplicate --update");
            update = true;
        } else if flag == "--library" {
            library(&mut libraries, args.next())?;
        } else if flag == "--workspace" {
            workspace_arg(&mut workspace, args.next())?;
        } else if flag == "--frozen" || flag.starts_with("--frozen=") {
            snapshot.set_frozen(flag.strip_prefix("--frozen="))?;
        } else {
            set_flag(&flag)?;
        }
    }
    if batch {
        ensure!(
            matches!(snapshot, snapshot::Mode::Off),
            "--batch cannot use --frozen"
        );
        return check_batch(
            args.collect(),
            libraries,
            workspace,
            verbose,
            timings,
            cache,
        );
    }
    let file = match cmd.as_str() {
        "lock" | "native" | "build" | "check" | "eval" | "types" | "graph" | "inspect" | "emit"
        | "add" | "freeze" | "explain" => {
            args.next_if(|a| !a.starts_with("--") && !a.contains('='))
        }
        _ => bail!("unknown command `{cmd}`\n{HELP}"),
    };
    let mut inputs = Objects::new();
    let mut output = None;
    let mut manifest = None;
    let mut sources = Vec::new();
    while let Some(input) = args.next() {
        if cmd == "explain" && matches!(input.as_str(), "--json" | "--all") {
            set_flag(&input)?;
            continue;
        }
        if matches!(cmd.as_str(), "lock" | "check") && input == "--timings" {
            ensure!(!timings, "duplicate --timings");
            timings = true;
            continue;
        }
        if cmd == "lock" && input == "--update" {
            ensure!(!update, "duplicate --update");
            update = true;
            continue;
        }
        if input == "--frozen" || input.starts_with("--frozen=") {
            snapshot.set_frozen(input.strip_prefix("--frozen="))?;
            continue;
        }
        if input == "--library" {
            library(&mut libraries, args.next())?;
            continue;
        }
        if input == "--workspace" {
            workspace_arg(&mut workspace, args.next())?;
            continue;
        }
        if matches!(cmd.as_str(), "build" | "native" | "add" | "freeze") && input == "--output" {
            ensure!(output.is_none(), "duplicate --output");
            output = Some(args.next().context("expected --output NAME")?);
            continue;
        }
        if input == "--inputs" {
            ensure!(cmd != "lock" || sources.is_empty(), "duplicate --inputs");
            sources.push(args.next().context("expected --inputs FILE")?);
            continue;
        }
        if cmd == "add" && input == "--manifest" {
            ensure!(manifest.is_none(), "duplicate --manifest");
            manifest = Some(args.next().context("expected --manifest FILE")?);
            continue;
        }
        let (k, path) = input.split_once('=').unwrap_or((&input, ""));
        ensure!(
            !k.is_empty() && !k.starts_with('-'),
            "invalid input: {input}"
        );
        if cmd == "emit" {
            ensure!(
                !input.contains('='),
                "emit takes input names, not paths: use `{k}`"
            );
        }
        let object = if path.contains(':') {
            lock::binding(path)?
        } else {
            Object::Drv(path.into())
        };
        ensure!(
            inputs.insert(k.to_owned(), object).is_none(),
            "duplicate input {k}"
        )
    }
    ensure!(
        workspace.is_none()
            || matches!(
                cmd.as_str(),
                "check" | "eval" | "types" | "graph" | "inspect" | "explain"
            ),
        "{cmd} cannot use --workspace"
    );
    if matches!(cmd.as_str(), "freeze" | "lock") {
        ensure!(
            matches!(snapshot, snapshot::Mode::Off),
            "{cmd} cannot use --frozen"
        );
    }
    if cmd == "freeze" {
        snapshot = snapshot::Mode::Write(output.take().map(Into::into));
    }
    let explicit = if inputs.is_empty() {
        read_manifests(&sources)?
    } else {
        ensure!(
            sources.is_empty(),
            "--inputs replaces all explicit bindings"
        );
        Some(inputs)
    };
    if cmd == "lock"
        && let Some(inputs) = &explicit
    {
        ensure!(
            file.is_none() && !update && !timings && libraries.is_empty(),
            "cannot mix lock discovery and explicit bindings"
        );
        ensure!(!inputs.is_empty(), "usage: naktam lock KEY=OBJECT ...");
        let text = lock::encode(inputs)?;
        naktam_nix::validate_inputs(inputs).context("cannot pin inputs")?;
        return write_manifest(Path::new(lock::FILE), &text);
    }
    let file = file.unwrap_or_else(|| ".".into());
    let mut db = naktam_db::Database::default();
    let options = LoadOptions {
        snapshot,
        verification: naktam_verify::VerifyOptions {
            verbose,
            explain: cmd == "explain",
        },
        workspace,
        fetch: None,
        mode: match cmd.as_str() {
            "lock" => Bindings::Discover,
            "build" | "add" => Bindings::Locked,
            _ => Bindings::Symbolic,
        },
    };
    if cmd == "check" {
        let run = || {
            let mut session = cache
                .then(naktam_verify::CheckSession::persistent)
                .transpose()?;
            load_in(
                &mut db,
                file,
                libraries,
                explicit,
                options,
                |bundle, options| bundle.check_using(options, session.as_mut()),
            )
            .map(drop)
        };
        return if timings { timed_check(run) } else { run() };
    }
    let Loaded {
        bundle,
        libraries,
        inputs,
        verified,
        catalog,
    } = load(&mut db, file, libraries, explicit, options)?;
    match &*cmd {
        "lock" => return acquire::lock(bundle, &catalog, update, timings),
        "freeze" => {}
        "explain" => {
            explain::Report::collect(bundle, libraries, verified.resolutions, all)?.show(json)?
        }
        "types" => {
            for (name, ty) in &verified.types {
                println!("{name} : {ty}")
            }
        }
        "native" => {
            #[cfg(unix)]
            use std::os::unix::fs::PermissionsExt;
            let dest = Path::new(output.as_deref().context("native requires --output PATH")?);
            let (image, args) = naktam_eval::executable(&verified)?;
            let mut tmp = tempfile::NamedTempFile::new_in(dest.parent().unwrap_or(Path::new(".")))?;
            tmp.write_all(&image)?;
            #[cfg(unix)]
            tmp.as_file()
                .set_permissions(std::fs::Permissions::from_mode(0o755))?;
            tmp.persist(dest)?;
            println!("{}", serde_json::to_string(&args)?);
        }
        "eval" => println!("{}", naktam_eval::evaluate(&verified)?),
        "emit" => print!("{}", naktam_nix::emit(&verified)?),
        "build" => naktam_nix::build(&verified, inputs, output.as_deref().unwrap_or("default"))?,
        "inspect" => {
            let report = naktam_nix::inspect(&verified)?;
            let mut bindings = bundle.entry_bindings(&verified);
            if let Some(location) = bindings.remove("main") {
                println!("main ({location})");
            }
            for (name, location) in bindings {
                println!("  uses {name} ({location})");
            }
            print!("{report}");
        }
        "graph" => {
            let mut graph = naktam_nix::lower(&verified)?;
            graph.bindings = bundle.entry_bindings(&verified);
            println!("{}", serde_json::to_string_pretty(&graph)?);
        }
        "add" => {
            let objects = match output {
                Some(name) => naktam_nix::register_selected(&verified, inputs, &name)?,
                None => naktam_nix::register(&verified, inputs)?,
            };
            if let Some(path) = manifest {
                write_manifest(Path::new(&path), &lock::encode(&objects)?)?;
            }
            // Preserve bare derivation paths in the original JSON interface.
            let json: BTreeMap<_, _> = objects
                .iter()
                .map(|(key, object)| {
                    (
                        key,
                        match object {
                            Object::Drv(path) => path.clone(),
                            other => lock::format_object(other),
                        },
                    )
                })
                .collect();
            println!("{}", serde_json::to_string(&json)?);
        }
        _ => unreachable!(),
    };
    Ok(())
}

fn check_batch(
    files: Vec<String>,
    libraries: naktam_db::Libraries,
    workspace: Option<String>,
    verbose: bool,
    timings: bool,
    cache: bool,
) -> Result<()> {
    ensure!(
        !files.is_empty()
            && files
                .iter()
                .all(|f| !f.starts_with('-') && !f.contains('=')),
        "usage: check --batch [--reduced] [--library NAME=DIR] FILE ..."
    );
    let mut session = if cache {
        naktam_verify::CheckSession::persistent()?
    } else {
        Default::default()
    };
    let mut failed = 0;
    for file in files {
        let start = std::time::Instant::now();
        // Resolve manifests, source files and locks afresh. Only the linked
        // proposal can be reused, and every success goes through recheck.
        let mut run = || {
            load_in(
                &mut naktam_db::Database::default(),
                file.clone(),
                libraries.clone(),
                None,
                LoadOptions {
                    snapshot: snapshot::Mode::Off,
                    verification: naktam_verify::VerifyOptions {
                        verbose,
                        explain: false,
                    },
                    workspace: workspace.clone(),
                    mode: Bindings::Symbolic,
                    fetch: None,
                },
                |bundle, options| bundle.check_using(options, Some(&mut session)),
            )
            .map(|loaded| loaded.verified)
        };
        let result = if timings { timed_check(run) } else { run() };
        let headers = result.as_ref().ok();
        let error = result.as_ref().err().map(|e| format!("Error: {e:#}\n"));
        failed += usize::from(error.is_some());
        println!(
            "{}",
            serde_json::json!({"file":file, "error":error,
            "headers": headers, "reused":headers.map(|_|session.reused_headers()),
                "kernel_reused":headers.map(|_|session.reinstated_headers()),
            "elapsed_us":start.elapsed().as_micros()})
        );
    }
    ensure!(failed == 0, "{failed} batch checks failed");
    Ok(())
}

fn timed_check<T>(run: impl FnOnce() -> Result<T>) -> Result<T> {
    use serde_json::json;
    let start = std::time::Instant::now();
    let (result, samples) = naktam_core::timings::capture(run);
    let total_us = start.elapsed().as_micros();
    let mut phases = BTreeMap::new();
    let mut headers = Vec::new();
    for sample in samples {
        let us = sample.elapsed.as_micros();
        if let Some((kind, name)) = sample.header {
            headers.push(json!({"phase": sample.phase, "kind": kind, "name": name, "us": us}));
        } else {
            *phases.entry(sample.phase).or_insert(0u128) += us;
        }
    }
    eprintln!(
        "{}",
        json!({"version": 1, "success": result.is_ok(), "total_us": total_us,
        "phases_us": phases, "headers": headers})
    );
    result
}

struct LoadOptions {
    snapshot: snapshot::Mode,
    verification: naktam_verify::VerifyOptions,
    workspace: Option<String>,
    mode: Bindings,
    fetch: Option<naktam_db::packages::Fetch>,
}

struct Loaded<'a, T = naktam_verify::Verified> {
    bundle: &'a naktam_db::Bundle,
    libraries: &'a naktam_db::Libraries,
    inputs: Objects,
    verified: T,
    catalog: lock::named::Catalog,
}

fn load(
    db: &mut naktam_db::Database,
    file: String,
    libraries: naktam_db::Libraries,
    inputs: Option<Objects>,
    options: LoadOptions,
) -> Result<Loaded<'_>> {
    load_in(
        db,
        file,
        libraries,
        inputs,
        options,
        naktam_db::Bundle::verify_with_options,
    )
}

fn load_in<T>(
    db: &mut naktam_db::Database,
    file: String,
    mut libraries: naktam_db::Libraries,
    inputs: Option<Objects>,
    options: LoadOptions,
    verify: impl FnOnce(&naktam_db::Bundle, naktam_verify::VerifyOptions) -> Result<T>,
) -> Result<Loaded<'_, T>> {
    let entry = naktam_core::timings::phase("entry");
    let file = resolve_entry(file)?;
    let text = std::fs::read_to_string(&file).with_context(|| format!("cannot read {file}"))?;
    let path = std::path::absolute(&file)?;
    let parent = path.parent().context("missing entry directory")?;
    let root = naktam_db::packages::discover(parent)?;
    if let Some(workspace) = &options.workspace {
        ensure!(
            libraries.is_empty(),
            "cannot combine --workspace and --library"
        );
        let root = root.context("--workspace requires a package entry")?;
        libraries = naktam_db::packages::workspace(&root, Path::new(workspace))?.libraries;
    } else if let Some(root) = root {
        if let Some(fetch) = options.fetch {
            naktam_db::packages::restore(&root, &mut libraries, fetch)?;
        } else {
            naktam_db::packages::resolve(&root, &mut libraries, None)?;
        }
    }
    // A library source may also be reachable relative to the entry. Use
    // the same absolute directory key without following a symlinked leaf.
    let file = if libraries.is_empty() {
        file
    } else {
        parent
            .canonicalize()?
            .join(path.file_name().context("missing entry filename")?)
            .to_str()
            .context("entry path must be UTF-8")?
            .to_owned()
    };
    drop(entry);
    verify_source(db, file, text, libraries, inputs, options, verify)
}

// The package's in-memory consumer and ordinary files go through the same
// symbolic binding, linking, diagnostics and independent kernel replay.
fn verify_source<T>(
    db: &mut naktam_db::Database,
    file: String,
    text: String,
    libraries: naktam_db::Libraries,
    inputs: Option<Objects>,
    options: LoadOptions,
    verify: impl FnOnce(&naktam_db::Bundle, naktam_verify::VerifyOptions) -> Result<T>,
) -> Result<Loaded<'_, T>> {
    let discovery = naktam_core::timings::phase("discovery");
    let LoadOptions {
        snapshot,
        verification,
        mode,
        ..
    } = options;
    let path = Path::new(&file);
    let (project, mode) = match inputs {
        Some(objects) => (
            lock::ProjectLock {
                objects,
                ..Default::default()
            },
            Bindings::Explicit,
        ),
        None => (
            lock::read_project(path)?,
            if !matches!(snapshot, snapshot::Mode::Off) {
                Bindings::Locked
            } else {
                mode
            },
        ),
    };
    let ws = naktam_db::Workspace::with_libraries(db, libraries);
    let root = ws.put(db, file.clone(), text, vec![]);
    let requirements = ws.load(db, &file, &Default::default());
    let (inputs, catalog) = external::bind(path, &requirements, project, mode)?;
    root.update_inputs(db, &inputs);
    drop(discovery);
    let linking = naktam_core::timings::phase("link");
    let bundle = naktam_db::link(db, ws, root);
    drop(linking);
    let verified = verify(bundle, verification)?;
    let inputs = bundle
        .artifact_keys
        .iter()
        .map(|(local, key)| (local.clone(), inputs[key].clone()))
        .collect();
    snapshot.apply(bundle, ws.libraries(db), &inputs)?;
    Ok(Loaded {
        bundle,
        libraries: ws.libraries(db),
        inputs,
        verified,
        catalog,
    })
}

fn resolve_entry(file: String) -> Result<String> {
    use naktam_db::packages;
    let path = Path::new(&file);
    if path.is_dir() {
        // An explicit directory must not select a different project's target.
        let root = if path == Path::new(".") {
            packages::discover(path)?
        } else {
            path.join(packages::MANIFEST_FILE)
                .try_exists()?
                .then(|| path.to_owned())
        };
        if let Some(root) = root
            && packages::read_manifest(&root)?
                .targets
                .contains_key("default")
        {
            return Ok(packages::target(&root, "default")?.display().to_string());
        }
        return Ok(if path == Path::new(".") {
            "main.nk".into()
        } else {
            path.join("main.nk").display().to_string()
        });
    }
    if !file.contains(':') || path.is_file() {
        return Ok(file);
    }
    if let Some((name, target)) = file.split_once(':')
        && let Some(root) = packages::discover(Path::new("."))?
        && packages::read_manifest(&root)?.package.name == name
    {
        return Ok(packages::target(&root, target)?.display().to_string());
    }
    Ok(file)
}
