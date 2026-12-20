use anyhow::{Context, Result, bail, ensure};
use naktam_db::lock;
use std::{collections::BTreeMap, io::Write, path::Path};

const HELP: &str = "Usage: naktam COMMAND ...
  build [FILE] [KEY=DRV ...] [--output NAME]
                                        Build an export (default: default) and link result
  native [FILE] --output PATH          Write a Linux x86-64 ELF and print its argument list as JSON
  lock KEY=DRV ...                      Validate and replace naktam.lock in this directory
  check|eval|types [FILE] [KEY ...]     Verify, evaluate or show inferred types
  check --reduced [FILE] [KEY ...]      Require reduced replay (the default)
  graph [FILE] [KEY ...]                Print the derivation graph as JSON
  emit [FILE] [KEY ...]                 Print a Nix wrapper for the graph
  add [FILE] [KEY=DRV ...]              Register derivations and print their paths as JSON
  std [Std.MODULE]                      List or print bundled modules

Only builds with --features compat accept --compat after a command to opt into
the older replay rules. Reduced replay never retries with those rules.
FILE defaults to main.nk. Explicit inputs replace the file's sibling naktam.lock.
DRV is an existing /nix/store/*.drv with a static out output.";

fn write_lock(inputs: &BTreeMap<String, String>) -> Result<()> {
    ensure!(!inputs.is_empty(), "usage: naktam lock KEY=DRV ...");
    let text = lock::encode(inputs)?;
    naktam_nix::validate_inputs(inputs).context("cannot pin inputs")?;
    let mut tmp = tempfile::NamedTempFile::new_in(".")?;
    tmp.write_all(text.as_bytes())?;
    tmp.persist(lock::FILE)
        .context("cannot replace naktam.lock")?;
    Ok(())
}

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let cmd = args.next().unwrap_or_default();
    if matches!(cmd.as_str(), "" | "-h" | "--help" | "help") {
        println!("{HELP}");
        return Ok(());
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
    let compat = cmd != "lock" && args.next_if(|a| a == "--compat").is_some();
    if !compat && cmd == "check" {
        args.next_if(|a| a == "--reduced");
    }
    let file = match cmd.as_str() {
        "lock" => None,
        "native" | "build" | "check" | "eval" | "types" | "graph" | "emit" | "add" => {
            args.next_if(|a| a != "--output" && !a.contains('='))
        }
        _ => bail!("unknown command `{cmd}`\n{HELP}"),
    };
    let mut inputs = BTreeMap::new();
    let mut output = None;
    while let Some(input) = args.next() {
        if matches!(cmd.as_str(), "build" | "native") && input == "--output" {
            ensure!(output.is_none(), "duplicate --output");
            output = Some(args.next().context("expected --output NAME")?);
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
        ensure!(
            inputs.insert(k.to_owned(), path.to_owned()).is_none(),
            "duplicate input {k}"
        )
    }
    if cmd == "lock" {
        return write_lock(&inputs);
    }
    let file = file.unwrap_or_else(|| "main.nk".into());
    let text = std::fs::read_to_string(&file).with_context(|| format!("cannot read {file}"))?;
    if inputs.is_empty() {
        inputs = lock::read(Path::new(&file))?;
    }
    let mut db = naktam_db::Database::default();
    let ws = naktam_db::Workspace::new(&db, BTreeMap::new());
    let root = ws.put(
        &mut db,
        file.clone(),
        text,
        inputs.keys().cloned().collect(),
    );
    ws.load(&mut db, &file, &Default::default());
    let bundle = naktam_db::link(&db, ws, root);
    let verified = if compat {
        bundle.verify_compat()?
    } else {
        bundle.verify()?
    };
    match &*cmd {
        "check" => {}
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
        "graph" => println!(
            "{}",
            serde_json::to_string_pretty(&naktam_nix::lower(&verified)?)?
        ),
        "add" => println!(
            "{}",
            serde_json::to_string(&naktam_nix::register(&verified, inputs)?)?
        ),
        _ => unreachable!(),
    };
    Ok(())
}
