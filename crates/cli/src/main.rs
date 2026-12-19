use anyhow::{Context, Result, bail, ensure};
use std::collections::BTreeMap;
fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let cmd = args.next().context(
        "usage: naktam check|eval|types|graph|add FILE [KEY[=DRV] ...] or naktam std [Std.MODULE]",
    )?;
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
    let file = args.next().context("expected path")?;
    let mut inputs = BTreeMap::new();
    for input in args {
        let (k, path) = input.split_once('=').unwrap_or((&input, ""));
        ensure!(
            inputs.insert(k.to_owned(), path.to_owned()).is_none(),
            "duplicate input {k}"
        )
    }
    let text = std::fs::read_to_string(&file)?;
    let mut db = naktam_db::Database::default();
    let ws = naktam_db::Workspace::new(&db, BTreeMap::new());
    let root = ws.put(
        &mut db,
        file.clone(),
        text,
        inputs.keys().cloned().collect(),
    );
    ws.load(&mut db, &file, &Default::default());
    let verified = naktam_db::link(&db, ws, root).verify()?;
    match &*cmd {
        "check" => {}
        "types" => {
            for (name, ty) in &verified.types {
                println!("{name} : {ty}")
            }
        }
        "eval" => println!("{}", naktam_eval::evaluate(&verified)?),
        "graph" => println!(
            "{}",
            serde_json::to_string_pretty(&naktam_nix::lower(&verified)?)?
        ),
        "add" => println!(
            "{}",
            serde_json::to_string(&naktam_nix::register(&verified, inputs)?)?
        ),
        _ => bail!("unknown command"),
    };
    Ok(())
}
