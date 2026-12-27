use anyhow::{Context, Result, bail, ensure};
use naktam_db::lock::discovery::Index;
use std::{collections::BTreeSet, fs, path::Path};

const USAGE: &str =
    "usage: naktam inputs [NAME[.PATH]] [--entry FILE] [--search TEXT] [--refresh] [--json]";

pub fn run(mut args: impl Iterator<Item = String>) -> Result<()> {
    let (mut scope, mut entry, mut search) = (None, None, None);
    let (mut refresh, mut json) = (false, false);
    while let Some(arg) = args.next() {
        let mut value = || {
            args.next()
                .filter(|s| !s.starts_with("--") && !s.is_empty())
                .context(USAGE)
        };
        match arg.as_str() {
            "--entry" if entry.is_none() => entry = Some(value()?),
            "--search" if search.is_none() => search = Some(value()?.to_lowercase()),
            "--refresh" if !refresh => refresh = true,
            "--json" if !json => json = true,
            s if !s.starts_with('-') && scope.is_none() => scope = Some(arg),
            _ => bail!(USAGE),
        }
    }
    ensure!(
        !refresh || scope.is_some(),
        "--refresh requires a flake input name"
    );
    let entry = super::resolve_entry(entry.unwrap_or_else(|| ".".into()))?;
    let index = Index::open(Path::new(&entry))?;
    let mut names: BTreeSet<_> = if let Some(scope) = scope {
        let mut listing = index.list(&scope)?;
        if refresh {
            let flake = listing
                .flake
                .as_ref()
                .context("--refresh requires a flake input")?;
            let names = super::acquire::discover(&index.root, &flake.url, &flake.prefix)?;
            fs::create_dir_all(flake.cache.parent().unwrap())?;
            super::write_manifest(&flake.cache, &serde_json::to_string(&names)?)?;
            listing.extend(names);
        } else if listing.flake.is_some() && !listing.read_cache()? {
            eprintln!(
                "showing locked names only; run `naktam inputs {scope} --refresh` for flake discovery"
            );
        }
        listing.names
    } else {
        index.providers.into_keys().collect()
    };
    if let Some(search) = search {
        names.retain(|name| name.to_lowercase().contains(&search));
    }
    if json {
        println!("{}", serde_json::to_string(&names)?);
    } else {
        for name in names {
            println!("{name}");
        }
    }
    Ok(())
}
