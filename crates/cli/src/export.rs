//! `export` links symbolic inputs offline and leaves flake.lock to Nix.
//! No local .drv paths enter generated source.
use super::{Bindings, LoadOptions, Loaded, library, load, snapshot};
use anyhow::{Context, Result, bail, ensure};
use naktam_db::lock::{self, external::External};
use naktam_nix::export::{Expression, HEADER, expression, quote};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    io::Write as _,
    path::{Path, PathBuf},
};

#[derive(Default)]
struct Sources {
    ids: BTreeMap<(String, bool), String>,
    declarations: String,
}
impl Sources {
    fn add(&mut self, url: &str, flake: bool) -> Result<&str> {
        use std::collections::btree_map::Entry;
        ensure!(
            !url.starts_with(['.', '/', '~'])
                && !url.starts_with("path:")
                && !url.contains("file:"),
            "local source `{url}` is not portable; use `export nix` for manual mapping"
        );
        let n = self.ids.len();
        let id = match self.ids.entry((url.into(), flake)) {
            Entry::Occupied(e) => e.into_mut(),
            Entry::Vacant(e) => {
                let id = format!("source{n}");
                writeln!(self.declarations, "  inputs.{id}.url = {};", quote(url))?;
                if !flake {
                    writeln!(self.declarations, "  inputs.{id}.flake = false;")?;
                }
                e.insert(id)
            }
        };
        Ok(id)
    }

    fn binding(&mut self, key: &str, source: Option<External<'_>>, system: &str) -> Result<String> {
        Ok(match source {
            Some(External::Nix { flake, attr, .. }) => {
                let id = self.add(flake, true)?;
                let member = attr.strip_prefix('.').unwrap_or(&attr);
                ensure!(
                    super::acquire::simple_attr(member),
                    "unsupported installable #{attr}; use `export nix` for manual mapping"
                );
                let path = member.split('.').map(quote).collect::<Vec<_>>().join(".");
                // Match acquisition order. No arbitrary installable syntax
                // enters the expression, and only the selected path is forced.
                if attr.starts_with('.') {
                    format!("sources.{id}.{path}")
                } else {
                    format!(
                        "(sources.{id}.packages.{system}.{path} or sources.{id}.legacyPackages.{system}.{path} or sources.{id}.{path})"
                    )
                }
            }
            Some(External::Git { url, rev, name }) => {
                ensure!(
                    !url.contains('?'),
                    "Git input URLs with query parameters require manual mapping"
                );
                let id = self.add(&format!("git+{url}?rev={rev}"), false)?;
                format!(
                    "builtins.path {{ path = sources.{id}.outPath; name = {}; }}",
                    quote(name)
                )
            }
            _ => bail!(
                "`{key}` has no portable flake source; use `export nix` and supply the input explicitly"
            ),
        })
    }
}

fn flake(
    project: &Loaded<'_>,
    expr: &mut Expression,
    system: &str,
    commands: &BTreeMap<String, String>,
) -> Result<String> {
    let mut sources = Sources::default();
    let mut bindings = String::new();
    ensure!(
        super::acquire::simple_attr(system) && !system.contains('.'),
        "invalid system `{system}`"
    );
    for (key, target) in &expr.package_systems {
        ensure!(
            target == system,
            "export `{key}` targets `{target}`, not `{system}`; --system does not cross-compile"
        );
    }
    let system = quote(system);
    for (local, key) in &project.bundle.artifact_keys {
        let value = sources.binding(key, project.catalog.source(key)?, &system)?;
        writeln!(bindings, "  {} = {value};", quote(local))?;
    }
    expr.text = format!(
        "{HEADER}sources:\n({}) {{\n{bindings}}}\n",
        expr.text.trim_start_matches(HEADER)
    );
    let mut packages = String::new();
    for k in commands.keys() {
        ensure!(expr.outputs.contains_key(k), "unknown export `{k}`");
    }
    for (key, value) in &expr.outputs {
        ensure!(
            !matches!(value, naktam_eval::Export::Store(_)),
            "direct store export `{key}` is not a package; use `export nix`"
        );
        let k = quote(key);
        if let Some(cmd) = commands.get(key) {
            writeln!(
                packages,
                "      {k} = results.{k} // {{ meta = (results.{k}.meta or {{}}) // {{ mainProgram = {}; }}; }};",
                quote(cmd)
            )?;
        } else {
            writeln!(packages, "      {k} = results.{k};")?;
        }
    }
    Ok(format!(
        "{HEADER}{{\n{}\n  outputs = inputs:\n    let results = import ./naktam.generated.nix inputs;\n    in {{ packages.{system} = {{\n{packages}    }}; }};\n}}\n",
        sources.declarations
    ))
}

fn stage(
    path: &Path,
    bytes: &[u8],
    executable: bool,
    check: bool,
) -> Result<Option<tempfile::NamedTempFile>> {
    use std::os::unix::fs::PermissionsExt;
    if let Ok(meta) = path.symlink_metadata() {
        ensure!(meta.is_file(), "not a regular file: {}", path.display());
        let existing = fs::read(path)?;
        if existing == bytes && ((meta.permissions().mode() & 0o100 != 0) == executable) {
            return Ok(None);
        }
        ensure!(
            check
                || (executable && existing == bytes)
                || (!executable && existing.starts_with(HEADER.as_bytes())),
            "refusing to overwrite non-generated {}",
            path.display()
        );
    }
    ensure!(
        !check,
        "missing or stale generated file: {}",
        path.display()
    );
    let parent = path.parent().context("expected a file name")?;
    fs::create_dir_all(parent)?;
    let mut tmp = tempfile::NamedTempFile::new_in(parent)?;
    tmp.write_all(bytes)?;
    tmp.as_file()
        .set_permissions(fs::Permissions::from_mode(if executable {
            0o755
        } else {
            0o644
        }))?;
    Ok(Some(tmp))
}

pub(super) fn run(mut args: impl Iterator<Item = String>) -> Result<()> {
    let make_flake = match args.next().as_deref() {
        Some("nix") => false,
        Some("flake") => true,
        _ => bail!("expected export nix|flake"),
    };
    let mut libraries = naktam_db::Libraries::default();
    let mut entry = None;
    let mut output = None;
    let mut system = None;
    let mut inputs = None;
    let mut commands = BTreeMap::new();
    let mut check = false;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--output" if output.is_none() => {
                output = Some(PathBuf::from(
                    args.next().context("expected export destination")?,
                ))
            }
            "--check" if !check => check = true,
            "--library" => library(&mut libraries, args.next())?,
            "--inputs" if !make_flake && inputs.is_none() => {
                inputs = Some(lock::manifest(Path::new(
                    &args.next().context("expected --inputs FILE")?,
                ))?)
            }
            "--system" if make_flake && system.is_none() => {
                system = Some(args.next().context("expected system")?)
            }
            "--main-program" if make_flake => {
                let item = args.next().context("expected KEY=CMD")?;
                let (k, v) = item.split_once('=').context("expected KEY=CMD")?;
                ensure!(
                    !v.is_empty()
                        && !v.contains('/')
                        && v != "."
                        && v != ".."
                        && commands.insert(k.to_owned(), v.to_owned()).is_none(),
                    "invalid or duplicate main program `{item}`"
                );
            }
            _ if !arg.starts_with('-') && entry.is_none() => entry = Some(arg),
            _ => bail!("invalid export argument `{arg}`"),
        }
    }
    let output = output.context("export requires --output")?;
    let mut db = naktam_db::DiskProject::default();
    let project = load(
        &mut db,
        entry.unwrap_or_else(|| ".".into()),
        libraries,
        inputs,
        LoadOptions {
            workspace: None,
            snapshot: snapshot::Mode::Off,
            verification: Default::default(),
            fetch: None,
            mode: Bindings::Symbolic,
        },
    )?;
    let mut expr = expression(&project.verified)?;
    let root = if make_flake {
        Some(flake(
            &project,
            &mut expr,
            system.as_deref().unwrap_or("x86_64-linux"),
            &commands,
        )?)
    } else {
        None
    };
    let file = if make_flake {
        output.join("naktam.generated.nix")
    } else {
        output.clone()
    };
    ensure!(file.file_name().is_some(), "expected a file name");
    // Check every destination before replacing anything. Content-addressed
    // builders are installed before the expressions which refer to them.
    let mut staged = vec![];
    let mut queue = |path: PathBuf, bytes: &[u8], executable| -> Result<()> {
        if let Some(tmp) = stage(&path, bytes, executable, check)? {
            staged.push((tmp, path));
        }
        Ok(())
    };
    for (name, bytes) in expr.builders {
        let path = file.with_file_name(name);
        ensure!(path != file, "output collides with a generated builder");
        queue(path, &bytes, true)?;
    }
    queue(file, expr.text.as_bytes(), false)?;
    if let Some(text) = root {
        queue(output.join("flake.nix"), text.as_bytes(), false)?;
    }
    for (tmp, path) in staged {
        tmp.persist(path)?;
    }
    Ok(())
}
