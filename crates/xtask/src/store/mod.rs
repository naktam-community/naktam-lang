//! Explicit, isolated Nix registration and realization; no Nix language evaluation.
use super::*;
use std::cell::RefCell;
mod documents;
mod modules;

// Generate a typed consumer outside evaluation, retaining named output selections.
pub fn forward(work: &Path, manifest: &Path) -> PathBuf {
    let mut imports = vec![r#"Object = "Std/Object.nk""#.to_owned()];
    let mut exports = vec![];
    for (i, line) in read(manifest).lines().skip(1).enumerate() {
        let (key, value) = line.split_once('=').unwrap();
        let (kind, export) = if value.starts_with("store:") || value.contains('^') {
            ("StoreRef", "ExportRef")
        } else {
            ("ProducerRef", "ExportDrv")
        };
        let name = json!(key);
        imports.push(format!("item{i} : Object.{kind} = {name}"));
        exports.push(format!("{export} {name} item{i}"))
    }
    let file = work.join("forward.nk");
    write(
        &file,
        format!(
            "!{{ {} }}\nmain = pure (Exports [{}])\n",
            imports.join(", "),
            exports.join(", ")
        ),
    );
    file
}

fn drv(v: &Value) -> &str {
    s(v).strip_prefix("drv:")
        .unwrap()
        .strip_suffix("^out")
        .unwrap()
}

struct Store<'a> {
    cli: &'a Path,
    dir: &'a Path,
    store: PathBuf,
    project: PathBuf,
    client: PathBuf,
    config: String,
    fresh: bool,
    built: RefCell<Vec<String>>,
}

impl Store<'_> {
    fn cmd(&self, exe: impl AsRef<std::ffi::OsStr>, args: &[&str]) -> Command {
        let mut c = Command::new(exe);
        c.args(args)
            .current_dir(self.dir)
            .env("NIX_CONFIG", &self.config)
            .env("NAKTAM_RPC_CLIENT", &self.client);
        c
    }

    fn capture(&self, c: &mut Command) -> String {
        let o = c.checked();
        for line in String::from_utf8_lossy(&o.stderr).lines() {
            if let Some(d) = line
                .strip_prefix("building '")
                .and_then(|v| v.split_once('\''))
                .map(|p| p.0)
                .filter(|v| v.ends_with(".drv"))
            {
                self.built.borrow_mut().push(d.into())
            }
        }
        String::from_utf8(o.stdout).unwrap().trim_end().into()
    }

    fn call(&self, args: &[&str]) -> String {
        self.capture(&mut self.cmd(self.cli, args))
    }

    fn json(&self, args: &[&str]) -> Value {
        serde_json::from_str(&self.call(args)).unwrap()
    }

    fn nix(&self, args: &[&str]) -> String {
        self.capture(&mut self.cmd("nix", args))
    }

    fn add(&self, path: impl AsRef<Path>) -> String {
        self.capture(self.cmd("nix", &["store", "add"]).arg(path.as_ref()))
    }

    fn show(&self, d: &str) -> Value {
        let mut result = self.cmd("nix", &["derivation", "show", d]).json();
        result["derivations"][base(d)].take()
    }

    fn fail(&self, args: &[&str], reason: &str) {
        let o = self.cmd(self.cli, args).output().unwrap();
        let err = String::from_utf8_lossy(&o.stderr);
        assert!(
            !o.status.success() && err.contains(reason),
            "{args:?}: expected {reason}, got {err}"
        )
    }

    fn forward(&self, action: &str, path: impl AsRef<Path>, extra: &[&str]) -> String {
        let path = self.dir.join(path);
        let entry = forward(self.dir, &path);
        self.capture(
            self.cmd(self.cli, &[action])
                .arg(entry)
                .arg("--inputs")
                .arg(path)
                .args(extra),
        )
    }

    fn register(&self, path: impl AsRef<Path>) -> Value {
        serde_json::from_str(&self.forward("add", path, &[])).unwrap()
    }

    fn physical(&self, path: &str) -> PathBuf {
        self.store.join(path.trim_start_matches('/'))
    }

    fn artifact(&self, path: &str) -> PathBuf {
        let mut file = self.physical(path);
        while file.is_symlink() {
            file = self.physical(fs::read_link(&file).unwrap().to_str().unwrap());
        }
        file
    }

    fn file(&self, path: &str) -> String {
        read(self.artifact(path))
    }

    fn put(&self, path: &str, data: impl AsRef<[u8]>) {
        write(self.dir.join(path), data)
    }

    fn entry(&self, name: &str) -> String {
        self.project
            .join(format!("{name}.nk"))
            .display()
            .to_string()
    }

    fn pin(&self, name: &str, data: impl AsRef<[u8]>) -> String {
        let file = format!("{name}.txt");
        self.put(&file, data);
        format!("{name}=store:{}", self.add(file))
    }
}

pub fn run(cli: &Path, name: &str) {
    let tmp = tempdir().unwrap();
    let dir = tmp.path();
    let project = env::current_dir().unwrap().join("examples").join(name);
    let client = dynamic::client();
    let fresh = env::var_os("NAKTAM_TEST_STORE").is_none();
    let store = env::var_os("NAKTAM_TEST_STORE")
        .map(PathBuf::from)
        .unwrap_or_else(|| dir.join("store"));
    let tools = (name == "modules").then(|| {
        let cc = env::split_paths(&env::var_os("PATH").unwrap())
            .find(|p| p.join("gcc").is_file())
            .unwrap()
            .parent()
            .unwrap()
            .to_owned();
        let bash = env::var_os("NAKTAM_TEST_BASH")
            .map(PathBuf::from)
            .unwrap_or_else(catalog::bootstrap_shell);
        (cc, bash)
    });
    if fresh {
        let mut c = cmd!(
            "nix",
            "copy",
            "--to",
            &store,
            client.ancestors().nth(2).unwrap()
        );
        if let Some((cc, bash)) = &tools {
            c.arg(cc).arg(bash);
        }
        c.pass()
    }
    let config = format!(
        "store = {}\nextra-experimental-features = nix-command ca-derivations dynamic-derivations\nextra-system-features = builder-rpc-v0\nsubstituters =\nallow-import-from-derivation = false",
        store.display()
    );
    let ctx = Store {
        cli,
        dir,
        project,
        store,
        client,
        config,
        fresh,
        built: RefCell::default(),
    };
    if let Some((cc, bash)) = tools {
        modules::run(&ctx, cc.to_str().unwrap(), bash.to_str().unwrap())
    } else {
        documents::run(&ctx)
    }
}

#[test]
fn forwarded_manifest_preserves_producer_and_store_kinds() {
    let tmp = tempdir().unwrap();
    let manifest = tmp.path().join("inputs.lock");
    write(
        &manifest,
        "# naktam.lock v3\nwhole=drv:/nix/store/a.drv\nheaders=drv:/nix/store/b.drv^out^dev\nraw=store:/nix/store/source\n",
    );
    let entry = read(forward(tmp.path(), &manifest));
    assert!(entry.contains(r#"item0 : Object.ProducerRef = "whole""#));
    assert!(entry.contains(r#"item1 : Object.StoreRef = "headers""#));
    assert!(entry.contains(r#"item2 : Object.StoreRef = "raw""#));
    assert!(
        entry.contains(
            r#"ExportDrv "whole" item0, ExportRef "headers" item1, ExportRef "raw" item2"#
        )
    );
}
