//! Compare batched acquisition with Nix lookup, then exercise cold restores
//! and provider changes without deleting anything from the developer's store.
use super::*;

const MAIN: &str = "src/naktam.lock";
const NESTED: &str = "src/ui/naktam.lock";
const ENTRY: &str = "src/ui/Defaults.nk";

fn lock(p: &Project, args: &[&str], expected: &str) {
    let output = p.cli(&["lock"]).args(args).arg("--timings").checked();
    let timings = String::from_utf8(output.stderr).unwrap();
    assert!(timings.contains(expected), "{timings}");
}

fn entries(lock: &str) -> Vec<&str> {
    lock.lines().skip(2).collect()
}
fn remote(p: &Project, name: &str) -> String {
    format!("local?root={}", p.path(name).display())
}

// Nix makes imported directories read-only. Only touch the private test
// store's directories, never symlink targets, including on assertion failure.
struct Cleanup(PathBuf);
impl Drop for Cleanup {
    fn drop(&mut self) {
        fn writable(dir: &Path) {
            let Ok(files) = fs::read_dir(dir) else { return };
            if let Ok(meta) = dir.metadata() {
                let mut perms = meta.permissions();
                perms.set_mode(perms.mode() | 0o200);
                let _ = fs::set_permissions(dir, perms);
            }
            for file in files.flatten() {
                if file.file_type().is_ok_and(|kind| kind.is_dir()) {
                    writable(&file.path())
                }
            }
        }
        writable(&self.0)
    }
}

pub fn run(cli: &Path) {
    let mut p = Project::new(cli);
    let _cleanup = Cleanup(p.dir.path().to_owned());
    p.mkdir("provider");
    p.fixture("lock/provider.nix", "provider/flake.nix");
    p.fixture("lock/main.nk", "main.nk");
    let batch = "4 targets, 2 nix eval calls";
    lock(&p, &[], batch);
    let initial = p.read("naktam.lock");
    for attr in ["editor", "plugins.some-name", "outPath", ".editor"] {
        let drv = p
            .nix(&[
                "eval",
                "--raw",
                "--apply",
                "p: p.drvPath",
                &format!("./provider#{attr}"),
            ])
            .text();
        assert!(
            initial
                .lines()
                .any(|l| l == format!("nix:./provider#{attr}^out=drv:{drv}^out"))
        );
    }
    p.put(
        "broken.nk",
        p.read("main.nk")
            .replace("plugins.some-name", "plugins.does-not-exist"),
    );
    p.reject(&["lock", "broken.nk"], "plugins.does-not-exist");
    assert_eq!(p.read("naktam.lock"), initial);
    let git = |args: &[&str]| p.command(Path::new("git"), args).text();
    git(&["init", "-q", "--object-format=sha1", "plugin"]);
    p.put("plugin/source", "pinned\n");
    git(&["-C", "plugin", "add", "source"]);
    git(&[
        "-C",
        "plugin",
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "-c",
        "commit.gpgSign=false",
        "commit",
        "-qm",
        "snapshot",
    ]);
    let rev = git(&["-C", "plugin", "rev-parse", "HEAD"]);
    p.put("plugin/extra", "untracked\n");
    let key = format!("git:file://{}#{rev}/plugin", p.path("plugin").display());
    let main = p
        .read("main.nk")
        .replace(
            "a : O.StoreRef",
            &format!("tree : O.StoreRef = \"{key}\", a : O.StoreRef"),
        )
        .replace("pure { a", "pure { tree, a");
    p.put("main.nk", &main);
    p.call(&["check"]);
    p.call(&["lock"]);
    let mixed = p.read("naktam.lock");
    p.remote = Some(remote(&p, "empty-store"));
    p.reject(&["sync", "--offline"], "missing local inputs");
    p.call(&["sync", "--locked"]);
    let snapshot = interchange::pins(p.path("naktam.lock"))[&key]
        .strip_prefix("store:")
        .unwrap()
        .to_owned();
    let tree = p.path(format!("empty-store{snapshot}"));
    assert_eq!(read(tree.join("source")), "pinned\n");
    assert!(!tree.join(".git").exists() && !tree.join("extra").exists());
    for name in ["plugin", "provider"] {
        fs::rename(p.path(name), p.path(format!("{name}.gone"))).unwrap()
    }
    for flag in ["--locked", "--offline"] {
        p.call(&["sync", flag]);
    }
    assert_eq!(p.read("naktam.lock"), mixed);
    for name in ["plugin", "provider"] {
        fs::rename(p.path(format!("{name}.gone")), p.path(name)).unwrap()
    }

    // Named providers resolve relative to the package, including through nested modules.
    let package = read("tests/fixtures/lock/package.toml")
        .replace("@ROOT@", p.dir.path().to_str().unwrap())
        .replace("@REV@", &rev);
    p.mkdir("src");
    p.put("naktam.toml", &package);
    p.put(
        "src/Main.nk",
        main.replace(&key, "input:plugin")
            .replace("nix:./provider#", "input:tools#"),
    );
    p.call(&["check"]);
    lock(&p, &[], batch);
    let named = p.read(MAIN);
    assert!(
        named
            .lines()
            .any(|l| l == format!("input:plugin=store:{snapshot}"))
    );
    p.fixture("lock/namespaces.nk", "src/Main.nk");
    lock(&p, &[], batch);
    assert_eq!(p.read(MAIN), named);
    fs::remove_file(p.path(MAIN)).unwrap();
    p.mkdir("src/ui");
    for (from, to) in [
        ("Plugins", "ui/Plugins"),
        ("Editing", "Editing"),
        ("Other", "Other"),
        ("transitive", "Main"),
    ] {
        p.fixture(&format!("lock/{from}.nk"), &format!("src/{to}.nk"));
    }
    p.call(&["check"]);
    lock(&p, &[], batch);
    assert_eq!(p.read(MAIN), named);
    assert!(!p.path(NESTED).exists());
    p.call(&["freeze"]);
    p.call(&["check", "--frozen"]);
    let before = p.call(&["graph"]);
    p.remote = Some(remote(&p, "new-store"));
    p.call(&["sync", "--locked"]);
    p.call(&["sync", "--offline"]);
    assert_eq!(p.read(MAIN), named);

    // Equivalent direct and derived views must preserve pins and discovery keys.
    p.put(
        "naktam.toml",
        package.clone() + &read("tests/fixtures/lock/prefix.toml"),
    );
    p.fixture("lock/derived.nk", ENTRY);
    lock(&p, &[ENTRY], "1 targets, 1 nix eval calls");
    let defaults = p.read(NESTED);
    let selected = entries(&named)
        .into_iter()
        .find_map(|l| l.strip_prefix("input:tools#plugins.some-name^out="))
        .unwrap();
    assert!(
        defaults
            .lines()
            .any(|l| l == format!("input:plugins#some-name={selected}"))
    );
    let views = package + &read("tests/fixtures/lock/views.toml");
    p.put("naktam.toml", &views);
    p.call(&["check", ENTRY]);
    lock(&p, &[ENTRY], "1 flakes, 1 targets, 1 nix eval calls");
    assert_eq!(p.read(NESTED), defaults);
    let plugins = ["inputs", "plugins", "--entry", ENTRY, "--json"];
    assert_eq!(p.cli(&plugins).json(), json!(["some-name"]));
    assert_eq!(
        p.cli(&[
            "inputs",
            "plugins",
            "--entry",
            ENTRY,
            "--refresh",
            "--search",
            "RUST",
            "--json"
        ])
        .json(),
        json!(["rust-extra"])
    );
    assert_eq!(
        p.cli(&["inputs", "tools.plugins", "--entry", ENTRY, "--json"])
            .env("PATH", "")
            .json(),
        json!(["root-only", "rust-extra", "some-name"])
    );
    assert_eq!(
        p.call(&[
            "inputs",
            "tools",
            "--entry",
            ENTRY,
            "--refresh",
            "--search",
            "unused"
        ]),
        "unused"
    );
    assert_eq!(p.read(NESTED), defaults);
    p.cli(&["sync", "--locked", ENTRY])
        .env("NIX_REMOTE", remote(&p, "default-store"))
        .checked();
    for (field, val, other) in [("prefix", "plugins", "other"), ("output", "out", "dev")] {
        p.put(
            "naktam.toml",
            views.replace(
                &format!("{field} = \"{val}\""),
                &format!("{field} = \"{other}\""),
            ),
        );
        for action in ["check", "lock"] {
            p.reject(&[action, ENTRY], "lock --update")
        }
        assert_eq!(p.read(NESTED), defaults)
    }
    // Switch the flake to a plain manifest of whole producers, not selections.
    let mut tools = String::from("# naktam.lock v2\n");
    for line in entries(&named) {
        if let Some((key, value)) = line
            .strip_prefix("input:tools#")
            .and_then(|v| v.split_once("^out="))
        {
            let drv = value.strip_suffix("^out").unwrap();
            tools += &format!("{key}={drv}\n")
        }
    }
    p.put("tools.lock", tools);
    p.put(
        "naktam.toml",
        views
            .replace("type = \"flake\"", "type = \"manifest\"")
            .replace("url = \"./provider\"", "path = \"tools.lock\""),
    );
    p.reject(&["sync", "--locked"], "provider for");
    p.reject(&["lock"], "lock --update");
    assert_eq!(p.read(MAIN), named);
    fs::rename(p.path("provider"), p.path("gone-too")).unwrap();
    p.call(&["lock", "--update"]);
    p.call(&["lock", ENTRY, "--update"]);
    assert_eq!(entries(&defaults), entries(&p.read(NESTED)));
    fs::rename(p.path("tools.lock"), p.path("gone.lock")).unwrap();
    assert_eq!(p.cli(&plugins).env("PATH", "").json(), json!(["some-name"]));
    p.call(&["sync", "--offline"]);
    p.call(&["sync", "--offline", ENTRY]);
    assert_eq!(p.call(&["graph"]), before);
    assert_eq!(entries(&named), entries(&p.read(MAIN)));
}
