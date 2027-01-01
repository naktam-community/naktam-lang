//! End-to-end CLI and Nix checks. Each case has a private directory and passes
//! its environment only to child processes, never to other cases in the runner.
use super::*;
use std::os::unix::{
    fs::{PermissionsExt, symlink},
    process::CommandExt,
};
mod locks;
mod objects;

const CONFIG: &str = "allow-import-from-derivation = false\npure-eval = true\neval-cache = false";
const DIRECT: &str = "allow-import-from-derivation = false\nsubstituters =";

// The same binary stands in for `nix` on PATH for two cases: log cache hits,
// or enforce the store-only protocol during object interchange.
pub fn nix_proxy() -> ! {
    let args = env::args().skip(1).collect::<Vec<_>>();
    let op = args.first().map(String::as_str).unwrap_or_default();
    let arg = args.get(1).map(String::as_str).unwrap_or_default();
    if let Some(log) = env::var_os("NAKTAM_XTASK_CALLS") {
        if op == "derivation" {
            // Independent nodes register in parallel. Append each complete line at once.
            fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(log)
                .unwrap()
                .write_all(format!("{arg}\n").as_bytes())
                .unwrap();
        }
    } else {
        assert!(
            matches!(
                (op, arg),
                ("derivation", "add" | "show") | ("build", "--print-out-paths") | ("store", "add")
            ) || op == "path-info" && arg.starts_with("/nix/store/"),
            "unexpected Nix call: {args:?}"
        );
    }
    let error = Command::new(env::var_os("NAKTAM_XTASK_NIX").unwrap())
        .args(args)
        .env_remove("NAKTAM_XTASK_NIX")
        .exec();
    panic!("nix: {error}");
}

struct Project<'a> {
    cli: &'a Path,
    dir: tempfile::TempDir,
    remote: Option<String>,
    config: &'static str,
    proxy: Option<PathBuf>,
}
impl<'a> Project<'a> {
    fn new(cli: &'a Path) -> Self {
        Self {
            cli,
            dir: tempdir().unwrap(),
            remote: None,
            config: CONFIG,
            proxy: None,
        }
    }
    fn path(&self, file: impl AsRef<Path>) -> PathBuf {
        self.dir.path().join(file)
    }
    fn put(&self, file: &str, data: impl AsRef<[u8]>) {
        write(self.path(file), data)
    }
    fn read(&self, file: &str) -> String {
        read(self.path(file))
    }
    fn fixture(&self, source: &str, dest: &str) {
        fs::copy(Path::new("tests/fixtures").join(source), self.path(dest)).unwrap();
    }
    fn mkdir(&self, name: &str) {
        fs::create_dir_all(self.path(name)).unwrap()
    }
    fn intercept(&mut self) {
        self.mkdir("bin");
        symlink(env::current_exe().unwrap(), self.path("bin/nix")).unwrap();
        self.proxy = Some(which("nix"));
    }
    fn command(&self, program: &Path, args: &[&str]) -> Command {
        let mut cmd = Command::new(program);
        cmd.current_dir(self.dir.path())
            .args(args)
            .env("NIX_CONFIG", self.config);
        if let Some(remote) = &self.remote {
            cmd.env("NIX_REMOTE", remote);
        }
        if let Some(proxy) = &self.proxy {
            let path = env::var_os("PATH").unwrap();
            let dirs = std::iter::once(self.path("bin")).chain(env::split_paths(&path));
            cmd.env("PATH", env::join_paths(dirs).unwrap())
                .env("NAKTAM_XTASK_NIX", proxy)
                .env_remove("NAKTAM_XTASK_CALLS");
            if self.config == DIRECT {
                for key in ["IN_NIX_SHELL", "helloDrv", "NIX_PATH"] {
                    cmd.env_remove(key);
                }
            } else {
                cmd.env("NAKTAM_XTASK_CALLS", self.path("calls"))
                    .env("XDG_CACHE_HOME", self.path("cache"));
            }
        }
        cmd
    }
    fn cli(&self, args: &[&str]) -> Command {
        self.command(self.cli, args)
    }
    fn call(&self, args: &[&str]) -> String {
        self.cli(args).text()
    }
    fn nix(&self, args: &[&str]) -> Command {
        self.command(Path::new("nix"), args)
    }
    fn reject(&self, args: &[&str], message: &str) {
        reject(&mut self.cli(args), message)
    }
}
fn reject(c: &mut Command, message: &str) {
    let o = c.output().unwrap();
    let err = String::from_utf8_lossy(&o.stderr);
    assert!(
        !o.status.success() && err.contains(message),
        "{c:?}: expected {message:?}, got {err}"
    )
}
fn absolute(file: &str) -> String {
    env::current_dir().unwrap().join(file).display().to_string()
}

fn exports(cli: &Path) {
    let p = Project::new(cli);
    p.fixture("export/main.nk", "main.nk");
    let compare = |entry: &str, output: &str| {
        p.call(&["export", "flake", entry, "--output", output]);
        let native = p.cli(&["add", entry]).checked();
        let wrapped = p
            .nix(&[
                "eval",
                "--json",
                &format!("{output}#packages.x86_64-linux"),
                "--apply",
                "ps: builtins.mapAttrs (_: p: p.drvPath) ps",
            ])
            .checked();
        assert_eq!(native.stdout, wrapped.stdout);
    };
    compare("main.nk", ".");
    // An unused package must not be forced, and a forged output must fail.
    p.fixture("export/manual.nk", "manual.nk");
    p.call(&["export", "nix", "manual.nk", "--output", "manual.nix"]);
    p.fixture("export/manual.nix", "flake.nix");
    assert_eq!(p.nix(&["eval", "--json", ".#correct"]).text(), "true");
    reject(&mut p.nix(&["eval", ".#invalid"]), "assertion");
    compare(&absolute("examples/native.nk"), "./native");
    let out = p
        .nix(&["build", "--no-link", "--print-out-paths", "./native"])
        .text();
    assert_eq!(Command::new(&out).text(), "Hello, Naktam!");
    let cache = format!("file://{}", p.path("cache").display());
    p.nix(&["copy", "--to", &cache, &out]).pass();
    assert_eq!(p.nix(&["path-info", "--store", &cache, &out]).text(), out);
}

fn corpus(cli: &Path) {
    let mut files = fs::read_dir("tests")
        .unwrap()
        .map(|f| f.unwrap().path())
        .filter(|f| f.extension().is_some_and(|e| e == "nk"))
        .collect::<Vec<_>>();
    files.extend(
        [
            "tests/machine/actions.nk",
            "tests/machine/native-files.nk",
            "pkgs/main.nk",
        ]
        .map(PathBuf::from),
    );
    files.sort();
    for file in files {
        for reduced in [false, true] {
            let mut c = cmd!(cli, "check");
            if reduced {
                c.arg("--reduced");
            }
            c.arg(&file);
            if file.ends_with("copy.nk") {
                c.arg("coreutils");
            }
            c.pass()
        }
    }
    reject(
        &mut cmd!(cli, "check", "--compat", "tests/families.nk"),
        "invalid input: --compat",
    );
}

fn examples(cli: &Path, pkgs: &str) {
    let p = Project::new(cli);
    let eval = |arg: &str| p.nix(&["eval", "--raw", arg]).current_dir(".").text();
    let hello = format!("hello={}", eval(".#devShells.x86_64-linux.demo.helloDrv"));
    let shell = format!("bash={}", eval(&format!("{pkgs}.bash.drvPath")));
    for (dir, inputs) in [
        ("examples", vec![hello.as_str()]),
        ("examples/compat", vec![hello.as_str(), shell.as_str()]),
    ] {
        let project = Project::new(cli);
        for file in ["main.nk", "modular.nk", "Build.nk"] {
            fs::copy(Path::new(dir).join(file), project.path(file)).unwrap();
        }
        project.cli(&["lock"]).args(&inputs).checked();
        assert_eq!(
            project.read("naktam.lock"),
            read(format!("{dir}/naktam.lock"))
        );
        project.call(&["check"]);
        let legacy = dir == "examples/compat";
        if legacy {
            assert_eq!(
                project.cli(&["emit"]).checked().stdout,
                fs::read(format!("{dir}/main.nix")).unwrap()
            );
            for name in ["main", "modular"] {
                assert_eq!(
                    project
                        .cli(&["emit", &format!("{name}.nk")])
                        .checked()
                        .stdout,
                    fs::read(format!("{dir}/{name}.nix")).unwrap()
                )
            }
        }
        for name in ["default", "greeting", "modular"] {
            let file = if name == "modular" {
                "modular.nk"
            } else {
                "main.nk"
            };
            let mut build = project.cli(&["build"]);
            if name == "modular" {
                build.arg(file);
            }
            if name != "default" {
                build.args(["--output", name]);
            }
            let direct = build.text();
            assert_eq!(
                project.path("result").read_link().unwrap(),
                Path::new(&direct)
            );
            assert_eq!(read(&direct), "Hello, world!\n");
            let entry = format!("{dir}/{file}");
            let registered = cmd!(cli, "add", &entry).args(&inputs).json();
            if legacy {
                assert_eq!(
                    registered[name],
                    eval(&format!("./examples#{name}.drvPath"))
                );
                assert_eq!(
                    p.nix(&[
                        "build",
                        "--no-link",
                        "--print-out-paths",
                        &format!("./examples#{name}")
                    ])
                    .current_dir(".")
                    .text(),
                    direct
                );
            } else {
                let graph = project.cli(&["graph", file]).json();
                assert_eq!(obj(&graph["inputs"]).keys().collect::<Vec<_>>(), ["hello"]);
                assert_eq!(registered, project.cli(&["add", file]).json());
            }
        }
    }
    p.fixture("literal.nk", "literal.nk");
    let literal = p.call(&["emit", "literal.nk"]);
    let wrapped = p
        .nix(&[
            "eval",
            "--raw",
            "--expr",
            &format!("(({literal}) {{}}).default.drvPath"),
        ])
        .text();
    assert_eq!(p.cli(&["add", "literal.nk"]).json()["default"], wrapped);
}

fn registration_cache(cli: &Path) {
    let mut p = Project::new(cli);
    p.intercept();
    p.fixture("reuse.nk", "reuse.nk");
    let add = |count| {
        p.put("calls", []);
        let result = p.call(&["add", "reuse.nk"]);
        let calls = p.read("calls");
        assert_eq!(
            calls.lines().filter(|l| *l == "add").count(),
            count,
            "{calls:?}"
        );
        if count == 0 {
            assert_eq!(calls, "show\n")
        }
        result
    };
    let first = add(3);
    assert_eq!(first, add(0));
    p.put(
        "reuse.nk",
        p.read("reuse.nk").replace("invalid/a", "invalid/b"),
    );
    let second = add(2);
    assert_ne!(first, second);
    let index = fs::read_dir(p.path("cache/naktam"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|f| f.extension().is_some_and(|s| s == "json"))
        .collect::<Vec<_>>();
    assert_eq!(index.len(), 1);
    write(&index[0], "broken\n");
    assert_eq!(second, add(3));
}

// The stdenv adapter deliberately targets Bash. Test the real pinned setup
// and patch hook, without a host shell or a simulated setup script.
fn phase(cli: &Path, pkgs: &str) {
    let p = Project::new(cli);
    p.fixture("phase.nk", "main.nk");
    fs::copy("pkgs/Phases.nk", p.path("Phases.nk")).unwrap();
    let graph = p.cli(&["graph", "main.nk", "tools"]).json();
    let args = arr(&graph["nodes"][0]["args"])
        .iter()
        .map(|arg| {
            arr(arg)
                .iter()
                .map(|part| s(&part["Literal"]))
                .collect::<String>()
        })
        .collect::<Vec<_>>();
    assert_eq!(
        args[3..12],
        [
            "configure",
            "a b",
            "configure",
            "",
            "configure",
            "edits",
            "make",
            "V=$(literal) *",
            "edits"
        ]
    );
    let stdenv = p
        .nix(&[
            "build",
            "--offline",
            "--no-link",
            "--print-out-paths",
            &format!("{pkgs}.stdenv"),
        ])
        .text();
    let shell = p
        .nix(&[
            "build",
            "--no-link",
            "--print-out-paths",
            &format!("{}^out", shell_drv()),
        ])
        .text();
    // Run the `set` builtin as a second phase to inspect the adapter's arrays.
    let vars = Command::new(Path::new(&shell).join("bin/bash"))
        .args(&args)
        .current_dir(p.dir.path())
        .env_clear()
        .env("stdenv", stdenv)
        .env("NIX_BUILD_TOP", p.dir.path())
        .env("phases", "postPatch set")
        .env("out", p.path("out"))
        .env("name", "fixture")
        .text();
    for expected in [
        r#"configureFlagsArray=([0]="a b" [1]="" [2]="edits")"#,
        r#"makeFlagsArray=([0]="V=\$(literal) *")"#,
    ] {
        assert!(
            vars.lines().any(|l| l == expected),
            "missing {expected}: {:?}",
            vars.lines()
                .filter(|l| l.contains("FlagsArray="))
                .collect::<Vec<_>>()
        );
    }
    assert_eq!(p.read("space here/notes"), "$(literal)\n*\n");
    assert_eq!(p.read("space here/empty"), "");
}
fn shell_drv() -> String {
    interchange::pins("examples/compat/naktam.lock")["bash"]
        .strip_prefix("drv:")
        .unwrap()
        .to_owned()
}
fn copy_example(cli: &Path, pkgs: &str) {
    let p = Project::new(cli);
    let coreutils = p
        .nix(&[
            "eval",
            "--offline",
            "--raw",
            &format!("{pkgs}.coreutils.drvPath"),
        ])
        .text();
    let expr = cmd!(cli, "emit", "tests/copy.nk", "coreutils").text();
    let wrapped = p
        .nix(&[
            "eval",
            "--offline",
            "--raw",
            pkgs,
            "--apply",
            &format!("p: (({expr}) {{ inherit (p) coreutils; }}).default.drvPath"),
        ])
        .text();
    let registered = cmd!(
        cli,
        "add",
        "tests/copy.nk",
        format!("coreutils={coreutils}")
    )
    .json();
    assert_eq!(registered["default"], wrapped);
    let exe = p
        .nix(&[
            "build",
            "--no-link",
            "--print-out-paths",
            &format!("{wrapped}^out"),
        ])
        .text();
    symlink(exe, p.path("true")).unwrap();
    Command::new(p.path("true")).pass()
}

pub fn run(cli: &Path) {
    locks::run(cli);
    exports(cli);
    registration_cache(cli);
    let archive = cmd!(
        "nix",
        "flake",
        "archive",
        "--json",
        "--no-write-lock-file",
        "."
    )
    .json();
    let pkgs = format!(
        "path:{}#legacyPackages.x86_64-linux",
        s(&archive["inputs"]["nixpkgs"]["path"])
    );
    examples(cli, &pkgs);
    phase(cli, &pkgs);
    copy_example(cli, &pkgs);
    native::io(cli);
    corpus(cli);
    cmd!(
        env::current_exe().unwrap(),
        "catalog",
        "--cli",
        cli,
        "--verify"
    )
    .env("NIX_CONFIG", CONFIG)
    .pass();
    objects(cli);
}

pub fn objects(cli: &Path) {
    let mut p = Project::new(cli);
    p.config = DIRECT;
    p.intercept();
    objects::run(&p)
}
