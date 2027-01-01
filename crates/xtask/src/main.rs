//! Development tasks, run from the workspace root. Never linked into naktam.
use anyhow::{Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    time::Instant,
};
use tempfile::tempdir;

macro_rules! cmd {
    ($program:expr $(, $arg:expr)* $(,)?) => {{
        let mut c = Command::new($program);
        $(c.arg($arg);)*
        c
    }};
}
mod bench;
mod catalog;
mod dynamic;
mod interchange;
mod native;
mod projects;
mod review;
mod store;

trait Run {
    fn pass(&mut self);
    fn checked(&mut self) -> Output;
    fn text(&mut self) -> String;
    fn json(&mut self) -> Value;
    fn input(&mut self, data: &[u8]) -> String;
}

fn success(cmd: &Command, o: Output) -> Output {
    assert!(
        o.status.success(),
        "{cmd:?} ({})\n{}{}",
        o.status,
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    o
}

impl Run for Command {
    fn pass(&mut self) {
        let status = self.status().unwrap_or_else(|e| panic!("{self:?}: {e}"));
        assert!(status.success(), "{self:?}: {status}")
    }

    fn checked(&mut self) -> Output {
        let output = self.output().unwrap_or_else(|e| panic!("{self:?}: {e}"));
        success(self, output)
    }

    fn text(&mut self) -> String {
        String::from_utf8(self.checked().stdout)
            .unwrap()
            .trim_end()
            .to_owned()
    }

    fn json(&mut self) -> Value {
        serde_json::from_slice(&self.checked().stdout).unwrap()
    }

    fn input(&mut self, data: &[u8]) -> String {
        let mut child = self
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(data).unwrap();
        String::from_utf8(success(self, child.wait_with_output().unwrap()).stdout)
            .unwrap()
            .trim_end()
            .to_owned()
    }
}

fn s(v: &Value) -> &str {
    v.as_str()
        .unwrap_or_else(|| panic!("expected string, got {v}"))
}

fn arr(v: &Value) -> &[Value] {
    v.as_array()
        .unwrap_or_else(|| panic!("expected array, got {v}"))
}

fn obj(v: &Value) -> &serde_json::Map<String, Value> {
    v.as_object()
        .unwrap_or_else(|| panic!("expected object, got {v}"))
}

fn strings(v: &Value) -> Vec<&str> {
    arr(v).iter().map(s).collect()
}

fn read(path: impl AsRef<Path>) -> String {
    fs::read_to_string(path.as_ref()).unwrap_or_else(|e| panic!("{}: {e}", path.as_ref().display()))
}

fn load(path: impl AsRef<Path>) -> Value {
    serde_json::from_str(&read(path)).unwrap()
}

fn base(path: &str) -> &str {
    path.rsplit('/').next().unwrap()
}

fn write(path: impl AsRef<Path>, data: impl AsRef<[u8]>) {
    fs::write(path, data).unwrap()
}

fn copy(src: impl AsRef<Path>, dst: impl AsRef<Path>) {
    cmd!("cp", "-R", src.as_ref(), dst.as_ref()).pass()
}

fn median(mut times: Vec<f64>) -> f64 {
    times.sort_by(f64::total_cmp);
    (times[(times.len() - 1) / 2] + times[times.len() / 2]) / 2.
}

struct Args(Vec<String>);
impl Args {
    fn flag(&mut self, name: &str) -> bool {
        if let Some(i) = self.0.iter().position(|v| v == name) {
            self.0.remove(i);
            true
        } else {
            false
        }
    }

    fn take(&mut self, name: &str) -> Option<String> {
        let i = self.0.iter().position(|v| v == name)?;
        self.0.remove(i);
        assert!(i < self.0.len(), "missing value for {name}");
        Some(self.0.remove(i))
    }

    fn many(&mut self, name: &str) -> Vec<String> {
        let mut v = vec![];
        while let Some(x) = self.take(name) {
            v.push(x)
        }
        v
    }

    fn required(&mut self, name: &str) -> String {
        self.take(name).unwrap_or_else(|| panic!("missing {name}"))
    }

    fn number(&mut self, name: &str, default: usize) -> usize {
        self.take(name)
            .map(|s| s.parse().expect("expected integer"))
            .unwrap_or(default)
    }

    fn runs(&mut self, default: usize) -> usize {
        let n = self.number("--runs", default);
        assert!(n > 0, "--runs must be positive");
        n
    }

    fn done(&self) {
        assert!(self.0.is_empty(), "unexpected arguments: {:?}", self.0)
    }

    fn cli(&mut self, release: bool) -> PathBuf {
        if let Some(v) = self.take("--cli") {
            return PathBuf::from(v).canonicalize().unwrap();
        }
        build(release)
    }
}

fn build(release: bool) -> PathBuf {
    let mut c = cmd!("cargo", "build", "--locked", "-p", "naktam-cli");
    if release {
        c.arg("--release");
    }
    c.pass();
    let mut path = env::current_exe().unwrap();
    path.pop();
    if release {
        path.pop();
        path.push("release");
    }
    path.join("naktam")
}

fn formal() {
    for args in [
        &["build"][..],
        &["env", "lean", "-DwarningAsError=true", "Audit.lean"],
        &[
            "env",
            "lean",
            "-DwarningAsError=true",
            "../tests/formal/Regression.lean",
        ],
    ] {
        Command::new("lake").args(args).current_dir("formal").pass()
    }
}

fn crosscheck() {
    formal();
    let f = tempfile::NamedTempFile::new().unwrap();
    for args in [
        "naktam-verify --lib kernel::crosscheck::emit_formal_cases -- --ignored --exact",
        "naktam-cli --test core formal_ -- --test-threads=1",
    ] {
        cmd!("cargo", "test", "--locked", "-p")
            .args(args.split_whitespace())
            .env("NAKTAM_FORMAL_CASES", f.path())
            .pass()
    }
    cmd!(
        "lake",
        "env",
        "lean",
        "-DwarningAsError=true",
        "--run",
        "../tests/formal/Crosscheck.lean",
        f.path()
    )
    .current_dir("formal")
    .pass()
}

fn cli_tests(args: &str) {
    cmd!("cargo", "test", "--locked", "-p", "naktam-cli", "--test")
        .args(args.split_whitespace())
        .pass()
}

fn integration() {
    let cli = build(false);
    // Both binaries are in Cargo's debug profile, including with a custom target directory.
    let task = cli.with_file_name("xtask");
    for script in ["tests/integration.sh", "tests/objects.sh"] {
        cmd!("bash", script, &cli, &task).pass()
    }
}

fn test() {
    cmd!("cargo", "test", "--locked", "--workspace").pass();
    integration()
}

fn suite(name: &str) -> Result<()> {
    match name {
        "test" => test(),
        "integration" => integration(),
        "formal" => formal(),
        "crosscheck" => crosscheck(),
        "kernel-boundary" => cmd!("bash", "tests/kernel.sh").pass(),
        "verify" => {
            test();
            suite("kernel-boundary")?;
            crosscheck();
            cmd!("cargo", "fmt", "--all", "--", "--check").pass();
            cmd!(
                "bash",
                "-c",
                "rustfmt --edition 2024 --check crates/eval/src/residual/*.rs"
            )
            .pass()
        }
        "compiler-equivalence" => cmd!(
            "cargo",
            "test",
            "--locked",
            "-p",
            "naktam-cli",
            "--test",
            "build",
            "--",
            "--test-threads=1"
        )
        .env("NAKTAM_IMAGE_CACHE", "0")
        .pass(),
        "test-projects" => cli_tests(
            "projects --test packages --test package_check --test package_workspace --test package_system --test package_diff",
        ),
        "test-frozen" => cli_tests("frozen"),
        "test-staging" => {
            cli_tests("staging");
            cli_tests("build -- known_persistence_ persistence_keeps_captures_ versioned_data_")
        }
        "test-composition" => {
            cli_tests("composition");
            cli_tests("build -- named_collection_ named_selection_");
            cli_tests("backends -- catalog_graph_ catalog_substitutions_")
        }
        "test-review" => {
            cli_tests("review");
            let cli = build(false);
            review::test(&cli)?;
            review::scale(&cli, 32, 1)
        }
        "offline" => {
            for task in [
                "test-staging",
                "test-composition",
                "test-review",
                "test-frozen",
                "test-projects",
            ] {
                suite(task)?
            }
        }
        "test-dynamic" => {
            let cli = build(false);
            dynamic::probe(false, false, false);
            dynamic::probe(true, false, false);
            store::run(&cli, "modules");
            store::run(&cli, "documents")
        }
        _ => bail!("unknown command {name}; see cargo xtask help"),
    }
    Ok(())
}

fn main() -> Result<()> {
    let mut args = env::args().skip(1);
    let task = args.next().unwrap_or_else(|| "help".into());
    let mut a = Args(args.collect());
    if a.0 == ["--help"] || a.0 == ["-h"] {
        print!("{}", include_str!("../help.txt"));
        return Ok(());
    }
    match task.as_str() {
        "help" | "--help" | "-h" => print!("{}", include_str!("../help.txt")),
        "fixture" => interchange::check(&a.0),
        "worker" => native::worker(&a.0),
        "io" => {
            let cli = a.cli(false);
            a.done();
            native::io(&cli)
        }
        "native-independence" => {
            let cli = a.cli(false);
            a.done();
            native::independent(&cli)
        }
        "review-scope" => {
            let [candidate] = &a.0[..] else {
                bail!("expected a candidate or --test")
            };
            let cli = build(false);
            if candidate == "--test" {
                review::test(&cli)?
            } else {
                review::scope(&cli, Path::new(candidate))?
            }
        }
        "bench-review" => {
            let n = a.number("--size", 2048);
            let runs = a.runs(3);
            let cli = a.cli(false);
            a.done();
            review::scale(&cli, n, runs)
        }
        "catalog" => catalog::run(a),
        "dynamic" => {
            let rpc = a.flag("--rpc");
            let single = a.flag("--single");
            let system = a.flag("--system");
            a.done();
            assert!(!(rpc && single));
            dynamic::probe(rpc, single, system)
        }
        "modules" | "documents" => {
            let cli = a.cli(false);
            a.done();
            store::run(&cli, &task)
        }
        "projects" | "unified" | "libraries" => projects::run(&task, a),
        "check-graphs"
        | "check-speed"
        | "editor-speed"
        | "import-scale"
        | "parallel"
        | "derivation-baseline"
        | "conversion-demand" => bench::run(&task, a),
        name => {
            a.done();
            suite(name)?
        }
    }
    Ok(())
}

fn which(name: &str) -> PathBuf {
    env::split_paths(&env::var_os("PATH").unwrap())
        .map(|p| p.join(name))
        .find(|p| p.is_file())
        .unwrap_or_else(|| panic!("missing tool {name}"))
        .canonicalize()
        .unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_options_keep_source_order() {
        let mut args = Args(
            [
                "--source",
                "a b.nk",
                "--runs",
                "1",
                "--source",
                "c.nk",
                "--reduced",
            ]
            .map(String::from)
            .into(),
        );
        assert_eq!(args.many("--source"), ["a b.nk", "c.nk"]);
        assert!(args.flag("--reduced"));
        assert_eq!(args.runs(3), 1);
        args.done();
    }

    #[test]
    fn median_handles_both_trial_counts() {
        assert_eq!(median(vec![3., 1., 2.]), 2.);
        assert_eq!(median(vec![9., 3., 1., 2.]), 2.5);
    }
}
