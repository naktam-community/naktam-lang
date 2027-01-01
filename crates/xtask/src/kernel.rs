//! The production kernel must not depend on frontend or execution code.
use super::*;

fn packages(tree: &str) -> BTreeSet<&str> {
    tree.lines()
        .filter_map(|line| line.split_whitespace().next())
        .collect()
}

pub fn boundary() {
    let tree = || {
        cmd!(
            "cargo",
            "tree",
            "--locked",
            "-p",
            "naktam-kernel",
            "--no-default-features",
            "--edges",
            "normal,build",
            "--prefix",
            "none"
        )
    };
    let direct = tree().args(["--depth", "1"]).text();
    let (_, dependencies) = direct.split_once('\n').unwrap();
    assert_eq!(
        packages(dependencies),
        BTreeSet::from(["anyhow", "naktam-core", "num-bigint"])
    );
    let all = tree().text();
    let local = packages(&all)
        .into_iter()
        .filter(|name| name.starts_with("naktam-"))
        .collect::<BTreeSet<_>>();
    assert_eq!(
        local,
        BTreeSet::from(["naktam-core", "naktam-kernel", "naktam-syntax"])
    );
    let features = cmd!(
        "cargo",
        "tree",
        "--locked",
        "--workspace",
        "--edges",
        "normal,build",
        "--prefix",
        "none",
        "--format",
        "{p}:{f}"
    )
    .text();
    let kernel = features
        .lines()
        .filter(|line| line.starts_with("naktam-kernel "))
        .collect::<Vec<_>>();
    assert!(!kernel.is_empty());
    assert!(
        !kernel.iter().any(|line| line.contains("test-support")),
        "kernel test probes selected in production: {kernel:?}"
    );
    cmd!(
        "cargo",
        "test",
        "--locked",
        "-p",
        "naktam-kernel",
        "--no-default-features"
    )
    .pass();
}

pub fn format() {
    cmd!("cargo", "fmt", "--all", "--", "--check").pass();
    // These files are compiled outside the normal module tree.
    let mut files = fs::read_dir("crates/eval/src/residual")
        .unwrap()
        .map(|file| file.unwrap().path())
        .filter(|p| p.extension().is_some_and(|ext| ext == "rs"))
        .collect::<Vec<_>>();
    assert!(!files.is_empty());
    files.push(PathBuf::from("crates/cli/tests/standin/main.rs"));
    files.sort();
    cmd!("rustfmt", "--edition", "2024", "--check")
        .args(files)
        .pass();
}
