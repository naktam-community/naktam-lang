use std::process::{Command, Output};

// Verification, graph lowering and Nix emission must work without Nix on PATH.
fn run(cmd: &str, source: &str, args: &[&str]) -> Output {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("main.nk"), source).unwrap();
    Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(dir.path())
        .env("PATH", "")
        .args([cmd, "main.nk"])
        .args(args)
        .output()
        .unwrap()
}

fn reject(cmd: &str, source: &str, args: &[&str], message: &str) {
    let result = run(cmd, source, args);
    let error = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success() && result.stdout.is_empty());
    assert!(error.contains(message), "{cmd}: {error}");
}

#[test]
fn both_backends_fail_before_touching_the_store_or_emitting_code() {
    for cmd in ["emit", "add", "build"] {
        reject(
            cmd,
            "main : Nat\nmain = True",
            &[],
            "main.nk:2:8: Type mismatch",
        );
        reject(
            cmd,
            "discard : {a : Type} -> a -> Nat\ndiscard = x => 0\np : 0 === 0\np = Refl\nmain = discard p",
            &[],
            "main.nk:5:1: core check failed:",
        );
        reject(
            cmd,
            "main = { default = 1 }",
            &[],
            "default is not a derivation",
        );
        reject(
            cmd,
            r#"main = { default = drv { name = "bad.drv", system = "x", builder = "x", args = [] } }"#,
            &[],
            "invalid derivation name",
        );
    }
}

#[test]
fn passthrough_needs_no_nodes_and_keeps_the_checked_input_set() {
    let source = "main = pkgs => { default = pkgs.tool }";
    let result = run("emit", source, &["unused", "tool"]);
    assert!(result.status.success(), "{:?}", result.stderr);
    let nix = String::from_utf8(result.stdout).unwrap();
    assert!(nix.contains(r#"builtins.attrNames inputs == [ "tool" "unused" ]"#));
    assert!(nix.contains(r#""default" = inputs."tool".out;"#));
    assert!(!nix.contains("builtins.derivation"));
    assert_eq!(
        nix.as_bytes(),
        run("emit", source, &["tool", "unused"]).stdout
    );
    reject(
        "build",
        source,
        &["tool", "--output", "other"],
        "unknown output `other`",
    );
    reject(
        "build",
        source,
        &["tool=nixpkgs#hello"],
        "expected tool=/nix/store/",
    );
    reject("emit", source, &["tool=path"], "emit takes input names");
}

#[test]
fn project_defaults_and_overrides_work_without_store_access() {
    let dir = tempfile::tempdir().unwrap();
    let project = dir.path().join("project");
    std::fs::create_dir(&project).unwrap();
    let lock = project.join("naktam.lock");
    let pins = include_str!("../../../examples/naktam.lock");
    std::fs::write(&lock, pins).unwrap();
    std::fs::write(dir.path().join("naktam.lock"), "invalid parent lock").unwrap();
    std::fs::write(
        project.join("main.nk"),
        "main = pkgs => { default = pkgs.hello }",
    )
    .unwrap();
    let run = |cwd: &std::path::Path, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(cwd)
            .env("PATH", "")
            .args(args)
            .output()
            .unwrap()
    };
    let default = run(&project, &["emit"]);
    assert!(default.status.success(), "{:?}", default.stderr);
    assert_eq!(
        default.stdout,
        run(dir.path(), &["emit", "project/main.nk"]).stdout
    );
    assert!(
        !String::from_utf8(default.stdout)
            .unwrap()
            .contains("/nix/store/")
    );
    assert!(
        !run(&project, &["check", "main.nk", "bash"])
            .status
            .success()
    );
    assert!(run(&project, &["check"]).status.success());

    // Failed validation, including a missing nix executable, cannot replace pins.
    for args in [
        vec!["lock"],
        vec!["lock", "bad=../bad.drv"],
        vec!["lock", pins.lines().nth(1).unwrap()],
    ] {
        assert!(!run(&project, &args).status.success());
        assert_eq!(std::fs::read_to_string(&lock).unwrap(), pins);
    }
    for bad in [
        "# naktam.lock v2\n".to_owned(),
        format!("{pins}{}\n", pins.lines().nth(1).unwrap()),
        format!("{pins}oops=./file.drv\n"),
    ] {
        std::fs::write(&lock, bad).unwrap();
        let failed = run(&project, &["check"]);
        assert!(!failed.status.success());
        assert!(String::from_utf8_lossy(&failed.stderr).contains("naktam.lock"));
        assert!(
            run(&project, &["check", "main.nk", "hello"])
                .status
                .success()
        );
    }
}

#[test]
fn ported_packages_use_sources_and_share_their_dependencies_offline() {
    let result = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../pkgs"))
        .env("PATH", "")
        .arg("graph")
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    let exports = graph["outputs"].as_object().unwrap();
    let nodes = graph["nodes"].as_array().unwrap();
    let node = |name: &str| &nodes[exports[name]["Node"].as_u64().unwrap() as usize];
    assert_eq!(exports["default"], exports["hello"]);
    assert_eq!(nodes.len(), 2 * (exports.len() - 1));
    let mut sources = std::collections::BTreeSet::new();
    for name in exports.keys().filter(|k| *k != "default") {
        let src = node(name)["env"]["src"][0]["Output"]["Node"]
            .as_u64()
            .unwrap() as usize;
        assert!(sources.insert(src));
        let fetch = &nodes[src];
        assert_eq!(fetch["builder"][0]["Literal"], "builtin:fetchurl");
        assert!(fetch["sha256"].as_str().unwrap().starts_with("sha256-"));
        let url: String = fetch["env"]["url"]
            .as_array()
            .unwrap()
            .iter()
            .map(|part| part["Literal"].as_str().unwrap())
            .collect();
        assert!(url.starts_with("https://"));
        let cmake = node(name)["env"]["nativeBuildInputs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|part| part["Output"]["Input"] == "cmake");
        assert_eq!(cmake, matches!(name.as_str(), "libdeflate" | "xxhash"));
    }
    // Native builds should not fall back to configure, Make or genericBuild.
    let native_args = |name: &str| {
        let args: Vec<String> = node(name)["args"]
            .as_array()
            .unwrap()
            .iter()
            .map(|arg| {
                arg.as_array()
                    .unwrap()
                    .iter()
                    .map(|part| part["Literal"].as_str().unwrap())
                    .collect()
            })
            .collect();
        assert!(!args[1].contains("genericBuild"));
        assert!(!args.iter().any(|a| a == "make" || a == "./configure"));
        args
    };
    let tree = native_args("tree");
    assert_eq!(tree.iter().filter(|a| *a == "spawn").count(), 13);
    assert_eq!(tree.iter().filter(|a| *a == "-c").count(), 13);
    assert_eq!(tree.iter().filter(|a| *a == "cc").count(), 14);
    assert_eq!(tree.iter().filter(|a| *a == "install").count(), 2);
    let ogg = native_args("libogg");
    assert_eq!(ogg.iter().filter(|a| *a == "spawn").count(), 2);
    assert_eq!(ogg.iter().filter(|a| *a == "-D_V_SELFTEST").count(), 2);
    assert_eq!(ogg.iter().filter(|a| *a == "-shared").count(), 1);
    assert!(!ogg.iter().any(|a| a == "ar" || a == "cmake"));
    let zlib = native_args("zlib");
    assert_eq!(zlib.iter().filter(|a| *a == "spawn").count(), 15);
    assert_eq!(zlib.iter().filter(|a| *a == "join").count(), 1);
    assert_eq!(zlib.iter().filter(|a| *a == "-fPIC").count(), 15);
    assert_eq!(zlib.iter().filter(|a| *a == "ar").count(), 1);
    assert_eq!(zlib.iter().filter(|a| *a == "-shared").count(), 1);
    for (name, field, dep) in [
        ("ed", "nativeBuildInputs", "lzip"),
        ("libpng", "propagatedBuildInputs", "zlib"),
        ("libdeflate", "buildInputs", "zlib"),
        ("libvorbis", "propagatedBuildInputs", "libogg"),
    ] {
        let deps: Vec<_> = node(name)["env"][field]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|part| part.get("Output"))
            .collect();
        assert_eq!(deps, [&exports[dep]]);
    }
}

#[test]
fn base_catalog_needs_only_bash_and_stdenv() {
    let graph = |entry: &str| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../pkgs"))
            .env("PATH", "")
            .args(["graph", entry, "bash", "stdenv"])
            .output()
            .unwrap()
    };
    let result = graph("base.nk");
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let base: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(base["nodes"].as_array().unwrap().len(), 22);
    let exports = base["outputs"].as_object().unwrap();
    assert_eq!(exports.len(), 12);
    assert!(exports.contains_key("libogg") && exports.contains_key("libvorbis"));
    assert_eq!(exports["default"], exports["hello"]);
    assert!(exports.contains_key("libpng") && exports.contains_key("ed"));
    let result = graph("main.nk");
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains(r#"Requires ["bash", "stdenv", "cmake"]"#)
    );
}

#[test]
fn package_roles_and_tool_identities_are_checked_before_lowering() {
    let dir = tempfile::tempdir().unwrap();
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../pkgs");
    for file in [
        "Catalog.nk",
        "Stdenv.nk",
        "Sources.nk",
        "Phases.nk",
        "Native.nk",
        "ZlibRecipe.nk",
        "OggRecipe.nk",
        "CMakeExport.nk",
        "naktam.lock",
    ] {
        std::fs::copy(root.join(file), dir.path().join(file)).unwrap();
    }
    let program = r#"!{ Lib = "Std/Library.nk", CC = "Std/C.nk", T = "Std/Platform.nk", C = "Catalog.nk", S = "Stdenv.nk", P = "Phases.nk", Path = "Std/Path.nk" }
main = inputs => {
  tools = S.nativeTools inputs;
  cmake = P.cmakeTool inputs;
  z = S.buildLibrary tools C.zlib;
  hello = S.build tools C.hello;
  ogg = S.buildLibrary tools C.libogg;
  zstatic = S.staticLibrary z;
  zshared = S.sharedLibrary z;
  oggshared = S.sharedLibrary ogg;
  cross = CC.compiler (T.Linux T.AArch64) (Path.tool "cross-cc") CC.defaults;
  obj = CC.compile cross (CC.Unit Path.work "main");
  arm = CC.link cross (Path.executable Path.work "app") obj [] [];
  EXPR
}"#;
    for (expr, expected) in [
        ("override C.tree { executable = arm }", "AArch64"),
        ("S.native C.zlib.src C.tree.executable []", "Stdenv.Program"),
        ("C.ed hello", r#"Artifact Stdenv.Program "lzip""#),
        ("C.libpng ogg", r#"Installed "zlib" "z""#),
        (
            "C.libdeflate cmake (S.artifact z)",
            r#"Installed "zlib" "z""#,
        ),
        (r#"S.header z "absent.h""#, r#"Member "absent.h""#),
        (
            r#"(x : S.Installed "zlib" "z" ["zconf.h"] Lib.Both) => C.libpng x"#,
            r#"Requires ["zlib.h", "zconf.h"]"#,
        ),
        (
            r#"(x : S.Installed "zlib" "z" ["zlib.h"] Lib.Both) => C.libdeflate cmake x"#,
            r#"Requires ["zlib.h", "zconf.h"]"#,
        ),
        (
            r#"(x : S.Installed "zlib" "other" ["zlib.h", "zconf.h"] Lib.Both) => C.libpng x"#,
            r#"Installed "zlib" "z""#,
        ),
        ("S.TestVersion tools.bash", "Path.Output"),
        ("C.gnum4 tools.stdenv", "Path.Executable"),
        ("C.libdeflate tools.stdenv z", "Phases.CMakeTool"),
        ("S.staticLibrary ogg", "cannot establish evidence"),
        (
            r#"(p : S.Installed "libogg" "ogg" ["ogg/config_types.h", "ogg/ogg.h", "ogg/os_types.h"] Lib.Static) => C.libvorbis p"#,
            "cannot establish evidence",
        ),
        (
            r#"(p : S.Installed "x" "x" [] Lib.Static) => S.sharedLibrary p"#,
            "cannot establish evidence",
        ),
        (
            "override C.libogg { products = C.zlib.products }",
            "Std.Library.Shared",
        ),
        (
            "C.libvorbis (S.artifact ogg)",
            r#"Installed "libogg" "ogg""#,
        ),
        (
            r#"(p : S.Installed "libogg" "ogg" ["ogg/ogg.h", "ogg/os_types.h"] Lib.Shared) => C.libvorbis p"#,
            r#""ogg/config_types.h""#,
        ),
        ("C.xxhash tools.bash", "Phases.CMakeTool"),
        ("S.Link hello", "Artifact Stdenv.Library"),
        ("S.Link (S.output (S.artifact ogg))", "found Drv"),
        (
            "override C.lzip { src = C.hello.src }",
            r#"Source Stdenv.Program "lzip""#,
        ),
        (
            r#"override (C.xxhash cmake) { checks = S.TestVersion (Path.bin Path.output "libz") }"#,
            "Checks Stdenv.Library",
        ),
        (
            r#"P.CMake cmake ".." [{ key = "X", enabled = "yes" }]"#,
            "expected Bool",
        ),
    ] {
        std::fs::write(dir.path().join("main.nk"), program.replace("EXPR", expr)).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(dir.path())
            .env("PATH", "")
            .arg("check")
            .output()
            .unwrap();
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && error.contains(expected),
            "{expr}: {error}"
        );
    }
}

#[test]
fn fixed_outputs_require_canonical_context_free_sha256() {
    let src = r#"!{ B = "Std/Build.nk" }
main = { default = B.fetchurl "source" "https://example.org/s" "sha256-DV9gFUOC/uELEUocNOeF2LH0kgc64tOm97FHaHs2aqA=" }"#;
    let emitted = run("emit", src, &[]);
    assert!(emitted.status.success());
    let nix = String::from_utf8(emitted.stdout).unwrap();
    assert!(nix.contains(r#"outputHashMode = "flat";"#));
    assert!(nix.contains(r#"outputHashAlgo = "sha256";"#));
    for cmd in ["graph", "emit", "add", "build"] {
        for invalid in [
            src.replace("sha256-", "sha512-"),
            src.replace("DV9g", "!V9g"),
            src.replace("aqA=", "aqB="),
            src.replace("aqA=", "aqA"),
        ] {
            reject(cmd, &invalid, &[], "canonical SHA-256 SRI");
        }
        reject(
            cmd,
            r#"!{ B = "Std/Build.nk" }
main = p => { default = B.fetchurl "source" "url" p.hash.out }"#,
            &["hash"],
            "context-free text",
        );
    }
    reject(
        "check",
        r#"main = drv { name = "x", system = "x", builder = "x", args = [], sha256 = 1 }"#,
        &[],
        "expected Text",
    );
    reject(
        "check",
        r#"main = drv { name = "x", system = "x", builder = "x", args = [], env = { outputHash = "x" } }"#,
        &[],
        "reserved environment",
    );
}
