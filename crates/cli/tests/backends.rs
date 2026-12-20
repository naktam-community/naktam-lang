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
    let native_packages = [
        "tree",
        "which",
        "lzip",
        "ed",
        "zlib",
        "libogg",
        "libpng",
        "libvorbis",
        "xxhash",
        "libdeflate",
    ];
    assert_eq!(
        nodes.len(),
        2 * (exports.len() - 1) + 1 + native_packages.len()
    );
    let runtime = nodes
        .iter()
        .position(|n| n["name"] == "naktam-runtime")
        .unwrap();
    assert!(
        nodes[runtime]["builder"]
            .as_array()
            .unwrap()
            .iter()
            .any(|p| p["Output"]["Input"] == "bash")
    );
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
        let builder = node(name)["builder"].as_array().unwrap();
        let native = native_packages.contains(&name.as_str());
        if native {
            let program = &nodes[builder[0]["Output"]["Node"].as_u64().unwrap() as usize];
            assert_eq!(program["name"], format!("{name}-builder"));
            assert!(
                program["builder"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|part| part["Output"]["Node"] == runtime)
            );
        }
        assert_eq!(
            builder.iter().any(|part| part["Output"]["Input"] == "bash"),
            !native
        );
        assert_eq!(node(name)["env"]["stdenv"].is_null(), native);
    }
    // Native builds should not fall back to configure, Make or genericBuild.
    let code = |name: &str| {
        let program = &nodes[node(name)["builder"][0]["Output"]["Node"].as_u64().unwrap() as usize];
        program["args"][0]
            .as_array()
            .unwrap()
            .iter()
            .map(|part| part["Literal"].as_str().unwrap())
            .collect::<String>()
    };
    let native_args = |name: &str| {
        let args: Vec<String> = node(name)["args"]
            .as_array()
            .unwrap()
            .iter()
            .map(|arg| {
                arg.as_array()
                    .unwrap()
                    .iter()
                    .map(|part| {
                        if let Some(text) = part["Literal"].as_str() {
                            text
                        } else if part["Output"] == node(name)["env"]["src"][0]["Output"] {
                            "<source>"
                        } else if part["Output"]["Node"] == runtime {
                            assert!(matches!(name, "ed" | "lzip" | "libpng"));
                            "<runtime>"
                        } else if name == "ed" {
                            assert_eq!(part["Output"], exports["lzip"]);
                            "<lzip>"
                        } else if name == "libvorbis" {
                            assert_eq!(part["Output"], exports["libogg"]);
                            "<ogg>"
                        } else {
                            assert!(matches!(name, "libdeflate" | "libpng"));
                            assert_eq!(part["Output"], exports["zlib"]);
                            "<zlib>"
                        }
                    })
                    .collect()
            })
            .collect();
        let source = code(name);
        assert_eq!(source.matches("ARG").count(), args.len() + 1); // one macro definition
        assert!(!source.contains("/nix/store/") && !source.contains(".tar."));
        assert!(args.iter().any(|a| a == "<source>"));
        assert!(!args.iter().any(|a| matches!(
            a.as_str(),
            "make" | "./configure" | "cmake" | "bash" | "-ec" | "substitute" | "substituteInPlace"
        )));
        args
    };
    let xxhash = native_args("xxhash");
    assert_eq!(xxhash.iter().filter(|a| *a == "-c").count(), 7);
    assert!(xxhash.iter().any(|a| a == "-rpath"));
    assert!(!xxhash.iter().any(|a| a == "ar"));
    let deflate = native_args("libdeflate");
    assert_eq!(deflate.iter().filter(|a| *a == "-fPIC").count(), 10);
    assert_eq!(
        deflate
            .iter()
            .filter(|a| *a == "./programs/prog_util.c")
            .count(),
        1
    );
    assert_eq!(
        deflate
            .iter()
            .filter(|a| *a == "./programs/test_util.c")
            .count(),
        1
    );
    assert_eq!(
        deflate
            .iter()
            .filter(|a| *a == "./lib/x86/cpu_features.c")
            .count(),
        2
    );
    assert!(!deflate.iter().any(|a| a == "./lib/arm/cpu_features.c"));
    // The installed gzip program uses its own archive. Only test helpers and
    // the eight test cases can see the comparison library from zlib.
    let mut tests = Vec::new();
    let source = code("libdeflate");
    let mut data = deflate.as_slice();
    // In the generated function every ARG occurrence has exactly one data slot.
    for line in source.split_once("char **argv) {").unwrap().1.lines() {
        let (values, rest) = data.split_at(line.matches("ARG").count());
        data = rest;
        if !line.contains("run({") {
            continue;
        }
        if values[0] == "gcc" && values[1] == "-o" {
            assert!(values.iter().any(|a| a.ends_with("/lib/libdeflate.a")));
            assert_eq!(
                values.iter().any(|a| a == "<zlib>/lib/libz.a"),
                values[2] != "./libdeflate-gzip"
            );
        }
        if values[0].starts_with("./test_") {
            tests.push(values[0].as_str());
        }
    }
    assert!(data.is_empty());
    assert_eq!(
        tests,
        [
            "./test_checksums",
            "./test_custom_malloc",
            "./test_incomplete_codes",
            "./test_invalid_streams",
            "./test_litrunlen_overflow",
            "./test_overread",
            "./test_slow_decompression",
            "./test_trailing_bytes"
        ]
    );
    let tree = native_args("tree");
    assert_eq!(code("tree").matches("Pool pool").count(), 1);
    assert_eq!(tree.iter().filter(|a| *a == "-c").count(), 13);
    assert_eq!(tree.iter().filter(|a| *a == "cc").count(), 14);
    assert_eq!(code("tree").matches("write_bytes(output").count(), 1);
    let which = native_args("which");
    assert_eq!(which.iter().filter(|a| *a == "-std=gnu23").count(), 3);
    assert!(which.iter().any(|a| a == r#"-DVERSION="2.25""#));
    assert!(!which.iter().any(|a| a.contains("getopt")));
    for (name, driver, standard, version) in [
        ("lzip", "c++", "-std=gnu++20", "1.26"),
        ("ed", "cc", "-std=gnu23", "1.22.6"),
    ] {
        let args = native_args(name);
        assert_eq!(args.iter().filter(|a| *a == driver).count(), 9);
        assert_eq!(args.iter().filter(|a| *a == standard).count(), 8);
        assert_eq!(
            args.iter()
                .filter(|a| a.starts_with("-DPROGVERSION="))
                .count(),
            1
        );
        let test = args
            .iter()
            .position(|s| s == "<runtime>/checks/bash")
            .unwrap();
        assert_eq!(
            args[test..test + 6],
            [
                "<runtime>/checks/bash",
                "./testsuite/check.sh",
                "./testsuite",
                version,
                "PATH",
                "<runtime>/checks"
            ]
        );
        assert!(args[..test].windows(2).any(|a| a == [driver, "-o"]));
        assert_eq!(args[test + 7], format!("./bin/{name}"));
        if name == "ed" {
            assert_eq!(args[1], "--use-compress-program=<lzip>/bin/lzip");
            assert!(args.ends_with(&[
                "./red.in".into(),
                "./bin/red".into(),
                "./share/man/man1/ed.1.gz".into(),
                "./share/man/man1/red.1.gz".into()
            ]));
        }
    }
    let ogg = native_args("libogg");
    assert_eq!(ogg.iter().filter(|a| *a == "-fPIC").count(), 2);
    assert_eq!(ogg.iter().filter(|a| *a == "-D_V_SELFTEST").count(), 2);
    assert_eq!(ogg.iter().filter(|a| *a == "-shared").count(), 1);
    assert!(!ogg.iter().any(|a| a == "ar" || a == "cmake"));
    let zlib = native_args("zlib");
    assert_eq!(code("zlib").matches("Pool pool").count(), 1);
    assert_eq!(code("zlib").matches("pool.join()").count(), 1);
    assert_eq!(zlib.iter().filter(|a| *a == "-fPIC").count(), 15);
    assert_eq!(zlib.iter().filter(|a| *a == "ar").count(), 1);
    assert_eq!(zlib.iter().filter(|a| *a == "-shared").count(), 1);
    let png = native_args("libpng");
    let vorbis = native_args("libvorbis");
    for (args, dep, stem, count) in [(&png, "<zlib>", "z", 1), (&vorbis, "<ogg>", "ogg", 3)] {
        let pos = |s: &str| args.iter().position(|a| a == s).unwrap();
        assert!(pos("-fsyntax-only") < pos("-c"));
        assert!(args.contains(&format!("-I{dep}/include")));
        assert!(args.contains(&format!("{dep}/lib/lib{stem}.so")));
        assert_eq!(args.iter().filter(|a| *a == "-shared").count(), count);
        let metadata = pos("./nix-support/propagated-build-inputs");
        assert_eq!(args[metadata - 1], format!("{dep} "));
    }
    assert_eq!(png.iter().filter(|a| *a == "gawk").count(), 4);
    assert!(png.iter().any(|a| a == "--version-script"));
    let tests: std::collections::BTreeSet<_> = png
        .iter()
        .filter(|a| a.starts_with("./tests/"))
        .map(String::as_str)
        .collect();
    assert_eq!(tests.len(), 36);
    assert!(tests.contains("./tests/pngimage-full"));
    assert_eq!(
        png.iter().filter(|a| *a == "<runtime>/checks/bash").count(),
        36
    );
    for test in ["./test_sharedbook", "./test_vorbis"] {
        // Once as the compiler's output, then as a test command.
        assert_eq!(vorbis.iter().filter(|a| *a == test).count(), 2);
    }
}

#[test]
fn entire_catalog_needs_only_bash_and_stdenv() {
    let graph = |entry: &str, inputs: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../pkgs"))
            .env("PATH", "")
            .args(["graph", entry])
            .args(inputs)
            .output()
            .unwrap()
    };
    let result = graph("main.nk", &["bash", "stdenv"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let full: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(full["nodes"].as_array().unwrap().len(), 37);
    assert_eq!(full["outputs"].as_object().unwrap().len(), 14);
    for entry in ["tree.nk", "zlib.nk"] {
        let selected = graph(entry, &["bash", "stdenv"]);
        let graph: serde_json::Value = serde_json::from_slice(&selected.stdout).unwrap();
        // Importing the catalog must not force unrelated sources.
        assert_eq!(graph["nodes"].as_array().unwrap().len(), 4);
    }
    assert_eq!(graph("base.nk", &["bash", "stdenv"]).stdout, result.stdout);
    for only in ["bash", "stdenv"] {
        let result = graph("main.nk", &[only]);
        assert!(!result.status.success());
        assert!(String::from_utf8_lossy(&result.stderr).contains(r#"Requires ["bash", "stdenv"]"#));
    }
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
        "Linux.nk",
        "Runtime.nk",
        "ZlibRecipe.nk",
        "OggRecipe.nk",
        "Libtool.nk",
        "PngRecipe.nk",
        "VorbisRecipe.nk",
        "CMakeExport.nk",
        "DeflateRecipe.nk",
        "XxhashRecipe.nk",
        "naktam.lock",
    ] {
        std::fs::copy(root.join(file), dir.path().join(file)).unwrap();
    }
    let program = r#"!{ Src = "Sources.nk", N = "Native.nk", R = "Runtime.nk", Lib = "Std/Library.nk", CC = "Std/C.nk", T = "Std/Platform.nk", C = "Catalog.nk", S = "Stdenv.nk", P = "Phases.nk", Path = "Std/Path.nk" }
main = inputs => {
  tools = S.nativeTools inputs;
  runtime = S.runtime tools;
  z = S.buildLibrary runtime C.zlib;
  hello = S.build tools C.hello;
  ogg = S.buildLibrary runtime C.libogg;
  zstatic = S.staticLibrary z;
  zshared = S.sharedLibrary z;
  oggshared = S.sharedLibrary ogg;
  cross = CC.compiler (T.Linux T.AArch64) (Path.tool "cross-cc") CC.defaults;
  obj = CC.compile cross (CC.Unit Path.work "main");
  arm = CC.link cross (Path.executable Path.work "app") obj [] [];
  EXPR
}"#;
    for (expr, expected) in [
        ("S.buildNative tools.bash C.tree", "Runtime.Runtime"),
        (
            "(r : R.Runtime (T.Linux T.AArch64) []) => S.buildLibrary r C.zlib",
            "AArch64",
        ),
        (
            "(r : R.Runtime (T.Linux T.X86_64) []) => S.buildNative r C.tree",
            "Runtime.Runtime",
        ),
        ("override C.tree { executable = arm }", "AArch64"),
        ("S.native C.zlib.src C.tree.executable []", "Stdenv.Program"),
        (
            "S.nativeSource (C.gnum4 tools.bash).src",
            r#"Requires ["bzip2"]"#,
        ),
        (
            r#"N.check ["make"] (Path.file Path.work "tests") []"#,
            r#"Requires ["bash", "make"]"#,
        ),
        (
            "override C.lzip { executable = C.tree.executable }",
            "Std.C.Cxx",
        ),
        ("C.ed hello", r#"Artifact Stdenv.Program "lzip""#),
        ("C.libpng ogg", r#"Installed "zlib" "z""#),
        ("C.libdeflate (S.artifact z)", r#"Installed "zlib" "z""#),
        (r#"S.header z "absent.h""#, r#"Member "absent.h""#),
        (
            r#"(x : S.Installed "zlib" "z" ["zconf.h"] Lib.Both) => C.libpng x"#,
            r#"Requires ["zlib.h", "zconf.h"]"#,
        ),
        (
            r#"(x : S.Installed "zlib" "z" ["zlib.h"] Lib.Both) => C.libdeflate x"#,
            r#"Requires ["zlib.h", "zconf.h"]"#,
        ),
        (
            r#"(x : S.Installed "zlib" "other" ["zlib.h", "zconf.h"] Lib.Both) => C.libpng x"#,
            r#"Installed "zlib" "z""#,
        ),
        ("S.TestVersion tools.bash", "Path.Output"),
        ("C.gnum4 tools.stdenv", "Path.Executable"),
        (
            r#"(p : S.Installed "zlib" "z" ["zlib.h", "zconf.h"] Lib.Shared) => C.libdeflate p"#,
            "cannot establish evidence",
        ),
        (
            "override C.xxhash { suites = (C.libdeflate z).suites }",
            "Std.Library.Shared",
        ),
        (
            "override C.xxhash { exports = (C.libdeflate z).exports }",
            "Std.Library.Shared",
        ),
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
        (r#"P.CMake tools.stdenv ".." []"#, "Phases.CMakeTool"),
        ("P.cmakeTool inputs", r#"Member "cmake""#),
        ("S.Link hello", "Artifact Stdenv.Library"),
        ("S.Link (S.output (S.artifact ogg))", "found Drv"),
        (
            "override C.lzip { src = C.hello.src }",
            r#"NativeSource Stdenv.Program "lzip""#,
        ),
        (
            r#"(p : S.Installed "zlib" "z" ["zlib.h", "zconf.h"] Lib.Static) => C.libpng p"#,
            "cannot establish evidence",
        ),
        (
            r#"override (S.plan Src.libpng) { checks = S.TestVersion (Path.bin Path.output "libz") }"#,
            "Checks Stdenv.Library",
        ),
        (
            r#"(cmake : P.CMakeTool) => P.CMake cmake ".." [{ key = "X", enabled = "yes" }]"#,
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
