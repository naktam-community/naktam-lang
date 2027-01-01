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
    for cmd in ["graph", "inspect", "emit", "add", "build"] {
        reject(
            cmd,
            r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" } main = { default = tool }"#,
            &["tool"],
            "construction requires main : Build",
        );
        reject(
            cmd,
            "main : Nat\nmain = True",
            &[],
            "main.nk:2:8: Type mismatch",
        );
        reject(
            cmd,
            "discard : @{a : Type} -> a -> Nat\ndiscard = x => 0\np : 0 === 0\np = Refl\nmain = discard p",
            &[],
            "main.nk:5:1: core check failed:",
        );
        reject(
            cmd,
            "main = pure { default = 1 }",
            &[],
            "default is not a derivation",
        );
        reject(
            cmd,
            r#"!{ B = "Std/Build.nk" }
main = pure { default = B.allocate evidence { name = "bad.drv", system = "x", builder = "x", args = [] } }"#,
            &[],
            "invalid derivation name",
        );
    }
}

#[test]
fn passthrough_needs_no_nodes_and_keeps_the_checked_input_set() {
    let source = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" } main = pure { default = tool }"#;
    let result = run("emit", source, &["unused", "tool"]);
    assert!(result.status.success(), "{:?}", result.stderr);
    let nix = String::from_utf8(result.stdout).unwrap();
    assert!(nix.contains(r#"builtins.attrNames inputs == [ "tool" ]"#));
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
    let pins = include_str!("../../../examples/compat/naktam.lock");
    std::fs::write(&lock, pins).unwrap();
    std::fs::write(dir.path().join("naktam.lock"), "invalid parent lock").unwrap();
    std::fs::write(
        project.join("main.nk"),
        r#"!{ Object = "Std/Object.nk", hello : Object.ProducerRef = "hello" } main = pure { default = hello }"#,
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
        "# naktam.lock v4\n".to_owned(),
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
    assert_eq!(nodes.len(), 2 * (exports.len() - 1) + 1);
    let runtime = nodes
        .iter()
        .position(|n| n["name"] == "naktam-runtime")
        .unwrap();
    assert_eq!(nodes[runtime]["workspace"]["result"], "directory");
    assert!(
        nodes[runtime]["args"]
            .as_array()
            .unwrap()
            .iter()
            .any(|arg| arg
                .as_array()
                .unwrap()
                .iter()
                .any(|p| p["Output"]["Input"] == "bash"))
    );
    let source = |name: &str| {
        node(name)["workspace"]["operations"][0]["arguments"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|arg| arg.as_array().unwrap())
            .filter_map(|p| p["Output"]["Node"].as_u64())
            .find(|&i| !nodes[i as usize]["sha256"].is_null())
            .unwrap()
    };
    let mut sources = std::collections::BTreeSet::new();
    for name in exports.keys().filter(|k| *k != "default") {
        let src = source(name) as usize;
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
        assert_eq!(node(name)["builder"][0]["Literal"], "<native>");
        assert_eq!(node(name)["workspace"]["operations"][0]["op"], "run");
        assert_eq!(node(name)["workspace"]["deferred"], false);
        assert!(node(name)["env"]["stdenv"].is_null());
    }
    // Native builds should not fall back to configure, Make or genericBuild.
    let native_args = |name: &str| {
        let args: Vec<String> = node(name)["workspace"]["operations"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|operation| operation["arguments"].as_array().unwrap())
            .map(|arg| {
                arg.as_array()
                    .unwrap()
                    .iter()
                    .map(|part| {
                        if let Some(text) = part["Literal"].as_str() {
                            text
                        } else if part["Output"]["Node"] == source(name) {
                            "<source>"
                        } else if part["Output"]["Node"] == runtime {
                            assert!(matches!(name, "ed" | "lzip" | "libpng" | "hello"));
                            "<runtime>"
                        } else if name == "gnum4" {
                            assert_eq!(part["Output"]["Input"], "bash");
                            "<bash>"
                        } else if name == "ed" && part["Output"] == exports["gnused"] {
                            "<sed>"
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
                    .collect::<String>()
                    .replace("/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9", ".")
            })
            .collect();
        assert!(args.iter().any(|a| a == "<source>"));
        assert!(!args.iter().any(|a| matches!(
            a.as_str(),
            "make" | "./configure" | "cmake" | "bash" | "-ec" | "substitute" | "substituteInPlace"
        )));
        args
    };
    for (name, domain, count) in [
        ("hello", "hello", 46),
        ("gnused", "sed", 42),
        ("gnum4", "m4", 27),
    ] {
        let args = native_args(name);
        let pos = |s: &str| args.iter().position(|a| a == s).unwrap();
        assert!(pos("-fsyntax-only") < pos("./config.h"));
        assert!(pos("./config.h") < pos("-c"));
        assert!(pos("./lib/version-etc.c") < pos("--version"));
        assert!(pos("--version") < pos(&format!("./bin/{domain}")));
        assert!(args.contains(&format!("./share/info/{domain}.info")));
        assert!(args.contains(&format!("./share/man/man1/{domain}.1")));
        assert_eq!(
            args.iter()
                .filter(|a| a.ends_with(&format!("/LC_MESSAGES/{domain}.mo")))
                .count(),
            count
        );
        let header = args
            .iter()
            .find(|s| s.contains("#define PACKAGE "))
            .unwrap();
        assert!(header.contains(&format!("#define PACKAGE \"{domain}\"")));
        assert!(header.contains("#define ENABLE_NLS 1"));
        if name == "gnum4" {
            assert!(args.contains(&"--bzip2".into()));
            assert!(header.contains("#define SYSCMD_SHELL \"<bash>/bin/bash\""));
            assert!(args.contains(&"./share/info/m4.info-2".into()));
        }
    }
    // Every stage can see exactly the tools installed by its predecessors.
    for name in exports.keys().filter(|k| *k != "default") {
        let mut path = node(name)["env"]["PATH"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|part| part["Output"]["Node"].as_u64());
        if name != "bzip2" && name != "patchelf" {
            assert_eq!(path.next(), exports["patchelf"]["Node"].as_u64());
        }
        if name != "bzip2" {
            assert_eq!(path.next(), exports["bzip2"]["Node"].as_u64());
        }
        assert_eq!(path.next(), Some(runtime as u64));
        assert_eq!(path.next(), None);
    }
    let bz = native_args("bzip2");
    assert_eq!(bz[1], "--gzip");
    assert_eq!(bz.iter().filter(|a| *a == "cmp").count(), 6);
    let elf = native_args("patchelf");
    assert_eq!(elf[1], "--bzip2");
    assert!(elf.iter().any(|a| a == "-std=c++17"));
    for args in [bz, elf] {
        assert!(!args.iter().any(|a| a == "--shrink-rpath"));
        assert!(args.iter().any(|a| a == "strip"));
    }
    let xxhash = native_args("xxhash");
    assert_eq!(xxhash.iter().filter(|a| *a == "-c").count(), 7);
    assert!(xxhash.iter().any(|a| a.contains("-rpath")));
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
    let links: Vec<_> = deflate
        .split(|a| a == "gcc")
        .filter(|args| args.first().is_some_and(|s| s == "-o"))
        .collect();
    assert_eq!(links.len(), 11);
    for values in links {
        assert!(values.iter().any(|a| a.ends_with("/lib/libdeflate.a")));
        assert_eq!(
            values.iter().any(|a| a == "<zlib>/lib/libz.a"),
            values[1] != "./libdeflate-gzip"
        );
    }
    let tests = &deflate[deflate.len() - 8..];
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
    assert_eq!(tree.iter().filter(|a| *a == "-c").count(), 13);
    assert_eq!(tree.iter().filter(|a| *a == "cc").count(), 14);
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
            args[test..test + 4],
            [
                "<runtime>/checks/bash",
                "./testsuite/check.sh",
                "./testsuite",
                version
            ]
        );
        let suite = node(name)["workspace"]["operations"]
            .as_array()
            .unwrap()
            .iter()
            .find(|op| op["arguments"].to_string().contains("check.sh"))
            .unwrap();
        let path = suite["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .find(|b| b.to_string().contains("PATH"))
            .unwrap();
        assert!(path.to_string().contains("checks"));
        assert_eq!(
            path.as_array()
                .unwrap()
                .iter()
                .any(|p| p["Output"] == exports["gnused"]),
            name == "ed"
        );
        assert!(args[..test].windows(2).any(|a| a == [driver, "-o"]));
        assert_eq!(args[test + 4], format!("./bin/{name}"));
        if name == "ed" {
            assert_eq!(args[1], "--use-compress-program=<lzip>/bin/lzip");
            assert!(args.ends_with(&[
                "./bin/red".into(),
                "./red.in".into(),
                "./share/man/man1/red.1.gz".into(),
                "./share/man/man1/ed.1.gz".into()
            ]));
        }
    }
    let ogg = native_args("libogg");
    assert_eq!(ogg.iter().filter(|a| *a == "-fPIC").count(), 2);
    assert_eq!(ogg.iter().filter(|a| *a == "-D_V_SELFTEST").count(), 2);
    assert_eq!(ogg.iter().filter(|a| *a == "-shared").count(), 1);
    assert!(!ogg.iter().any(|a| a == "ar" || a == "cmake"));
    let zlib = native_args("zlib");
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
        assert_eq!(args[metadata + 1], format!("{dep} "));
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
fn catalog_requires_explicit_bootstrap_providers() {
    let graph = |entry: &str, inputs: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../pkgs"))
            .env("PATH", "")
            .args(["graph", entry])
            .args(inputs)
            .output()
            .unwrap()
    };
    let pins: Vec<_> = include_str!("../../../pkgs/naktam.lock")
        .lines()
        .filter_map(|line| line.split_once('=').map(|(name, _)| name))
        .collect();
    for removed in ["stdenv", "bzip2", "patchelf"] {
        assert!(!pins.contains(&removed));
    }
    let result = graph("main.nk", &pins);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let full: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(full["nodes"].as_array().unwrap().len(), 31);
    assert_eq!(full["outputs"].as_object().unwrap().len(), 16);
    for entry in ["tree.nk", "zlib.nk"] {
        let selected = graph(entry, &pins);
        let graph: serde_json::Value = serde_json::from_slice(&selected.stdout).unwrap();
        // Importing the catalog must not force unrelated sources.
        assert_eq!(graph["nodes"].as_array().unwrap().len(), 7);
    }
    for missing in [
        "compiler",
        "linker",
        "libc",
        "archive",
        "filesystem",
        "gzip",
    ] {
        let partial: Vec<_> = pins.iter().copied().filter(|k| *k != missing).collect();
        let result = graph("main.nk", &partial);
        assert!(!result.status.success());
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            error.contains(&format!("missing artifact input `{missing}`")),
            "{error}"
        );
    }
}

fn catalog_fixture() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../pkgs");
    for file in std::fs::read_dir(&root).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_some_and(|ext| ext == "nk") {
            std::fs::copy(&path, dir.path().join(path.file_name().unwrap())).unwrap();
        }
    }
    std::fs::copy(root.join("naktam.lock"), dir.path().join("naktam.lock")).unwrap();
    dir
}

#[test]
fn inspecting_catalog_metadata_does_not_request_downloads() {
    let dir = catalog_fixture();
    let entry = dir.path().join("metadata.nk");
    std::fs::write(
        &entry,
        r#"!{ B = "Std/Build.nk", S = "Stdenv.nk", Src = "Sources.nk" }
main = {
  name = S.version (S.nativeSource Src.zlib);
  pure { default = B.allocate evidence { name, system = "os", builder = "cmd", args = [] } }
}"#,
    )
    .unwrap();
    let g = graph(entry.to_str().unwrap(), &[]);
    assert_eq!(g["nodes"].as_array().unwrap().len(), 1);
    assert_eq!(g["nodes"][0]["builder"][0]["Literal"], "cmd");
}

#[test]
fn catalog_substitutions_share_sources_and_select_only_the_requested_provider() {
    // Both zlib jobs have the same display name. Follow the actual node
    // references, including the selection made by libdeflate's tests.
    for (entry, count, png, other) in [
        ("local", 32, "zlib-custom", "libdeflate"),
        ("shared", 31, "zlib", "libdeflate"),
        ("variants", 11, "zlib", "libpng-custom"),
    ] {
        let g = graph(&format!("pkgs/{entry}.nk"), &[]);
        let nodes = g["nodes"].as_array().unwrap();
        let exports = &g["outputs"];
        let node = |key: &str| &nodes[exports[key]["Node"].as_u64().unwrap() as usize];
        assert_eq!(nodes.len(), count, "{entry}");
        assert!(g.get("generator").is_none());
        let dependencies = |key: &str| {
            node(key)["args"]
                .as_array()
                .unwrap()
                .iter()
                .flat_map(|a| a.as_array().unwrap())
                .filter_map(|part| part["Output"]["Node"].as_u64())
                .collect::<std::collections::BTreeSet<_>>()
        };
        let second = if entry == "variants" {
            "zlib-custom"
        } else {
            "zlib"
        };
        for (consumer, expected) in [("libpng", png), (other, second)] {
            let deps = dependencies(consumer);
            for z in ["zlib", "zlib-custom"] {
                if let Some(id) = exports[z]["Node"].as_u64() {
                    assert_eq!(
                        deps.contains(&id),
                        z == expected,
                        "{entry}: {consumer} → {z}"
                    );
                }
            }
        }
        for z in ["zlib", "zlib-custom"] {
            if exports[z].is_null() {
                continue;
            }
            let opt = if entry == "shared" || z == "zlib-custom" {
                "-O2"
            } else {
                "-O3"
            };
            let commands = node(z)["workspace"]["operations"].as_array().unwrap();
            let pic = commands
                .iter()
                .filter(|cmd| {
                    cmd["arguments"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .any(|a| a[0]["Literal"] == "-fPIC")
                })
                .collect::<Vec<_>>();
            assert_eq!(pic.len(), 15);
            assert!(pic.iter().all(|cmd| {
                cmd["arguments"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|a| a[0]["Literal"] == opt)
            }));
        }
        if entry != "shared" {
            assert_ne!(exports["zlib"], exports["zlib-custom"]);
            assert_eq!(dependencies("zlib"), dependencies("zlib-custom"));
        }
        if entry == "variants" {
            let downloads = |key: &str| {
                dependencies(key)
                    .into_iter()
                    .filter(|&i| nodes[i as usize]["sha256"].is_string())
                    .collect::<Vec<_>>()
            };
            assert_eq!(downloads("libpng").len(), 1);
            assert_eq!(downloads("libpng"), downloads("libpng-custom"));
        }
    }
}

#[test]
fn foreign_products_keep_one_producer_and_exact_selections() {
    let dir = catalog_fixture();
    let src = r#"!{ Object = "Std/Object.nk", Z = "ZlibRecipe.nk", S = "Stdenv.nk", B = "Std/Build.nk" }
main = {
  api = S.interface "z" "1" ["zlib.h", "zconf.h"];
  keys = { headers = "dev", shared = "out", static = "archive" };
  outputs = ["out", "dev", "archive"];
  provider = Z.foreign api outputs keys;
  recipe = B.recipe "foreign" "x86_64-linux" "builder" [];
  z <- provider (B.allocate evidence (B.withOutputs outputs recipe));
  other <- provider (B.allocate evidence (B.withOutputs outputs (B.rename "other" recipe)));
  same = Z.fromStores api (Object.artifactRef (refStore z.shared)) (Object.artifactRef (refStore z.shared));
  pure (Exports [B.exportDrv "whole" z.drv, B.exportRef "shared" z.shared, B.exportRef "again" z.shared,
    B.exportRef "headers" z.headers, B.exportRef "static" z.static, B.exportRef "other" other.shared,
    B.exportRef "view" same.headers, B.exportRef "alias" same.shared])
}"#;
    let graph = |source: &str| {
        std::fs::write(dir.path().join("main.nk"), source).unwrap();
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(dir.path())
            .env("PATH", "")
            .arg("graph")
            .output()
            .unwrap()
    };
    let result = graph(src);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let g: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(g["nodes"].as_array().unwrap().len(), 2);
    let out = &g["outputs"];
    assert!(out["whole"]["Node"].is_number());
    for (key, name) in [("headers", "dev"), ("shared", "out"), ("static", "archive")] {
        assert_eq!(out[key]["Selected"]["drv"], out["whole"]);
        assert_eq!(out[key]["Selected"]["name"], name);
    }
    for key in ["again", "view", "alias"] {
        assert_eq!(out[key], out["shared"]);
    }
    assert_ne!(out["other"]["Selected"]["drv"], out["whole"]);
    let invalid = graph(&src.replace(
        "withOutputs outputs recipe",
        "withOutputs [\"out\", \"dev\"] recipe",
    ));
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("missing output `archive`"));
}

#[test]
fn package_roles_and_tool_identities_are_checked_before_lowering() {
    let dir = catalog_fixture();
    let program = r#"!{ Object = "Std/Object.nk",
  bash : Object.ProducerRef = "bash", compiler : Object.ProducerRef = "compiler", linker : Object.ProducerRef = "linker", libc : Object.ProducerRef = "libc",
  filesystem : Object.ProducerRef = "filesystem", archive : Object.ProducerRef = "archive", gzip : Object.ProducerRef = "gzip",
  xz : Object.ProducerRef = "xz", diffutils : Object.ProducerRef = "diffutils", gawk : Object.ProducerRef = "gawk", checkGrep : Object.ProducerRef = "checkGrep",
  Z = "ZlibRecipe.nk", Product = "Product.nk", Png = "PngRecipe.nk", Src = "Sources.nk",
  N = "Native.nk", Seed = "Seed.nk", Lib = "Std/Library.nk", CC = "Std/C.nk",
  T = "Std/Platform.nk", C = "Catalog.nk", S = "Stdenv.nk", P = "Phases.nk", Path = "Std/Path.nk" }
main = {
  inputs = { bash, compiler, linker, libc, filesystem, archive, gzip, xz, diffutils, gawk, checkGrep };
  tools = S.nativeTools inputs;
  bind (S.initial tools) (initial => bind (Seed.bzip2 initial) (bz => bind (Seed.patchelf bz.stage) (elf => {
  runtime = elf.stage;
  bind (S.library runtime C.zlib) (z => bind (S.program runtime C.hello) (hello =>
  bind (S.program runtime C.lzip) (lzip => bind (S.library runtime C.libogg) (ogg => {
  zstatic = Product.staticLibrary z.static;
  zshared = Product.sharedLibrary z.shared;
  oggshared = Product.sharedLibrary ogg.shared;
  api = S.interface "z" "1" ["zlib.h", "zconf.h"];
  cross = CC.compiler (T.Linux T.AArch64) (Path.tool "cross-cc") CC.defaults;
  obj = CC.compile cross (CC.Unit Path.work "main");
  arm = CC.link cross (Path.executable Path.work "app") obj [] [];
  pure (EXPR)
  }))))
  })))
}"#;
    for (expr, expected) in [
        ("S.program tools.bash C.tree", "Stdenv.Stage"),
        (
            "(r : S.Stage (T.Linux T.AArch64) []) => S.library r C.zlib",
            "AArch64",
        ),
        (
            "(r : S.Stage (T.Linux T.X86_64) []) => S.program r C.tree",
            "Stdenv.Stage",
        ),
        ("Seed.patchelf initial", "bzip2"),
        ("S.program bz.stage C.tree", "patchelf"),
        (
            "S.buildTool initial Src.patchelf C.tree.executable [] []",
            r#"Requires ["bzip2"]"#,
        ),
        ("override C.tree { executable = arm }", "AArch64"),
        ("S.native C.zlib.src C.tree.executable []", "Stdenv.Program"),
        (
            "override tools { linker = tools.compiler }",
            r#"Provider "linker""#,
        ),
        (
            "override tools { filesystem = tools.archive }",
            r#"Provider "filesystem""#,
        ),
        (
            r#"N.check ["make"] (Path.file Path.work "tests") []"#,
            r#"Requires ["bash", "make"]"#,
        ),
        (
            "override C.lzip { executable = C.tree.executable }",
            "Std.C.Cxx",
        ),
        ("C.ed hello", r#"Executable "lzip""#),
        ("C.ed lzip hello", r#"Executable "gnused""#),
        (
            "override C.defaults { zlib = C.libogg }",
            r#"Interface "z" "1""#,
        ),
        ("C.libpng ogg", r#"Headers "zlib""#),
        ("C.libdeflate z.drv", "found Drv"),
        (
            r#"Product.header z.headers "absent.h""#,
            r#"Member "absent.h""#,
        ),
        ("Png.recipe { shared = z.shared }", "headers"),
        ("Png.recipe inputs.compiler", "found Drv"),
        ("Product.staticLibrary z.shared", "Static"),
        ("Product.sharedLibrary z.static", "Shared"),
        (
            r#"Z.fromStores (S.interface "z" "1" ["zconf.h"])"#,
            "zlib.h",
        ),
        (
            r#"Z.fromStores (S.interface "z" "2" ["zlib.h", "zconf.h"])"#,
            "Interface",
        ),
        (
            r#"Z.fromStores (S.interface "other" "1" ["zlib.h", "zconf.h"])"#,
            "Interface",
        ),
        (
            r#"Z.split api ["out"] { headers = "dev", shared = "out" } inputs.libc"#,
            "Requires",
        ),
        (
            r#"Z.foreign api ["dev", "out"] { headers = "dev", shared = "out", static = "archive" } inputs.libc"#,
            "Requires",
        ),
        ("S.TestVersion tools.bash", "Path.Output"),
        ("C.gnum4 (Path.store inputs.libc)", "Path.Executable"),
        (
            "override C.xxhash { suites = (C.libdeflate z).suites }",
            "Std.Library.Shared",
        ),
        (
            "override C.xxhash { exports = (C.libdeflate z).exports }",
            "Std.Library.Shared",
        ),
        ("ogg.static", "static"),
        (
            "override C.libogg { products = C.zlib.products }",
            "Std.Library.Shared",
        ),
        ("C.libvorbis ogg.drv", "found Drv"),
        (
            r#"(p : Product.Library "libogg" "ogg" "0" ["ogg/ogg.h", "ogg/os_types.h"] Lib.Shared) => C.libvorbis p"#,
            r#""ogg/config_types.h""#,
        ),
        (
            r#"P.CMake (Path.store inputs.libc) ".." []"#,
            "Phases.CMakeTool",
        ),
        ("P.cmakeTool inputs", "expected Drv"),
        ("S.link hello.executable", "Shared"),
        ("S.link ogg.drv", "found Drv"),
        (
            "override C.lzip { src = C.hello.src }",
            r#"NativeSource Stdenv.Program "lzip""#,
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
main = pure { default = B.fetchurl "source" "https://example.org/s" "sha256-DV9gFUOC/uELEUocNOeF2LH0kgc64tOm97FHaHs2aqA=" }"#;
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
            r#"!{ Object = "Std/Object.nk", hash : Object.ProducerRef = "hash", B = "Std/Build.nk" }
main = pure { default = B.fetchurl "source" "url" hash.out }"#,
            &["hash"],
            "context-free text",
        );
    }
    reject(
        "check",
        r#"!{ B = "Std/Build.nk" }
main = B.allocate evidence { name = "x", system = "x", builder = "x", args = [], sha256 = 1 }"#,
        &[],
        "expected Text",
    );
    reject(
        "check",
        r#"!{ B = "Std/Build.nk" }
main = B.allocate evidence { name = "x", system = "x", builder = "x", args = [], env = { outputHash = "x" } }"#,
        &[],
        "reserved environment",
    );
}

#[cfg(unix)]
#[test]
fn image_reuse_is_independent_of_argv_but_not_code() {
    let dir = tempfile::tempdir().unwrap();
    let cache = dir.path().join("cache");
    let images = cache.join("naktam/images");
    let output = dir.path().join("binary");
    let build = |arg: &str, code: u32, enabled: bool| {
        let src = format!(
            r#"!{{ M = "Std/Machine.nk" }}
main = M.compile [] ["{arg}"] [M.run M.arg, M.ret (M.constant {code})]"#
        );
        std::fs::write(dir.path().join("main.nk"), src).unwrap();
        let result = Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(dir.path())
            .env("XDG_CACHE_HOME", &cache)
            .env("NAKTAM_IMAGE_CACHE", if enabled { "1" } else { "0" })
            .env("PATH", "")
            .args(["native", "--output", "binary"])
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(
            serde_json::from_slice::<Vec<String>>(&result.stdout).unwrap(),
            [arg]
        );
        std::fs::read(&output).unwrap()
    };
    let reference = build("uncached", 0, false);
    assert!(!images.exists());
    assert_eq!(reference, build("one", 0, true));
    assert_eq!(reference, build("another argument", 0, true));
    assert_eq!(std::fs::read_dir(&images).unwrap().count(), 1);
    assert_ne!(reference, build("one", 1, true));
    assert_eq!(std::fs::read_dir(&images).unwrap().count(), 2);
    for entry in std::fs::read_dir(&images).unwrap() {
        std::fs::write(entry.unwrap().path(), "truncated").unwrap();
    }
    assert_eq!(reference, build("recovered", 0, true));
}

#[test]
fn selected_build_checks_the_whole_program_but_forces_only_needed_recipes() {
    let source = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool" }
main = {
      inputs = { tool };
      broken = B.allocate evidence { name = inputs.tool.out, builder = "x", system = "x", args = [] };
      pkgs = override inputs { tool = broken };
      pick : Maybe Object.ProducerRef -> Object.ProducerRef = \{ Just d => d; Nothing => inputs.tool; };
      pure { good = inputs.tool, default = pick (Just pkgs.tool) }
    }"#;
    let good = &["tool", "--output", "good"];
    reject("build", source, good, "expected tool=/nix/store/");
    reject("build", source, &["tool"], "expected context-free text");
    reject("graph", source, &["tool"], "expected context-free text");
    reject(
        "build",
        source,
        &["tool", "--output", "missing"],
        "unknown output `missing`; choose --output from: default, good",
    );
    reject(
        "build",
        &source.replace("inputs.tool.out", "inputs.absent.out"),
        good,
        "absent",
    );
    reject(
        "build",
        r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" } main = pure { good = tool, bad = 1 }"#,
        good,
        "bad is not a derivation",
    );
}

#[cfg(unix)]
#[test]
fn catalog_checks_inputs_before_compiling_builder_images() {
    let cache = tempfile::tempdir().unwrap();
    let images = cache.path().join("naktam/images");
    for output in ["bzip2", "ed"] {
        let result = Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../pkgs"))
            .env("PATH", "")
            .env("XDG_CACHE_HOME", cache.path())
            .env("NAKTAM_IMAGE_CACHE", "1")
            .args(["build", "--output", output])
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && err.contains("failed to run nix derivation show"),
            "{err}"
        );
        assert!(!images.exists());
    }
}

#[test]
fn symbolic_object_graphs_are_typed_shared_and_store_independent() {
    let pins = &[
        "shell",
        "file=store:/nix/store/data.txt",
        "tool=drv:/nix/store/tool.drv^bin",
    ];
    let graph = |src| {
        let out = run("graph", src, pins);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()
    };
    let identity = graph(
        r#"!{ Object = "Std/Object.nk", shell : Object.ProducerRef = "shell", file : Object.StoreRef = "file", tool : Object.StoreRef = "tool" } main = pure { shell, file, tool }"#,
    );
    assert_eq!(identity["inputs"], identity["outputs"]);
    assert_eq!(identity["nodes"], serde_json::json!([]));
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", shell : Object.ProducerRef = "shell", file : Object.StoreRef = "file", tool : Object.StoreRef = "tool", P = "Std/Path.nk" }
main = {
  lib = B.allocate evidence { name = "library", system = "x", builder = "${shell.out}/bin/sh", args = [], outputs = ["dev", "out"], env = { data = (refStore file).path } };
  dev = output lib "dev";
  app = B.allocate evidence { name = "app", system = "x", builder = P.render (P.bin (P.artifact (refStore tool)) "cc"),
              args = ["-I${dev}/include", (refStore file).path, dev.path, lib.out] };
  pure { headers = dev, app = app, lib = lib }
}"#;
    let g = graph(src);
    assert_eq!(g["nodes"].as_array().unwrap().len(), 2);
    assert_eq!(
        g["outputs"]["headers"]["Selected"]["drv"],
        g["outputs"]["lib"]
    );
    let app = &g["nodes"][1];
    assert_eq!(
        app["args"][0][1]["Named"],
        g["outputs"]["headers"]["Selected"]
    );
    assert_eq!(app["args"][1][0]["Store"], "file");
    let report = String::from_utf8(run("inspect", src, pins).stdout).unwrap();
    for fact in [
        "main.nk:2",
        "headers: Store #0 library^dev",
        "source: file",
        "input tool (bin)",
        "#0 library (dev, out)",
    ] {
        assert!(report.contains(fact), "{report}");
    }
    reject(
        "graph",
        &src.replace("output lib \"dev\"", "output lib \"absent\""),
        pins,
        "missing output `absent`",
    );
    reject(
        "graph",
        &src.replace("\"dev\", \"out\"", "\"dev\", \"dev\""),
        pins,
        "duplicate output `dev`",
    );
    reject(
        "graph",
        &src.replace("data =", "dev ="),
        pins,
        "environment shadows output",
    );
    reject(
        "emit",
        r#"!{ Object = "Std/Object.nk", lib : Object.ProducerRef = "lib" }
main = pure { default = output lib "dev" }"#,
        &["lib"],
        "cannot export Store",
    );
    reject(
        "check",
        "!{ Object = \"Std/Object.nk\" }\nforged : Object.Store\nforged = \"/nix/store/data\"",
        pins,
        "expected Store",
    );
    reject(
        "check",
        r#"!{ Object = "Std/Object.nk", file : Object.StoreRef = "file" }
main = output (refStore file) "out""#,
        pins,
        "expected Drv",
    );
    reject(
        "graph",
        r#"!{ Object = "Std/Object.nk", file : Object.StoreRef = "file" }
main = pure { fake = (refStore file).path }"#,
        pins,
        "expected a typed Ref a",
    );
    assert!(
        run(
            "eval",
            r#"!{ Object = "Std/Object.nk", file : Object.StoreRef = "file" }
main = { text = (refStore file).path }"#,
            pins
        )
        .status
        .success()
    );
    reject(
        "build",
        r#"!{ Object = "Std/Object.nk", shell : Object.ProducerRef = "shell", file : Object.StoreRef = "file" }
main = pure { default = shell, ignored = output shell (refStore file).path }"#,
        pins,
        "expected shell=/nix/store/",
    );
}

#[test]
fn recipe_dependencies_follow_final_fields_and_preserve_output_kinds() {
    let source = include_str!("../../../tests/build/recipe-dependencies.nk");
    let result = run(
        "graph",
        source,
        &[
            "shell=drv:/nix/store/shell.drv",
            "source=store:/nix/store/source",
            "lib=drv:/nix/store/library.drv",
        ],
    );
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    let nodes = graph["nodes"].as_array().unwrap();
    assert_eq!(nodes.len(), 7);
    let node = |key: &str| &nodes[graph["outputs"][key]["Node"].as_u64().unwrap() as usize];
    let full = node("full");
    let edited = node("edited");
    assert_eq!(full["name"], "consumer");
    assert_eq!(node("renamed")["name"], "consumer-renamed");
    assert_eq!(full["builder"][1]["Output"]["Input"], "shell");
    for key in ["renamed", "noDev", "fewer", "noSource", "edited"] {
        assert_eq!(node(key)["builder"], full["builder"], "{key}");
    }
    assert_eq!(
        node("noTool")["builder"],
        serde_json::json!([{"Literal":"/bin/sh"}])
    );
    for key in ["renamed", "noTool", "noDev"] {
        assert_eq!(node(key)["args"], full["args"], "{key}");
    }
    for key in ["renamed", "noTool", "fewer"] {
        assert_eq!(node(key)["env"], full["env"], "{key}");
    }
    let mut args = full["args"].clone();
    args.as_array_mut().unwrap().remove(2);
    for key in ["fewer", "noSource"] {
        assert_eq!(node(key)["args"], args, "{key}");
    }
    assert_eq!(node("noDev")["env"]["onlyDev"], edited["env"]["onlyDev"]);
    assert_eq!(
        node("noDev")["env"]["sourcePath"],
        full["env"]["sourcePath"]
    );
    assert_eq!(node("noSource")["env"]["onlyDev"], full["env"]["onlyDev"]);
    assert_eq!(
        node("noSource")["env"]["sourcePath"],
        edited["env"]["sourcePath"]
    );
    assert_eq!(edited["args"][0], full["args"][0]);
    assert_eq!(full["args"][0][0]["Output"], graph["outputs"]["forwarded"]);
    assert_eq!(full["args"][1][0]["Output"], graph["outputs"]["forwarded"]);
    assert_eq!(full["args"][2][0]["Store"], "source");
    assert_eq!(full["args"][3][0]["Literal"], "/nix/store/source");
    assert_eq!(
        full["env"]["onlyDev"][1]["Named"]["drv"],
        graph["outputs"]["forwarded"]
    );
    assert_eq!(full["env"]["onlyDev"][1]["Named"]["name"], "dev");
    assert_eq!(full["env"]["sourcePath"][0]["Store"], "source");
    assert_eq!(edited["args"].as_array().unwrap().len(), 1);
    assert_eq!(edited["env"]["onlyDev"][0]["Literal"], "literal");
    assert_eq!(
        edited["env"]["sourcePath"][0]["Literal"],
        "/nix/store/source"
    );

    assert_eq!(graph["outputs"]["forwarded"]["Input"], "lib");
    assert_eq!(graph["outputs"]["selected"]["Selected"]["name"], "out");
    assert_eq!(
        graph["outputs"]["selected"]["Selected"]["drv"],
        graph["outputs"]["forwarded"]
    );
}

fn offline_project(cmd: &str, path: &str, inputs: &[&str]) -> String {
    let result = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .env("PATH", "")
        .args([cmd, path])
        .args(inputs)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout).unwrap()
}

fn graph(path: &str, inputs: &[&str]) -> serde_json::Value {
    serde_json::from_str(&offline_project("graph", path, inputs)).unwrap()
}

#[test]
fn inspect_reports_deferred_sites_not_runtime_instances() {
    let inputs = [
        "a=store:/nix/store/missing-a",
        "b=store:/nix/store/missing-b",
        "c=store:/nix/store/missing-c",
        "collection=store:/nix/store/missing-collection",
    ];
    let inspect = |strategy| {
        offline_project(
            "inspect",
            &format!("examples/documents/{strategy}.nk"),
            &inputs,
        )
    };
    let report = inspect("closures");
    assert_eq!(report.matches("  persist: ").count(), 2, "{report}");
    assert_eq!(report.matches("execution: independent worker").count(), 2);
    assert_eq!(report.matches("(inferred)").count(), 2);
    for (job, captures) in [
        ("book", "List (Ref Text), List Text"),
        ("render", "Store, Text"),
    ] {
        let site = report
            .split("  persist: ")
            .find(|s| s.starts_with(job))
            .unwrap();
        assert!(site.contains("result: Ref Text"), "{site}");
        assert!(site.contains(&format!("captures: {captures}\n")), "{site}");
        assert_eq!(site.contains("input reader: preserved"), job == "book");
    }
    let explicit = inspect("dynamic");
    assert_eq!(explicit.matches("  persist: ").count(), 2, "{explicit}");
    assert_eq!(explicit.matches("(explicit)").count(), 2);
    assert_eq!(
        explicit.matches("captures: List Text, List Store").count(),
        2
    );

    let projected = inspect("projected");
    assert!(
        projected.contains(
            "captures: List (Ref Text) via .page, List Text\n    input reader: preserved"
        ),
        "{projected}"
    );
    assert_eq!(projected.matches("independent worker").count(), 2);

    // The selector passed to collect is a partial application. All successful
    // branches return pages from the same checked persistence dictionary.
    for strategy in ["discovered", "indexed"] {
        let report = inspect(strategy);
        assert_eq!(report.matches("independent worker").count(), 1, "{report}");
        assert!(
            report.contains(
                "captures: List (Ref Text) via .page, List Text\n    input reader: preserved"
            ),
            "{report}"
        );
        assert!(!report.contains("checked fallback"), "{report}");
    }
}

#[test]
fn inspect_distinguishes_a_writer_from_failed_worker_isolation() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk" }
copy : Ref Text -> Build Text
copy = x => load x
main = {
  label <- readText (output tool "dev");
  raw <- pure (TextRef (output tool "out"));
  page <- P.persist (copy raw);
  bare <- P.persist (pure label);
  f <- pure copy;
  unknown <- P.persist (f raw);
  chosen = labels => inputs => pure label;
  explicit <- P.persist (P.worker chosen [label] []);
  pure { default = refStore page, value = refStore bare, opaque = refStore unknown, local = refStore explicit }
}"#;
    let output = run("inspect", src, &["tool"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert_eq!(report.matches("  persist: ").count(), 4, "{report}");
    assert_eq!(report.matches("execution: checked fallback").count(), 3);
    for expected in [
        "reason: cannot recover a closed reader for Ref Text",
        "execution: payload writer (pure value)",
        "reason: cannot capture a runtime function",
        "reason: explicit worker function or codec refers to a local binding",
    ] {
        assert!(report.contains(expected), "{report}");
    }
    assert!(!report.contains("independent worker"));
}

#[test]
fn document_persistence_keeps_only_the_requested_boundaries() {
    use serde_json::{Value, json};
    // These files don't exist. Even graph evaluation of the deferred variants
    // can use only their symbolic shapes, not their bytes or any store tools.
    let mut inputs = vec![
        "a=store:/nix/store/missing-a",
        "b=store:/nix/store/missing-b",
        "c=store:/nix/store/missing-c",
    ];
    let whole = graph("examples/documents/whole.nk", &inputs);
    assert!(whole.get("deferred").is_none());
    assert_eq!(whole["nodes"].as_array().unwrap().len(), 1);
    assert_eq!(whole["outputs"].as_object().unwrap().len(), 1);
    assert_eq!(
        whole["nodes"][0]["args"],
        json!([[{"Store":"a"}], [{"Store":"b"}], [{"Store":"c"}]])
    );

    let separate = graph("examples/documents/separate.nk", &inputs);
    assert!(separate.get("deferred").is_none());
    assert_eq!(separate["nodes"].as_array().unwrap().len(), 4);
    assert_eq!(separate["outputs"].as_object().unwrap().len(), 4);
    let selected = |key: &str| {
        let edge = &separate["outputs"][key]["Selected"];
        assert_eq!(edge["name"], "out");
        &edge["drv"]
    };
    let producer = |drv: &Value| &separate["nodes"][drv["Node"].as_u64().unwrap() as usize];
    let book = producer(selected("default"));
    assert_eq!(book["args"].as_array().unwrap().len(), 3);
    for (i, title) in ["A", "B", "C"].iter().enumerate() {
        let page = selected(&format!("document-{title}"));
        // Three distinct sources; the load and export share each selection.
        assert_eq!(
            producer(page)["args"],
            json!([[{"Store": title.to_lowercase()}]])
        );
        assert_eq!(book["args"][i], json!([{"Output":page}]));
    }

    inputs.push("collection=store:/nix/store/missing-collection");
    for strategy in ["dynamic", "inferred", "closures", "projected"] {
        let project = graph(&format!("examples/documents/{strategy}.nk"), &inputs);
        assert_eq!(project["nodes"], json!([]));
        assert_eq!(project["outputs"], json!({}));
        assert_eq!(
            project["deferred"],
            json!({"ReadText":{"Store":"collection"}})
        );
    }
    let direct = graph("examples/documents/discovered.nk", &inputs);
    let indexed = graph("examples/documents/indexed.nk", &inputs);
    for project in [&direct, &indexed] {
        assert_eq!(project["outputs"], json!({}));
        let args = project["generator"]["args"].as_array().unwrap();
        assert_eq!(args.len(), 4);
        for (i, source) in ["a", "b", "c"].iter().enumerate() {
            // Discovery only receives a producer. It cannot render a page
            // itself, or demand every candidate as an output dependency.
            assert!(args.contains(&json!([{"Producer":{"Node":i}}])));
            assert_eq!(project["nodes"][i]["args"], json!([[{"Store":source}]]));
        }
    }
    assert_eq!(direct["nodes"].as_array().unwrap().len(), 3);
    assert_eq!(
        direct["generator"]["args"][0],
        json!([{"Store":"collection"}])
    );
    assert_eq!(
        direct["deferred"],
        json!({"ReadText":{"Store":"collection"}})
    );
    assert_eq!(indexed["nodes"].as_array().unwrap().len(), 4);
    assert_eq!(
        indexed["generator"]["args"][0],
        json!([{"Output":{"Node":3}}])
    );
    assert_eq!(
        indexed["nodes"][3]["args"],
        json!([[{"Store":"collection"}]])
    );
    assert_eq!(
        indexed["deferred"],
        json!({"ReadBytes":{"Selected":{"drv":{"Node":3},"name":"out"}}})
    );
}

#[test]
fn shared_fields_check_both_sides_before_registration() {
    let interface = r#"!{ Object = "Std/Object.nk", data : Object.StoreRef = "index.v1", R = "Std/Record.nk", I = "Std/Interface.nk", C = "Std/Codec.nk" }
index = I.data "index.v1" (C.list C.text)"#;
    let forward = format!(
        "{interface}\nmain = pure (Exports [I.export index (I.get index (R.insert \"index.v1\" (refStore data) R.empty))])"
    );
    // Only the imported, non-identifier key is linked from a wide, mixed lock.
    let out = run(
        "graph",
        &forward,
        &[
            "a",
            "b",
            "c",
            "d",
            "e",
            "f",
            "g",
            "h",
            "index.v1=drv:/nix/store/absent.drv^out^dev",
        ],
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let g: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(g["nodes"], serde_json::json!([]));
    assert_eq!(g["inputs"].as_object().unwrap().len(), 1);
    assert_eq!(g["outputs"]["index.v1"], g["inputs"]["data"]);
    assert_eq!(g["outputs"]["index.v1"]["Selected"]["name"], "dev");
    for wrong in [
        "index.v2=store:/nix/store/data",
        "index.v1=drv:/nix/store/x.drv",
    ] {
        reject(
            "add",
            &forward,
            &[wrong, "other=store:/nix/store/file"],
            if wrong.starts_with("index.v2") {
                "missing artifact input `index.v1`"
            } else {
                "expected Std.Object.StoreRef, found Drv"
            },
        );
    }
    reject(
        "add",
        r#"!{ Object = "Std/Object.nk", x : Object.StoreRef = "x", B = "Std/Build.nk", I = "Std/Interface.nk" }
headers = I.artifact "headers" B.file
main = pure (Exports [I.export headers (B.provided B.executable x)])"#,
        &["x=store:/nix/store/absent"],
        "Type mismatch",
    );
    reject(
        "check",
        &format!(
            "{interface}\nread : Ref Nat -> Build Nat\nread = load\nmain = read (I.get index (R.insert \"index.v1\" (refStore data) R.empty))"
        ),
        &["index.v1=store:/nix/store/data"],
        r#"Port "index.v1" (Ref (List Text))"#,
    );
}

#[test]
fn saved_references_require_the_same_representation_not_the_same_key() {
    let declarations = r#"!{ Object = "Std/Object.nk", plain : Object.StoreRef = "plain", encoded : Object.StoreRef = "encoded", I = "Std/Interface.nk", C = "Std/Codec.nk" }
raw = I.stored "plain" I.RawText
framed = I.stored "encoded" (I.Framed C.text)
alias = I.stored "copy" (I.Framed C.text)"#;
    let pins = [
        "plain=store:/nix/store/absent",
        "encoded=drv:/nix/store/missing.drv^out^dev",
    ];
    let out = run(
        "graph",
        &format!(
            r#"{declarations}
main = {{
  saved = I.get framed {{ encoded = refStore encoded }};
  pure (Exports [I.export alias saved, ExportStore "legacy" (refStore (I.reference saved))])
}}"#
        ),
        &pins,
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let g: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(g["nodes"], serde_json::json!([]));
    assert_eq!(g["outputs"]["copy"], g["inputs"]["encoded"]);
    assert_eq!(g["outputs"]["legacy"], g["inputs"]["encoded"]);
    assert_eq!(g["outputs"]["copy"]["Selected"]["name"], "dev");

    // Check the writer as well as a consuming project. Neither a bare
    // Ref Text nor another codec claiming the same tag is sufficient.
    for body in [
        r#"main = { r <- I.persist raw (pure "x"); pure (Exports [I.export framed r]) }"#,
        r#"main = { r <- store (pure "x"); pure (Exports [I.export raw r]) }"#,
        "main = pure (Exports [I.export raw (I.get framed { encoded = refStore encoded })])",
        r#"different = I.stored "other" (I.Framed (override C.text { encode = x => [] }))
main = pure (Exports [I.export different (I.get framed { encoded = refStore encoded })])"#,
        r#"binary = I.stored "binary" (I.Framed C.binary)
bytes = I.stored "plain" I.RawBytes
main = pure (Exports [I.export binary (I.get bytes { plain = refStore plain })])"#,
    ] {
        reject(
            "add",
            &format!("{declarations}\n{body}"),
            &pins,
            "Type mismatch",
        );
    }
    reject(
        "check",
        &format!("{declarations}\nmain = I.Keep"),
        &pins,
        "does not export `Keep`",
    );
}

#[test]
fn library_publication_and_client_selection_are_symbolic() {
    use serde_json::json;
    let mut pins = vec![
        "cc=store:/nix/store/cc",
        "client=store:/nix/store/client.c",
        "a=store:/nix/store/a",
        "b=store:/nix/store/b",
        "c=store:/nix/store/c",
    ];
    let separate = graph("examples/modules/independent.nk", &pins);
    pins.push("shell=store:/nix/store/bash");
    let split = graph("examples/modules/split.nk", &pins);
    for (g, key, count) in [(&split, "dev", 4), (&separate, "out", 5)] {
        let outputs = &g["outputs"];
        let header = &outputs["headers"]["Selected"];
        let runtime = &outputs["runtime"]["Selected"];
        assert_eq!(header["name"], key);
        assert_eq!(runtime["name"], "out");
        assert_eq!(header["drv"] == runtime["drv"], key == "dev");
        assert_eq!(outputs["client"], json!({"Store":"client"}));
        assert_eq!(outputs["cc"], json!({"Store":"cc"}));
        assert_eq!(g["nodes"].as_array().unwrap().len(), count);
        assert!(g.get("deferred").is_none());
    }

    let app = graph(
        "examples/modules/client.nk",
        &[
            pins[0],
            pins[1],
            "headers=drv:/nix/store/modules.drv^dev",
            "runtime=drv:/nix/store/modules.drv^out",
        ],
    );
    assert_eq!(app["nodes"].as_array().unwrap().len(), 3);
    let node = |key: &str| &app["nodes"][app["outputs"][key]["Node"].as_u64().unwrap() as usize];
    let compile = node("object");
    assert_eq!(compile["args"][1], json!([{"Literal":"-include"}]));
    assert_eq!(
        compile["args"][2],
        json!([{"Named":{"drv":{"Input":"headers"},"name":"dev"}}])
    );
    let link = node("default");
    assert_eq!(
        link["args"][0],
        json!([{"Output":app["outputs"]["object"]}])
    );
    assert_eq!(link["args"][3], json!([{"Output":{"Input":"runtime"}}]));
    assert!(app.get("deferred").is_none());
}

#[test]
fn catalog_graph_needs_no_store_or_toolchain() {
    let node = |project: &serde_json::Value, key: &str| {
        project["outputs"][key]["Node"].as_u64().unwrap() as usize
    };
    let catalog = graph("pkgs/main.nk", &[]);
    assert_eq!(catalog["outputs"]["hello"], catalog["outputs"]["default"]);
    assert!(
        catalog["bindings"]["Catalog.construct"]
            .as_str()
            .unwrap()
            .contains("Catalog.nk:")
    );
    assert!(!catalog["independent"].as_array().unwrap().is_empty());
    let nodes = catalog["nodes"].as_array().unwrap();
    assert_eq!(
        nodes
            .iter()
            .filter(|n| n["name"].as_str().unwrap().ends_with("-builder"))
            .count(),
        0
    );
    for (key, dependency) in [
        ("libpng", "zlib"),
        ("libdeflate", "zlib"),
        ("libvorbis", "libogg"),
    ] {
        let args = nodes[node(&catalog, key)]["args"].as_array().unwrap();
        let uses = |name: &str| {
            args.iter().any(|a| {
                a.as_array()
                    .unwrap()
                    .iter()
                    .any(|p| p["Output"] == catalog["outputs"][name])
            })
        };
        assert!(uses(dependency));
        assert!(!uses(if dependency == "zlib" {
            "libogg"
        } else {
            "zlib"
        }));
    }
}

#[test]
fn inspect_workspace_describes_argv_without_running_it() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", F = "Std/File.nk", P = "Std/Path.nk", T = "Std/Platform.nk",
    Cmd = "Std/Process.nk", Perm = "Std/Permission.nk" }
main = {
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  command = Cmd.command (P.storeExecutable tool) ["a b", ""];
  bind (B.workspaceBytes env "result" (w => Cmd.capture w command [Cmd.Set "VAR" "value"]))
    (r => pure { default = refStore r })
}"#;
    let output = run("inspect", src, &["tool"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    for expected in [
        "workspace: x86_64-linux -> bytes",
        "capture",
        "input tool^out",
        r#""a b", """#,
        "VAR=value",
        "determined during realization",
    ] {
        assert!(report.contains(expected), "{report}");
    }
}

#[test]
fn inspect_reports_checked_forwarding_wrappers_without_store_access() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
field = I.stored "default" (I.Framed C.text)
compute : Text -> Build Text
compute = label => pure "value:${label}"
save : Build Text -> Build (I.Saved Text (I.Framed C.text))
save = job => I.persist field job
again : Build Text -> Build (I.Saved Text (I.Framed C.text))
again = save
main = {
  label <- readText (output tool "dev");
  result <- again (compute label);
  pure (Exports [I.export field result])
}"#;
    let output = run("inspect", src, &["tool"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(
        report.contains("persist: compute (via again -> save)"),
        "{report}"
    );
    assert!(
        report.contains("execution: independent worker #0 (inferred)"),
        "{report}"
    );
    assert!(!report.contains("checked fallback"), "{report}");

    let unsupported = src
        .replace(
            "compute : Text -> Build Text",
            "compute : (Text -> Text) -> Build Text",
        )
        .replace(
            "compute = label => pure \"value:${label}\"",
            "compute = f => pure (f \"value\")",
        )
        .replace(
            "result <-",
            "f <- pure ((value : Text) => value);\n  result <-",
        )
        .replace("(compute label)", "(compute f)");
    let output = run("inspect", &unsupported, &["tool"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(
        report.contains("persist: compute (via again -> save)"),
        "{report}"
    );
    assert!(
        report.contains("reason: cannot capture a runtime function"),
        "{report}"
    );
    assert!(
        !report.contains("execution: independent worker"),
        "{report}"
    );
}

#[test]
fn typed_reference_fields_are_valid_cli_outputs() {
    let source = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
producer = B.allocate evidence { name = "ref-output", system = "x86_64-linux", builder = "cmd", args = [] }
selected = B.selectRef B.file producer "out"
whole = ProductRef producer (s => B.file (Object.artifactRef s))
main = pure { selected, whole }
"#;
    let result = run("graph", source, &[]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(graph["outputs"]["selected"]["Selected"]["name"], "out");
    assert_eq!(graph["outputs"]["whole"]["Node"], 0);
    assert_eq!(graph["nodes"].as_array().unwrap().len(), 1);

    let entries = source.replace(
        "main = pure { selected, whole }",
        "main = pure (Exports [B.exportRef \"selected\" selected, B.exportRef \"whole\" whole])",
    );
    let result = run("graph", &entries, &[]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(graph["outputs"]["selected"]["Selected"]["name"], "out");
    assert_eq!(graph["outputs"]["whole"]["Node"], 0);
}

#[test]
fn build_computations_can_return_named_typed_references() {
    let source = r#"!{ Object = "Std/Object.nk", data : Object.ProducerRef = "data", B = "Std/Build.nk" }
main = bind (readText (output data "out")) (text =>
  bind (store (B.pure text)) (data => B.pure { default = data }))
"#;
    let result = run("graph", source, &["data"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert!(graph["generator"].is_object());
    assert!(graph["deferred"].is_object());
    assert!(graph["outputs"].as_object().unwrap().is_empty());
}

#[test]
fn typed_artifact_imports_preserve_lock_selections_and_share_inputs() {
    let source = r#"!{
  P = "Std/Path.nk", X = "Std/Bytes.nk",
  note : Ref Text = "source",
  raw : Ref X.Bytes = "source",
  file : Ref (P.Path P.Store P.File) = "headers",
  bytes : Ref X.Bytes = "blob",
}
main = pure { note, again = note, headers = file, default = bytes, raw }"#;
    let result = run(
        "graph",
        source,
        &[
            "source=drv:/nix/store/source.drv^doc",
            "headers=drv:/nix/store/lib.drv^dev",
            "blob=store:/nix/store/data",
            "extra=store:/nix/store/unused",
        ],
    );
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(graph["inputs"].as_object().unwrap().len(), 3);
    assert_eq!(graph["outputs"]["note"]["Selected"]["name"], "doc");
    assert_eq!(graph["outputs"]["again"], graph["inputs"]["note"]);
    assert_eq!(graph["outputs"]["raw"], graph["inputs"]["note"]);
    assert_eq!(graph["outputs"]["headers"]["Selected"]["name"], "dev");
    assert_eq!(graph["outputs"]["default"]["Store"], "bytes");
    assert_eq!(graph["nodes"], serde_json::json!([]));
}

#[test]
fn wide_typed_imports_forward_each_slot_in_one_checked_block() {
    // Source order, lexical slot order and publication order differ. Include
    // distinct selections as well as a direct store and a bare producer.
    let mut imports = vec![r#"O = "Std/Object.nk""#.to_string()];
    let mut bindings = Vec::new();
    let mut exports = Vec::new();
    for i in 0..1024 {
        let (ty, ctor, object) = match i {
            0 => ("ProducerRef", "ExportDrv", "drv:/nix/store/tool.drv".into()),
            31 => ("StoreRef", "ExportRef", "store:/nix/store/source".into()),
            _ => (
                "StoreRef",
                "ExportRef",
                format!("drv:/nix/store/tool.drv^part{i}"),
            ),
        };
        imports.push(format!(r#"x{i} : O.{ty} = "copy-{i}""#));
        bindings.push(format!("copy-{i}={object}"));
        exports.push(format!(r#"{ctor} "result-{i}" x{i}"#));
    }
    exports.reverse();
    let src = format!(
        "!{{ {} }}\nmain = pure (Exports [{}])",
        imports.join(", "),
        exports.join(", ")
    );
    let args = bindings.iter().map(String::as_str).collect::<Vec<_>>();
    let out = run("graph", &src, &args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(graph["nodes"], serde_json::json!([]));
    assert_eq!(graph["outputs"].as_object().unwrap().len(), bindings.len());
    for i in 0..bindings.len() {
        let output = &graph["outputs"][format!("result-{i}")];
        assert_eq!(*output, graph["inputs"][format!("x{i}")]);
        if !matches!(i, 0 | 31) {
            assert_eq!(output["Selected"]["name"], format!("part{i}"));
        }
    }
    // A bad reader is not legitimized by dropping its publication.
    imports[32] = r#"x31 : O.ProducerRef = "copy-31""#.into();
    let bad = format!(
        "!{{ {} }}\nmain = pure {{ default = x0 }}",
        imports.join(", ")
    );
    reject("graph", &bad, &args, "expected Std.Object.ProducerRef");
}

#[test]
fn optional_artifacts_distinguish_absence_from_invalid_inputs() {
    let source = r#"!{ doc : Maybe (Ref Text) = "manual" }
main : Build (Ref Text)
main = (\{ Nothing => store (pure "fallback"); Just x => pure x; }) doc"#;
    let graph = |pins: &[&str]| {
        let result = run("graph", source, pins);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        serde_json::from_slice::<serde_json::Value>(&result.stdout).unwrap()
    };
    let absent = graph(&["doc=store:/nix/store/unrelated"]);
    assert_eq!(absent["inputs"], serde_json::json!({}));
    assert_eq!(absent["nodes"].as_array().unwrap().len(), 1);
    let present = graph(&["manual=drv:/nix/store/lib.drv^dev"]);
    assert_eq!(present["outputs"]["default"], present["inputs"]["doc"]);
    assert_eq!(present["outputs"]["default"]["Selected"]["name"], "dev");
    assert_eq!(present["nodes"], serde_json::json!([]));
    reject("check", source, &["manual"], "main.nk:1:4: Type mismatch");
    reject(
        "check",
        r#"!{ doc : Maybe (Ref Nat) = "manual" } main = pure {}"#,
        &[],
        "Reader Std.Object.Store Nat",
    );
}

#[test]
fn reference_readers_follow_the_symbolic_source_kind() {
    let product = r#"!{ P = "Std/Path.nk", O = "Std/Object.nk", tool : Ref (P.Path P.Store P.Directory) = "compiler" }
main = pure { default = tool, selected = O.asArtifact tool }"#;
    let result = run("graph", product, &["compiler"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(graph["outputs"]["default"]["Input"], "tool");
    assert_eq!(
        graph["outputs"]["selected"],
        serde_json::json!({"Selected":{"drv":{"Input":"tool"},"name":"out"}})
    );
    assert_eq!(graph["nodes"], serde_json::json!([]));
    // Even a path with a producer reader must not infer an implicit output
    // when the client explicitly requests an optional artifact.
    reject(
        "check",
        r#"!{ P = "Std/Path.nk", dir : Maybe (Ref (P.Path P.Store P.Directory)) = "compiler" }
main = pure {}"#,
        &["compiler"],
        "expected Store, found Drv",
    );

    let source = r#"!{ src : Ref Text = "article" }
main = { copy <- store (load src); pure { default = copy, original = src } }"#;
    let result = run("graph", source, &["article=drv:/nix/store/path.drv^doc"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(
        graph["nodes"][0]["args"][0][0]["Named"],
        graph["inputs"]["src"]["Selected"]
    );
    assert_eq!(graph["outputs"]["original"]["Selected"]["name"], "doc");
    reject("check", source, &["article"], "Reader Drv Text");
    reject("check", source, &[], "missing artifact input `article`");
    reject(
        "check",
        r#"!{ src : Ref Nat = "article" } main = { default = src }"#,
        &["article=store:/nix/store/data"],
        "Reader Store Nat",
    );
}

#[test]
fn custom_reference_readers_are_checked_and_do_not_run_on_forwarding() {
    let source = r#"!{ Object = "Std/Object.nk", A = "Std/Artifact.nk", src : Ref Nat = "data" }
reader : A.Reader Object.Store Nat
reader = A.Decode (xs => Nothing)
main = pure src"#;
    let inputs = &["data=store:/nix/store/data"];
    let result = run("graph", source, inputs);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(graph["outputs"]["default"]["Store"], "src");
    assert_eq!(graph["nodes"], serde_json::json!([]));
    reject(
        "check",
        &source.replace("Nothing", "Just True"),
        inputs,
        "Type mismatch",
    );
}

#[test]
fn artifact_aliases_do_not_capture_sequencing_or_sibling_fields() {
    let source = r#"!{ bind : Ref Text = "first", pure : Ref Text = "second" }
forward = x => pure x
main = forward { pure = bind, bind = pure }"#;
    let inputs = &[
        "first=store:/nix/store/data",
        "second=drv:/nix/store/m.drv^manual",
    ];
    let result = run("graph", source, inputs);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(graph["outputs"]["bind"]["Selected"]["name"], "manual");
    assert_eq!(graph["outputs"]["pure"]["Store"], "bind");
    reject(
        "check",
        &source.replace("pure :", "bind :"),
        inputs,
        "duplicate artifact import `bind`",
    );
    reject(
        "check",
        source,
        &[
            "bind=store:/nix/store/unrelated",
            "second=store:/nix/store/data",
        ],
        "missing artifact input `first`",
    );
}

#[test]
fn single_build_reference_is_the_default_without_an_extra_producer() {
    let src = r#"!{ page : Ref Text = "article" }
main = pure page"#;
    let pins = &["article=drv:/nix/store/project.drv^doc"];
    let signed = src.replace("main =", "main : Build (Ref Text)\nmain =");
    for source in [src, &signed] {
        let types = run("types", source, pins);
        assert!(
            types.status.success(),
            "{}",
            String::from_utf8_lossy(&types.stderr)
        );
        assert!(
            String::from_utf8_lossy(&types.stdout)
                .lines()
                .any(|line| line == "main : Build (Ref Text)")
        );
    }
    reject(
        "check",
        &signed.replace("Build (Ref Text)", "Build (Ref Nat)"),
        pins,
        "Type mismatch",
    );
    for body in ["pure page", "store (load page)"] {
        let direct = src.replace("pure page", body);
        let named = src.replace(
            "pure page",
            &format!("bind ({body}) (r => pure {{ default = r }})"),
        );
        let graph = run("graph", &direct, pins);
        assert!(
            graph.status.success(),
            "{}",
            String::from_utf8_lossy(&graph.stderr)
        );
        assert_eq!(graph.stdout, run("graph", &named, pins).stdout);
        let graph: serde_json::Value = serde_json::from_slice(&graph.stdout).unwrap();
        assert_eq!(graph["outputs"].as_object().unwrap().len(), 1);
        if body == "pure page" {
            assert_eq!(graph["outputs"]["default"], graph["inputs"]["page"]);
            assert_eq!(graph["nodes"], serde_json::json!([]));
        } else {
            assert_eq!(graph["nodes"].as_array().unwrap().len(), 1);
            assert_eq!(graph["outputs"]["default"]["Selected"]["name"], "out");
        }
    }
    reject(
        "build",
        src,
        &[pins[0], "--output", "other"],
        "choose --output from: default",
    );
    reject(
        "graph",
        &src.replace("pure page", "load page"),
        pins,
        "Ref a",
    );
    reject("graph", "main = pure \"not persisted\"", &[], "Ref a");
    reject(
        "graph",
        &src.replace("pure page", "pure { default = pure page }"),
        pins,
        "Ref a",
    );
}

#[test]
fn only_whole_product_references_can_supply_a_producer() {
    let src = r#"!{ P = "Std/Producer.nk", B = "Std/Build.nk", Object = "Std/Object.nk",
  input : Object.ProducerRef = "input" }
layout = P.contract (P.field (P.outputs ["out", "dev"]) "header" "dev" B.file)
main = {
  origin = P.fromRef layout input;
  fields <- P.views origin;
  pure { whole = fields.drv, header = fields.header }
}"#;
    let result = run("graph", src, &["input=drv:/nix/store/pkg.drv"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let graph: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(graph["nodes"], serde_json::json!([]));
    assert_eq!(graph["outputs"]["whole"]["Input"], "input");
    assert_eq!(graph["outputs"]["header"]["Selected"]["name"], "dev");
    for pin in [
        "input=drv:/nix/store/pkg.drv^out",
        "input=drv:/nix/store/pkg.drv^dev",
        "input=store:/nix/store/pkg",
    ] {
        reject(
            "graph",
            src,
            &[pin],
            "expected Std.Object.ProducerRef, found Ref",
        );
    }
}
