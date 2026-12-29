//! Execute a real native workspace with a compiler stand-in. A rendezvous
//! makes overlap observable without using timings as a correctness oracle.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use naktam_eval::Part;
use std::{fs, os::unix::fs::PermissionsExt, process::Command};

const PROJECT: &str = r#"!{ B = "Std/Build.nk", P = "Std/Path.nk", T = "Std/Platform.nk",
    Perm = "Std/Permission.nk", A = "Std/Operation.nk", Task = "Std/Task.nk", Cmd = "Std/Process.nk" }
env = B.environment Perm.build (T.Linux T.X86_64) ""
main = B.workspaceBytes env "wave" (w => {
    compile = name => A.run (Cmd.command (P.tool "cc") ["-O2", "-c", "-o", "./${name}.o", "./${name}.c"]);
    plan = Task.map compile (Task.parallelBy (x => x) "a" ["b", "c"]);
    _ <- A.buildPlan w plan;
    Cmd.capture w (Cmd.command (P.tool "cc") ["link"]) []
})"#;

const WORKER: &str = r#"#!/bin/sh
set -eu
if [ "$1" = link ]; then
    test -f a.o && test -f b.o && test -f c.o || exit 11
    printf linked
    exit
fi
name=${4#./}
if [ "$MODE" = serial ]; then
    case $name in
        b.o) test -f a.o || exit 12;;
        c.o) test -f b.o || exit 13;;
    esac
elif [ "$name" = c.o ]; then
    test -f a.o && test -f b.o || exit 14
else
    : > "$name.ready"
    i=0
    until [ -f a.o.ready ] && [ -f b.o.ready ]; do
        i=$((i+1)); test "$i" -lt 500000 || exit 15
    done
    if [ "$MODE" = fail ] && [ "$name" = a.o ]; then exit 17; fi
fi
printf '%s\n' "$name" >&2
: > "$name"
"#;

fn exercise(src: &str, variants: &[(&str, &str)]) {
    let program = naktam_db::compile(src.into(), vec![]).unwrap();
    let graph = naktam_nix::lower(&naktam_verify::verify(program).unwrap()).unwrap();
    let node = &graph.nodes[0];
    let image = node.native.as_ref().unwrap().image().unwrap();
    let args: Vec<_> = node
        .args
        .iter()
        .map(|a| {
            a.iter()
                .map(|part| match part {
                    Part::Literal(s) => s.as_str(),
                    _ => panic!("unexpected dependency"),
                })
                .collect::<String>()
        })
        .collect();
    for &(cores, mode) in variants {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        for (name, bytes) in [("builder", image.as_slice()), ("cc", WORKER.as_bytes())] {
            let file = root.join(name);
            fs::write(&file, bytes).unwrap();
            fs::set_permissions(file, fs::Permissions::from_mode(0o755)).unwrap();
        }
        for name in ["a.c", "b.c", "c.c"] {
            fs::write(root.join(name), "").unwrap();
        }
        let out = root.join("out");
        let result = Command::new(root.join("builder"))
            .args(&args)
            .current_dir(root)
            .env_clear()
            .env("PATH", root)
            .env("out", &out)
            .env("naktamProduct", "bytes")
            .env("NIX_BUILD_CORES", cores)
            .env("MODE", mode)
            .output()
            .unwrap();
        let log = String::from_utf8(result.stderr).unwrap();
        if mode == "fail" {
            assert!(
                !result.status.success() && log.contains("exit status: 17"),
                "{log}"
            );
            assert!(root.join("b.o").exists(), "drain sibling before exiting");
            assert!(!root.join("c.o").exists() && !out.exists());
        } else {
            assert!(result.status.success(), "{cores} {mode}: {log}");
            assert_eq!(log, "a.o\nb.o\nc.o\n");
            assert_eq!(fs::read(out).unwrap(), b"linked");
        }
    }
}

#[test]
fn workspace_obeys_cores_barriers_and_failure_order() {
    exercise(
        PROJECT,
        &[
            ("1", "serial"),
            ("0", "serial"),
            ("bad", "serial"),
            ("2", "parallel"),
            ("2", "fail"),
        ],
    );
}

#[test]
fn unrecognized_flags_and_duplicate_keys_fall_back_to_serial() {
    exercise(
        &PROJECT.replace("./${name}.c", "./missing.c"),
        &[("3", "serial")],
    );
    exercise(&PROJECT.replace("-O2", "-save-temps"), &[("3", "serial")]);
    exercise(
        &PROJECT.replace("x => x", "x => \"same\""),
        &[("3", "serial")],
    );
}

fn graph(src: &str) -> naktam_eval::Graph {
    let program = naktam_db::compile(src.into(), vec![]).unwrap();
    naktam_eval::graph(&naktam_verify::verify(program).unwrap()).unwrap()
}

#[test]
fn independent_producers_commit_in_order_with_shared_named_input() {
    use naktam_eval::{Export, Ref};
    let src = r#"!{ B = "Std/Build.nk" }
make = (n : Text) => (args : List Text) => B.allocate evidence {
  name = n, system = "os", builder = "cmd", args, outputs = ["out", "dev"] }
main = {
  shared = make "shared" [];
  from = (n : Text) => B.pure (make n [(output shared "dev").path]);
  pair <- B.both (from "first") (from "second");
  jobs <- B.collect { x = from "left", y = from "right", again = B.pure shared };
  pure { shared, a = pair.first, b = pair.second, x = jobs.x, y = jobs.y, alias = jobs.again }
}"#;
    let expected = graph(src);
    assert_eq!(
        expected
            .nodes
            .iter()
            .map(|n| n.name.as_str())
            .collect::<Vec<_>>(),
        ["shared", "first", "second", "left", "right"]
    );
    for (i, key) in ["shared", "a", "b", "x", "y"].iter().enumerate() {
        assert_eq!(expected.outputs[*key], Export::Drv(Ref::Node(i)));
    }
    assert_eq!(expected.outputs["alias"], expected.outputs["shared"]);
    for node in &expected.nodes[1..] {
        assert_eq!(
            node.args,
            [vec![Part::Named {
                drv: Ref::Node(0),
                name: "dev".into()
            }]]
        );
    }
    let other = graph(&src.replace("B.both", "independent"));
    assert_eq!(
        serde_json::to_vec(&expected).unwrap(),
        serde_json::to_vec(&other).unwrap()
    );
}

#[test]
fn unsupported_sibling_does_not_commit_partial_or_duplicate_nodes() {
    let src = r#"!{ B = "Std/Build.nk" }
make = (n : Text) => (args : List Text) => B.allocate evidence {
  name = n, system = "os", builder = "cmd", args }
main = independent (pure (make "first" []))
  (pure (make "last" [(output (make "middle" []) "out").path]))"#;
    let g = graph(src);
    assert_eq!(
        g.nodes.iter().map(|n| n.name.as_str()).collect::<Vec<_>>(),
        ["first", "middle", "last"]
    );
    assert_eq!(
        g.nodes[2].args,
        [vec![Part::Output(naktam_eval::Ref::Node(1))]]
    );
}

#[test]
fn failed_branches_preserve_left_first_build_errors() {
    for expr in [
        "independent (fail \"first\") (fail \"second\")",
        "B.both (fail \"first\") (fail \"second\")",
        "B.collect { a = fail \"first\", b = fail \"second\" }",
    ] {
        let src = format!(
            "!{{ B = \"Std/Build.nk\" }}\nfail : Text -> Build Nat\nfail = msg => failBuild msg\nmain = {expr}"
        );
        let program = naktam_verify::verify(naktam_db::compile(src, vec![]).unwrap()).unwrap();
        assert_eq!(
            naktam_eval::evaluate(&program).unwrap_err().to_string(),
            "build failed: first"
        );
    }
}

#[test]
fn wide_collection_rebases_selected_outputs_without_losing_labels() {
    use naktam_eval::{Export, Ref};
    let fields = (0..24)
        .map(|i| format!("f{i} = job \"producer-{i}\""))
        .collect::<Vec<_>>()
        .join(", ");
    let src = format!(
        r#"!{{ B = "Std/Build.nk" }}
job = (n : Text) => B.pure (output (B.allocate evidence {{
  name = n, system = "os", builder = "cmd", args = [], outputs = ["out", "dev"] }}) "dev")
main = B.collect {{ {fields} }}"#
    );
    let g = graph(&src);
    assert_eq!(g.nodes.len(), 24);
    assert_eq!(g.outputs.len(), 24);
    // Literal rows have canonical label order (f10 before f2).
    let mut labels: Vec<_> = (0..24).map(|i| format!("f{i}")).collect();
    labels.sort();
    for (i, key) in labels.iter().enumerate() {
        assert_eq!(g.nodes[i].name, format!("producer-{}", &key[1..]));
        assert_eq!(
            g.outputs[key],
            Export::Selected {
                drv: Ref::Node(i),
                name: "dev".into()
            }
        );
    }
}
