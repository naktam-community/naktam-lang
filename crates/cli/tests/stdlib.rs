use naktam_verify::{Verified, verify};
use std::process::Command;

fn check(src: &str) -> anyhow::Result<Verified> {
    verify(naktam_db::compile(src.into(), vec![])?)
}
fn eval(src: &str) -> String {
    naktam_eval::evaluate(&check(src).unwrap()).unwrap()
}
fn reject(src: &str, message: &str) {
    let err = check(src).expect_err(src).to_string();
    assert!(err.contains(message), "{src}\n{err}");
}

#[test]
fn standard_modules_work_together_without_a_workspace() {
    assert_eq!(
        eval(include_str!("../../../tests/stdlib.nk")),
        r#"{ evens = [2, 4], first = 2, name = "demo", total = 6, valid = True, version = "1.0" }"#
    );
}

#[test]
fn folds_options_and_boolean_proofs_compute() {
    let src = r#"import Std.Nat
import Std.Bool
import Std.List as L
import Std.Option as O
-- These inferred dependent types must retain their named matches for replay.
doubleNegation = (x : Bool) => Bool.notNot x
identity = (x : Option Nat) => O.mapIdentity x
numbers = L.concat [[1, 2], [], [3]]
order : L.foldLeft (acc => n => 10 * acc + n) 0 numbers === 123
order = Refl
p : L.reverse numbers === [3, 2, 1]
p = Refl
main = [L.sum (L.map Nat.factorial numbers), Nat.pow 2 5,
        O.getOr 8 (L.head (L.filter Nat.isZero numbers)),
        O.getOr 0 (O.map Nat.succ (L.head numbers))]"#;
    assert_eq!(eval(src), "[9, 32, 8, 2]");
    reject(
        &src.replace("=== 123", "=== 321"),
        "cannot establish evidence",
    );
    reject("import Std.List\nmain = List.sum [True]", "expected Nat");
}

#[test]
fn vectors_keep_their_indices_across_aliases_patterns_and_folds() {
    let src = r#"import Std.Vec as V
import Std.Vec as W
import Std.Nat
first : W.Vec Nat 2 -> Nat
first = \{ V.Cons x _ => x; }
xs = W.Cons 4 (V.singleton 9)
ys : V.Vec Nat 2
ys = V.map Nat.succ xs
main = [first ys, V.head (W.tail ys), W.foldVec 0 (x => n => x + n) ys]"#;
    assert_eq!(eval(src), "[5, 10, 15]");
    reject(
        &src.replace("ys : V.Vec Nat 2", "ys : V.Vec Nat 3"),
        "Type mismatch",
    );
    reject(
        "import Std.Vec as V\nxs : V.Vec Nat 0\nxs = V.Nil\nmain = V.head xs",
        "Type mismatch",
    );
}

#[test]
fn record_and_build_helpers_enforce_evidence_and_keep_dependencies() {
    reject(
        "import Std.Record\nmain = Record.name { name = 1 }",
        "HasField",
    );
    reject(
        r#"import Std.Record
main = Record.withVersion "new" { version = "old" }"#,
        "Missing",
    );
    let src = r#"import Std.Build as B
main = pkgs => {
  r = B.bash pkgs.bash "x86_64-linux" "base" "echo hi";
  spec = B.appendArgs [pkgs.tool.out] (B.rename "changed" r);
  { first = package (B.withEnv { TOOL = pkgs.tool.out } spec),
    second = B.runCommand pkgs "x86_64-linux" "second" "echo test" }
}"#;
    let compile = |s: &str| {
        verify(naktam_db::compile(
            s.into(),
            vec!["bash".into(), "tool".into()],
        )?)
    };
    let graph = naktam_eval::graph(&compile(src).unwrap()).unwrap();
    assert_eq!(graph.nodes.len(), 2);
    let first = &graph.nodes[0];
    assert_eq!(first.name, "changed");
    assert_eq!(first.args.len(), 3);
    assert!(
        matches!(&first.args[2][0], naktam_eval::Part::Output(naktam_eval::Ref::Input(k)) if k == "tool")
    );
    assert_eq!(first.args[2], first.env["TOOL"]);
    assert!(
        matches!(&graph.nodes[1].builder[1], naktam_eval::Part::Output(naktam_eval::Ref::Input(k)) if k == "bash")
    );
    assert!(
        compile(&src.replace("TOOL =", "out ="))
            .unwrap_err()
            .to_string()
            .contains("reserved environment")
    );
    reject(
        r#"import Std.Build
main = p => Build.runCommand p "x86_64-linux" "test" "echo hi""#,
        "Member \"bash\"",
    );
}

#[test]
fn cli_bundles_source_and_does_not_load_a_lookalike_module() {
    let dir = tempfile::tempdir().unwrap();
    let cmd = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap()
    };
    let list = String::from_utf8(cmd(&["std"]).stdout).unwrap();
    for module in naktam_db::STANDARD_LIBRARY {
        assert!(list.lines().any(|line| line == module.name));
        assert_eq!(cmd(&["std", module.name]).stdout, module.source.as_bytes());
    }
    assert!(!cmd(&["std", "Std.Missing"]).status.success());
    std::fs::write(dir.path().join("Std.List.nk"), "invalid syntax!").unwrap();
    std::fs::write(
        dir.path().join("main.nk"),
        "import Std.List\nmain = List.sum [1, 2]",
    )
    .unwrap();
    let output = cmd(&["eval", "main.nk"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, b"3\n");
}
