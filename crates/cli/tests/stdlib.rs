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
fn open_imports_preserve_local_scope_and_reject_collisions() {
    let src = r#"!{ _ = "Std/List.nk", _ = "Std/Nat.nk" }
main = { xs = map succ [1, 2]; n = sum xs; sum = 3; n + sum }"#;
    assert_eq!(eval(src), "8");
    reject(
        r#"!{ _ = "Std/List.nk", _ = "Std/Option.nk" }"#,
        "conflicting unqualified import `map`",
    );
    reject(
        r#"!{ _ = "Std/List.nk" } sum = 0"#,
        "conflicting unqualified import `sum`",
    );
}

#[test]
fn export_records_preserve_declaration_identity_and_check_inline_values() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("Api.nk"),
        r#"!{ V = "Std/Vec.nk" }
private = 20
valid : private === 20
valid = Refl
{
  Vector = V.Vec, Empty = V.Nil, Add = V.Cons, transform = V.map,
  Just = Some, Nothing = None,
  proof = valid, n = private, answer = private + 22, id = x => x,
}"#,
    )
    .unwrap();
    let run = |text: &str| {
        std::fs::write(dir.path().join("Main.nk"), text).unwrap();
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(dir.path())
            .args(["eval", "Main.nk"])
            .output()
            .unwrap()
    };
    let result = run(r#"!{ A = "Api.nk" }
xs : A.Vector Nat 1
xs = A.transform (x => x + 1) (A.Add 2 A.Empty)
first : A.Vector Nat 1 -> Nat
first = \{ A.Add n _ => n; }
p : A.n === 20
p = A.proof
get : Option Nat -> Nat
get = \{ A.Just n => n; A.Nothing => 0; }
main = { n = A.id (first xs + get (A.Just A.answer)), flag = A.id True }"#);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"{ flag = True, n = 45 }\n");
    let result = run("!{ A = \"Api.nk\" }\nmain = A.private");
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("does not export `private`"));
    reject(
        "{ first = 1, second = first }",
        "Unknown identifier `first`",
    );
    reject("{ answer = 1 + True }", "Type mismatch");
    reject("{ answer = missing }", "Unknown identifier `missing`");
}

#[test]
fn folds_options_and_boolean_proofs_compute() {
    let src = r#"!{
  Nat = "Std/Nat.nk",
  Bool = "Std/Bool.nk",
  L = "Std/List.nk",
  O = "Std/Option.nk",
}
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
    reject(
        "!{ List = \"Std/List.nk\" }\nmain = List.sum [True]",
        "expected Nat",
    );
}

#[test]
fn vectors_keep_their_indices_across_aliases_patterns_and_folds() {
    let src = r#"!{ V = "Std/Vec.nk", W = "Std/Vec.nk", Nat = "Std/Nat.nk" }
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
        "!{ V = \"Std/Vec.nk\" }\nxs : V.Vec Nat 0\nxs = V.Nil\nmain = V.head xs",
        "Type mismatch",
    );
}

#[test]
fn record_and_build_helpers_enforce_evidence_and_keep_dependencies() {
    reject(
        "!{ Record = \"Std/Record.nk\" }\nmain = Record.name { name = 1 }",
        "HasField",
    );
    reject(
        r#"!{ Record = "Std/Record.nk" }
main = Record.withVersion "new" { version = "old" }"#,
        "Missing",
    );
    let src = r#"!{ B = "Std/Build.nk" }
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
        r#"!{ Build = "Std/Build.nk" }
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
        "!{ List = \"Std/List.nk\" }\nmain = List.sum [1, 2]",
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

#[test]
fn path_roots_and_kinds_survive_command_and_edit_construction() {
    let imports = r#"!{ P = "Std/Path.nk", C = "Std/Process.nk", F = "Std/File.nk", B = "Std/Build.nk" }
"#;
    let src = r#"main = {
  tool = P.bin P.output "my tool";
  cmd : C.Command P.Output = C.command tool ["a b", ""];
  C.argv (C.append cmd ["--end"])
}"#;
    assert_eq!(
        eval(&format!("{imports}{src}")),
        r#"["./bin/my tool", "a b", "", "--end"]"#
    );
    for expr in [
        r#"C.command (P.file P.work "notes") []"#,
        r#"P.dir (P.bin P.work "foo") "subdir""#,
        r#"F.Write (P.file P.output "notes") "text""#,
        r#"B.destination (P.file P.work "notes")"#,
        r#"F.Replace P.work "a" "b""#,
        r#"F.MakeDir (P.file P.work "a")"#,
        r#"B.process "system" "name" (C.command (P.bin P.output "self") [])"#,
        r#"(d : Drv) => F.Write (P.file (P.store d) "input") "text""#,
    ] {
        reject(&format!("{imports}main = {expr}"), "Type mismatch");
    }
}

#[test]
fn direct_process_needs_no_shell_and_keeps_context_in_each_argument() {
    use naktam_eval::{Part, Ref};
    let src = r#"!{ P = "Std/Path.nk", C = "Std/Process.nk", B = "Std/Build.nk" }
main = inputs => {
  tool = P.bin (P.store inputs.tool) "generator";
  file = P.file (P.store inputs.data) "input with spaces";
  cmd = C.command tool ["", "$(literal)", P.render file];
  { default = package (B.process "x86_64-linux" "generated" cmd) }
}"#;
    let v = verify(naktam_db::compile(src.into(), vec!["tool".into(), "data".into()]).unwrap())
        .unwrap();
    let graph = naktam_eval::graph(&v).unwrap();
    let node = &graph.nodes[0];
    assert!(
        node.builder
            .contains(&Part::Output(Ref::Input("tool".into())))
    );
    assert_eq!(node.args.len(), 3);
    assert_eq!(node.args[0], [Part::Literal(String::new())]);
    assert_eq!(node.args[1], [Part::Literal("$(literal)".into())]);
    assert!(node.args[2].contains(&Part::Output(Ref::Input("data".into()))));
}
