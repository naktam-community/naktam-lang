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
fn object_prelude_does_not_capture_existing_declarations() {
    assert_eq!(eval("output = x => x\nmain = output 1"), "1");
    assert_eq!(eval("Root ::= { Store : Root; }\nmain = Store"), "Store");
    check(include_str!("../../../Std/Path.nk")).unwrap();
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
    let v = check(src).unwrap();
    assert!(v.definitions()["first"].references_global("#index.absurd"));
    for suffix in [".head", ".tail"] {
        let (name, body) = v
            .definitions()
            .iter()
            .find(|(n, _)| n.ends_with(suffix))
            .unwrap();
        assert!(body.references_global("#index.absurd"), "{name}: {body}");
        if suffix == ".tail" {
            assert!(body.references_global("transport"));
        }
    }
    assert_eq!(naktam_eval::evaluate(&v).unwrap(), "[5, 10, 15]");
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
        r#"F.Template (P.file P.work "template") (P.file P.output "out") []"#,
        r#"F.Replace P.work "a" "b""#,
        r#"F.MakeDir (P.file P.work "a")"#,
        r#"B.process "system" "name" (C.command (P.bin P.output "self") [])"#,
        r#"B.process "system" "name" (C.command (P.tool "cc") [])"#,
        r#"(d : Drv) => F.Write (P.file (P.store d) "input") "text""#,
    ] {
        reject(&format!("{imports}main = {expr}"), "Type mismatch");
    }
}

#[test]
fn actions_check_roots_and_file_kinds_before_compilation() {
    let program = r#"!{ I = "Std/IO.nk", A = "Std/Action.nk", P = "Std/Path.nk", C = "Std/Process.nk", T = "Std/Task.nk" }
src = P.file P.work "src"
dest = P.file P.output "dest"
tool = P.bin P.work "tool"
main = EXPR"#;
    for expr in [
        "A.Install dest src",
        "A.Copy src dest",
        "A.Publish src dest",
        "A.Alias dest dest",
        "A.Symlink src dest",
        r#"A.Write src "text""#,
        r#"A.Directory P.output P.work "*""#,
        "A.run (C.command dest [])",
    ] {
        reject(&program.replace("EXPR", expr), "Type mismatch");
    }
    let plan = r#"(I.compile (A.program (T.serial [A.Publish tool (P.bin P.output "tool"),
        A.Execute (C.command tool ["", "join"]) [A.Set "FLAG" "a b"]]))).args"#;
    assert_eq!(
        eval(&program.replace("EXPR", plan)),
        r#"["./bin/tool", "./bin/tool", "./bin/tool", "", "join", "FLAG", "a b"]"#
    );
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

#[test]
fn c_plans_preserve_target_object_order_and_argument_boundaries() {
    let program = r#"!{ C = "Std/C.nk", T = "Std/Platform.nk", P = "Std/Path.nk",
    Cmd = "Std/Process.nk", L = "Std/List.nk" }
x86 = T.Linux T.X86_64
arm = T.Linux T.AArch64
cc = C.compiler x86 (P.tool "cc") (override C.defaults {
  standard = C.C17, definitions = [C.Define "FULL", C.DefineAs "MSG" "hello world"],
})
cross = C.compiler arm (P.tool "aarch64-linux-gnu-gcc") C.defaults
source = C.Unit P.work "main"
first = C.compile cc source
second = C.compile cc (C.Unit (P.dir P.work "src dir") "main")
out = P.executable P.work "app"
main = EXPR"#;
    let src = |expr: &str| program.replace("EXPR", expr);
    assert_eq!(
        eval(&src(
            "L.map Cmd.argv (C.commands (C.link cc out first [second] []))"
        )),
        concat!(
            r#"[["cc", "-std=c17", "-DFULL", "-DMSG=hello world", "-c", "-o", "./main.o", "./main.c"], "#,
            r#"["cc", "-std=c17", "-DFULL", "-DMSG=hello world", "-c", "-o", "./src dir/main.o", "./src dir/main.c"], "#,
            r#"["cc", "-o", "./app", "./main.o", "./src dir/main.o"]]"#,
        )
    );
    assert_eq!(eval(&src("T.system arm")), r#""aarch64-linux""#);
    for expr in [
        "C.link cc out first [C.compile cross source] []",
        "C.link cross out first [] []",
        r#"(d : Drv) => C.link cc out first [] [C.library arm (P.file (P.store d) "lib.a")]"#,
    ] {
        reject(&src(expr), "AArch64");
    }
    for expr in [
        "C.link cc out [] [] []",
        "C.link cc out source [] []",
        "C.link cc out first [] [second]",
        r#"C.link cc (P.bin P.output "app") first [] []"#,
        r#"C.compile cc (C.Unit P.output "source")"#,
        r#"C.compiler arm (P.file P.work "not-a-driver") C.defaults"#,
    ] {
        reject(&src(expr), "Type mismatch");
    }
}

#[test]
fn library_plans_require_pic_for_shared_links_and_compile_dual_inputs_once() {
    let program = r#"!{ C = "Std/C.nk", T = "Std/Platform.nk", P = "Std/Path.nk",
  Lib = "Std/Library.nk", Cmd = "Std/Process.nk", L = "Std/List.nk" }
host = T.Linux T.X86_64
cc = C.compiler host (P.tool "cc") C.defaults
ar = Lib.archiver host (P.tool "ar")
foreign = Lib.archiver (T.Linux T.AArch64) (P.tool "cross-ar")
unit = C.Unit P.work "test"
ordinary = C.compile cc unit
pic = C.compilePIC cc unit
inputs = Lib.Inputs pic []
plain = Lib.Inputs ordinary []
names = Lib.layout "z" "1" "1.4"
main = EXPR"#;
    let src = |expr: &str| program.replace("EXPR", expr);
    let argv = |plan: &str| {
        eval(&src(&format!(
            "L.map Cmd.argv (Lib.commands names ({plan}))"
        )))
    };
    assert_eq!(
        argv("Lib.Archive ar plain"),
        r#"[["cc", "-std=c11", "-c", "-o", "./test.o", "./test.c"], ["ar", "rcs", "./libz.a", "./test.o"]]"#
    );
    let split = argv("Lib.Separate ar cc Lib.defaults plain inputs");
    assert_eq!(split.matches(r#""-c""#).count(), 2);
    assert!(split.contains(r#"["ar", "rcs", "./libz.a", "./test.o"]"#));
    assert!(split.contains(r#""./libz.so.1.4", "./.pic/test.o""#));
    reject(
        &src("Lib.useArchive Lib.Shared"),
        "cannot establish evidence",
    );
    reject(
        &src("Lib.useShared Lib.Static"),
        "cannot establish evidence",
    );
    let dual = argv("Lib.Dual ar cc Lib.defaults inputs");
    assert_eq!(dual.matches("\"-fPIC\"").count(), 1);
    assert!(dual.contains(r#"["ar", "rcs", "./libz.a", "./.pic/test.o"]"#));
    assert!(dual.contains(r#"["cc", "-shared", "-Xlinker", "-soname", "-Xlinker", "libz.so.1", "-o", "./libz.so.1.4", "./.pic/test.o"]"#));
    assert_eq!(
        argv("Lib.Dynamic cc Lib.defaults inputs"),
        dual.replace(r#"["ar", "rcs", "./libz.a", "./.pic/test.o"], "#, "")
    );
    for bad in [
        "Lib.Separate ar cc Lib.defaults plain plain",
        "Lib.Dual ar cc Lib.defaults plain",
        "Lib.Dynamic cc Lib.defaults plain",
        "Lib.Inputs pic [ordinary]",
    ] {
        reject(&src(bad), "Std.C.PIC");
    }
    reject(&src("Lib.Archive foreign inputs"), "AArch64");
    let with_math = argv("Lib.Dependent cc Lib.defaults inputs [C.math host]");
    assert!(with_math.ends_with(r#""./.pic/test.o", "-lm"]]"#));
    reject(
        &src("Lib.Dependent cc Lib.defaults inputs [C.math (T.Linux T.AArch64)]"),
        "AArch64",
    );
    reject(&src("Lib.Dependent cc Lib.defaults plain []"), "Std.C.PIC");
    reject(&src("Lib.Inputs [] []"), "Type mismatch");
    reject(
        &src("{ p : Lib.Plan host Lib.Both = Lib.Archive ar inputs; p }"),
        "Type mismatch",
    );
}

#[test]
fn list_prepend_preserves_shared_tails_and_fold_order() {
    let src = r#"!{ L = "Std/List.nk" }
main = {
  tail = [2, 3, 4];
  prepend = listCons 1;
  a = prepend tail;
  b = listCons 0 tail;
  c = L.append a b;
  { same = c == [1, 2, 3, 4, 0, 2, 3, 4], shorter = a == tail, tail = tail }
}"#;
    assert_eq!(
        eval(src),
        "{ same = True, shorter = False, tail = [2, 3, 4] }"
    );
}

#[test]
fn task_plans_preserve_barriers_and_serialize_duplicate_output_keys() {
    let program = r#"!{ T = "Std/Task.nk", L = "Std/List.nk", Cmd = "Std/Process.nk", P = "Std/Path.nk" }
plan = (tail : List Text) => L.concat [T.serial ["before"],
  T.parallelBy (x => x) "a" tail, T.serial ["after"]]
show = (xs : T.Plan Text) => T.interpret (x => [x])
  (first => rest => L.concat [["[", first], rest, ["]"]]) xs
main = EXPR"#;
    let src = |expr: &str| program.replace("EXPR", expr);
    assert_eq!(
        eval(&src(r#"show (T.map (x => "${x}!") (plan ["b", "c"]))"#)),
        r#"["before!", "[", "a!", "b!", "c!", "]", "after!"]"#
    );
    assert_eq!(
        eval(&src(r#"show (plan ["b", "a"])"#)),
        r#"["before", "a", "b", "a", "after"]"#
    );
    assert_eq!(
        eval(&src(r#"T.flatten (plan ["b"])"#)),
        r#"["before", "a", "b", "after"]"#
    );
    reject(
        &src(
            r#"{ p : T.Plan (Cmd.Command P.Search) = T.serial [Cmd.command (P.bin P.output "x") []]; p }"#,
        ),
        "Type mismatch",
    );
}

#[test]
fn toolchain_resolution_checks_roles_manifest_and_target() {
    let src = |expr: &str| {
        format!(
            r#"!{{ TC = "Std/Toolchain.nk", T = "Std/Platform.nk", C = "Std/C.nk", P = "Std/Path.nk" }}
x86 = T.Linux T.X86_64
kit = TC.kit x86 ["gcc", "mkdir", "ar"]
cc = TC.compiler kit TC.GCC C.defaults
main = {expr}"#
        )
    };
    assert_eq!(eval(&src("P.render (C.tool cc)")), r#""gcc""#);
    assert_eq!(eval(&src("TC.manifest kit")), r#"["gcc", "mkdir", "ar"]"#);
    for (expr, message) in [
        ("TC.compiler kit TC.Ar C.defaults", "Type mismatch"),
        ("TC.archiver kit TC.GCC", "Type mismatch"),
        ("TC.compiler kit TC.CC C.defaults", r#"Member "cc""#),
        (
            r#"TC.compiler (TC.kit x86 ["gcc"]) TC.GCC C.defaults"#,
            r#"Member "mkdir""#,
        ),
        ("TC.resolve kit TC.PatchElf", r#"Member "patchelf""#),
        (
            "{ arm : C.Compiler (T.Linux T.AArch64) = cc; arm }",
            "Type mismatch",
        ),
    ] {
        reject(&src(expr), message);
    }
}

#[test]
fn wrapper_flags_are_canonical_and_fortify_levels_are_exclusive() {
    let flags = |level: &str| {
        eval(&format!(
            r#"!{{ TC = "Std/Toolchain.nk" }}
main = TC.nixHardening (override TC.hardened {{ bindNow = False, fortify = TC.{level}, zeroCallUsedRegs = False }})"#
        ))
    };
    for (level, switches) in [
        ("Unfortified", ""),
        ("Fortify2", "fortify "),
        ("Fortify3", "fortify fortify3 "),
    ] {
        assert_eq!(
            flags(level),
            format!(
                r#""format {switches}libcxxhardeningfast pic relro stackclashprotection stackprotector strictflexarrays1 strictoverflow""#
            )
        );
    }
}

#[test]
fn archives_require_tar_and_only_the_selected_decoder() {
    let src = |tools: &str, format: &str, extra: &str| {
        format!(
            r#"!{{ Ar = "Std/Archive.nk", T = "Std/Platform.nk", TC = "Std/Toolchain.nk", P = "Std/Path.nk" }}
kit = TC.kit (T.Linux T.X86_64) [{tools}]
plan = (exe : P.Path P.Store P.Executable) => {{
  format : Ar.Tar (P.Path P.Store P.Executable) = {format};
  Ar.extract kit format (tool => tool) Ar.SingleRoot {extra}
}}
main = True"#
        )
    };
    let tools = r#""tar", "xz""#;
    check(&src(tools, "Ar.Xz", "")).unwrap();
    check(&src(r#""tar""#, "Ar.Lzip exe", "")).unwrap();
    reject(&src(tools, "Ar.Gzip", ""), r#"Requires ["gzip"]"#);
    reject(&src(r#""xz""#, "Ar.Xz", ""), r#"Member "tar""#);
    reject(
        &src(tools, "Ar.Xz", r#"(P.file P.work "src")"#),
        "Type mismatch",
    );
}

#[test]
fn staged_io_keeps_effects_and_runtime_values_scoped() {
    let src = |expr: &str| {
        format!(
            r#"!{{ I = "Std/IO.nk", P = "Std/Path.nk", C = "Std/Process.nk" }}
file = P.file P.work "not-on-this-machine"
dest = P.file P.output "out"
caps = override I.none {{ readWork = True, writeOutput = True }}
read = I.read caps file
main = {expr}"#
        )
    };
    assert_eq!(
        eval(&src("(I.compile (I.bind read (I.write caps dest))).args")),
        r#"["./not-on-this-machine", "./out"]"#
    );
    for (expr, message) in [
        ("I.read I.none file", "cannot establish evidence"),
        (
            "I.execute caps (C.command (P.tool \"cc\") []) []",
            "cannot establish evidence",
        ),
        (
            "I.bind read (I.writeWork caps file)",
            "cannot establish evidence",
        ),
        (
            "I.bind (I.text I.none \"x\") (I.write I.none dest)",
            "cannot establish evidence",
        ),
        (
            "I.parallel caps (I.pure caps I.Done) []",
            "cannot establish evidence",
        ),
        ("I.bind read (b => I.pure I.none b)", "Type mismatch"),
        ("I.compile read", "Type mismatch"),
        ("I.read caps P.work", "Type mismatch"),
        ("I.Local \"untrusted\"", "Local"),
        ("I.Stage", "Stage"),
    ] {
        reject(&src(expr), message);
    }
}

#[test]
fn io_composition_unions_requirements_and_weakening_only_adds_permissions() {
    let src = |expr: &str| {
        format!(
            r#"!{{ I = "Std/IO.nk", P = "Std/Path.nk" }}
r = override I.none {{ readWork = True }}
w = override I.none {{ writeOutput = True }}
copy : I.IO (override r {{ writeOutput = True }}) I.Unit
copy = I.bindWith (I.read r (P.file P.work "src")) (I.write w (P.file P.output "dest"))
main = {expr}"#
        )
    };
    assert_eq!(
        eval(&src("I.compile (I.weaken I.build copy)")),
        eval(&src("I.compile copy"))
    );
    assert_eq!(
        eval(&src("(I.compile copy).args")),
        r#"["./src", "./dest"]"#
    );
    for caps in ["r", "w", "I.none"] {
        reject(
            &src(&format!("I.weaken {caps} copy")),
            "cannot establish evidence",
        );
    }
    for field in [
        "readWork",
        "writeWork",
        "writeOutput",
        "process",
        "parallel",
    ] {
        reject(
            &src(&format!(
                "I.weaken (override I.build {{ {field} = False }}) (I.pure I.build I.Done)"
            )),
            "cannot establish evidence",
        );
    }
}

#[test]
fn elf_installation_distinguishes_archives_dynamic_images_and_scripts() {
    let src = |expr: &str| {
        format!(
            r#"!{{ E = "Std/ELF.nk", P = "Std/Path.nk", TC = "Std/Toolchain.nk",
  T = "Std/Platform.nk", A = "Std/Action.nk", I = "Std/IO.nk" }}
host = T.Linux T.X86_64
kit = TC.kit host ["patchelf", "strip"]
src = P.file P.work "lib"
dest = P.file P.output "lib"
ar = E.Static src dest
so = E.Library src dest
exe = E.Executable (P.executable P.work "tool") (P.bin P.output "tool")
main = {expr}"#
        )
    };
    for product in ["exe", "ar", "so"] {
        let code = eval(&src(&format!("(I.compile (E.install {product})).image")));
        assert!(code.starts_with("<ELF x86_64:"));
        check(&src(&format!("E.strip kit {product}"))).unwrap();
        if product != "ar" {
            check(&src(&format!("E.shrink kit {product}"))).unwrap();
        }
    }
    reject(&src("E.shrink kit ar"), "cannot establish evidence");
    reject(&src("E.strip (TC.kit host []) so"), r#"Member "strip""#);
    reject(
        &src("E.shrink (TC.kit host []) exe"),
        r#"Member "patchelf""#,
    );
    for expr in [
        "E.Static dest src",
        "E.Executable src dest",
        "E.wrapperRpath dest",
        "E.strip kit dest",
        "A.InstallScript src dest",
    ] {
        reject(&src(expr), "Type mismatch");
    }
}

#[test]
fn cxx_requires_a_matching_driver_standard_and_object_language() {
    let src = |expr: &str| {
        format!(
            r#"!{{ C = "Std/C.nk", TC = "Std/Toolchain.nk", T = "Std/Platform.nk",
  P = "Std/Path.nk", L = "Std/List.nk", Cmd = "Std/Process.nk" }}
host = T.Linux T.X86_64
kit = TC.kit host ["mkdir", "cc", "c++"]
cc = TC.compiler kit TC.CC C.defaults
cxx = TC.cxxCompiler kit TC.CXX C.cxxDefaults
unit = C.Unit P.work "example"
obj = C.compile cxx unit
out = P.executable P.work "app"
main = {expr}"#
        )
    };
    assert_eq!(
        eval(&src(
            "L.map Cmd.argv (C.commands (C.link cxx out obj [] []))"
        )),
        r#"[["c++", "-std=c++17", "-c", "-o", "./example.o", "./example.cc"], ["c++", "-o", "./app", "./example.o"]]"#
    );
    reject(
        &src(r#"TC.cxxCompiler (TC.kit host ["cc", "mkdir"]) TC.CXX C.cxxDefaults"#),
        r#"Member "c++""#,
    );
    for expr in [
        "TC.compiler kit TC.CXX C.defaults",
        "TC.cxxCompiler kit TC.CC C.cxxDefaults",
        "TC.cxxCompiler kit TC.CXX C.defaults",
        "override C.cxxDefaults { standard = C.GNU23 }",
        "C.link cc out obj [] []",
        "C.link cxx out obj [C.compile cc unit] []",
        "C.link cxx out (C.compilePIC cxx unit) [] []",
    ] {
        reject(&src(expr), "Type mismatch");
    }
}

#[test]
fn feature_probes_share_the_compilers_target_and_options() {
    let src = |feature: &str, expr: &str| {
        format!(
            r#"!{{ F = "Std/Config.nk", T = "Std/Platform.nk", C = "Std/C.nk",
 P = "Std/Path.nk", I = "Std/IO.nk" }}
host = T.Linux T.X86_64
features : List (F.Requirement host)
features = [{{ feature = {feature}, define = C.Define "HAVE_FEATURE" }}]
cc = C.compiler host (P.tool "gcc") (override C.defaults {{ flags = ["-I./include directory"] }})
main = {expr}"#
        )
    };
    let args = "(I.compile (I.serial I.build (F.probe cc features))).args";
    let rendered = eval(&src(r#"F.Function "math.h" "pow""#, args));
    assert!(rendered.contains("#include <math.h>") && rendered.contains("sizeof(&pow)"));
    assert!(rendered.contains(
        r#""gcc", "-std=c11", "-I./include directory", "-fsyntax-only", "./naktam-probe.c""#
    ));
    assert!(eval(&src("F.SSE2", args)).contains("__SSE2__"));
    reject(&src("F.Neon", args), "AArch64");
    reject(
        &src(
            "F.SSE2",
            "F.probe (C.compiler (T.Linux T.AArch64) (P.tool \"arm-cc\") C.defaults) features",
        ),
        "AArch64",
    );
}

#[test]
fn native_lowering_rejects_invalid_locations_and_argument_contexts() {
    let src = |expr: &str| {
        format!(
            r#"!{{ M = "Std/Machine.nk", F = "Std/LinuxFile.nk" }}
main = {expr}"#
        )
    };
    for expr in [
        "M.run (M.ret M.arg)",
        "M.compile [] [] [M.arg]",
        "F.readInto F.stdout M.arg M.arg",
    ] {
        reject(&src(expr), "Type mismatch");
    }
    for (expr, error) in [
        ("M.compile [] [] [M.run M.arg]", "argv layout mismatch"),
        (
            "M.compile [] [] [M.run (M.constant 18446744073709551616)]",
            "exceeds 64 bits",
        ),
        (
            r#"{ image = (M.compile [] [] []).image, args = ["extra"] }"#,
            "argument count mismatch",
        ),
    ] {
        let invalid = check(&src(expr)).unwrap();
        let failure = naktam_eval::executable(&invalid).unwrap_err();
        assert!(format!("{failure:#}").contains(error), "{failure:#}");
    }
    for expr in [
        "inputs => M.compile [] [inputs.tool.out] [M.run M.arg]",
        "inputs => M.compile [] [] [M.run (M.string inputs.tool.out)]",
    ] {
        let program = verify(naktam_db::compile(src(expr), vec!["tool".into()]).unwrap()).unwrap();
        let failure = naktam_eval::executable(&program).unwrap_err();
        assert!(
            format!("{failure:#}").contains("context-free text"),
            "{failure:#}"
        );
    }
}

#[test]
fn generated_headers_preserve_macro_values() {
    let src = r#"!{ C = "Std/C.nk", Config = "Std/Config.nk" }
main = Config.header [C.Define "ENABLED", C.DefineAs "EMPTY" "", C.DefineAs "SIZE" "(1 + 2)"]"#;
    assert_eq!(
        eval(src),
        r##""#define ENABLED 1\n#define EMPTY \n#define SIZE (1 + 2)\n""##
    );
}

#[test]
fn workspaces_require_permission_and_writable_paths() {
    let src = |body: &str| {
        format!(
            r#"!{{ P = "Std/Path.nk", F = "Std/File.nk", Cmd = "Std/Process.nk",
  B = "Std/Build.nk", Perm = "Std/Permission.nk" }}
main = (d : Drv) => {body}"#
        )
    };
    for expr in [
        r#"F.writeText Perm.build (P.storeFile d) "bad""#,
        r#"F.outputText Perm.build (P.file P.work "file") "bad""#,
        r#"F.mkdir Perm.build (P.store d)"#,
        r#"F.importFile Perm.build (P.storeFile d) P.outputFile"#,
        r#"Cmd.command (P.storeFile d) []"#,
        r#"B.provided B.executable d.out"#,
    ] {
        reject(&src(expr), "Type mismatch");
    }
    for expr in [
        r#"F.writeText Perm.none (P.file P.work "file") "bad""#,
        r#"Cmd.execute Perm.none (Cmd.command (P.storeExecutable d) []) []"#,
    ] {
        reject(&src(expr), "cannot establish evidence");
    }
}

#[test]
fn persistent_link_checks_target_language_and_relocation() {
    let src = |body: &str| {
        format!(
            r#"!{{ P = "Std/Path.nk", C = "Std/C.nk", T = "Std/Platform.nk", B = "Std/Build.nk" }}
host = T.Linux T.X86_64
arm = T.Linux T.AArch64
example = (s : Store) => {{
  cc = C.ccAt host arm (P.bin (P.artifact s) "cross") C.defaults;
  obj = B.provided (C.objectSpec arm C.C C.PIC) s;
  {body}
}}
main = 0"#
        )
    };
    check(&src(r#"C.linkShared cc "lib" [obj]"#)).unwrap();
    for wrong in ["host C.C C.PIC", "arm C.Cxx C.PIC", "arm C.C C.Ordinary"] {
        reject(
            &src(&format!(
                r#"C.linkShared cc "lib" [B.provided (C.objectSpec {wrong}) s]"#
            )),
            "Type mismatch",
        );
    }
    reject(
        &src("bind (C.source C.Cxx s \"A\") (C.compileStoredPIC cc)"),
        "Type mismatch",
    );
}
