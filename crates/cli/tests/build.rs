use naktam_eval::{Export, Frontier, Part, Ref, evaluate};
use naktam_verify::{Verified, verify};

fn checked(src: &str) -> Verified {
    verify(naktam_db::compile(src.into(), vec!["tool".into()]).unwrap()).unwrap()
}
fn eval(src: &str) -> String {
    evaluate(&checked(src)).unwrap()
}

#[test]
fn pure_laws_and_checked_combinators() {
    let defs = r#"!{ B = "Std/Build.nk" }
f : Nat -> Build Nat
f = n => pure (n + 1)
g : Nat -> Build Nat
g = n => pure (n * 2)
m = pure 20
"#;
    for (lhs, rhs) in [
        ("bind (pure 20) f", "f 20"),
        ("bind m pure", "m"),
        ("bind (bind m f) g", "bind m (x => bind (f x) g)"),
    ] {
        assert_eq!(
            eval(&format!("{defs}main = {lhs}")),
            eval(&format!("{defs}main = {rhs}"))
        );
    }
    let src = format!(
        r#"{defs}
step : Nat -> Option Nat -> Build Nat
step = n => \{{ None => pure n; Some x => f (n + x); }}
main = bind m (n => B.both (B.traverse (step n) [None, Some 1])
 (B.then (pure 0) (B.sequence [B.apply (pure (x => x + n)) m, g n])))"#
    );
    assert_eq!(eval(&src), "{ first = [20, 22], second = [40, 40] }");
    assert_eq!(eval(&format!("{defs}main = B.traverse f []")), "[]");
}

#[test]
fn failure_does_not_enter_the_continuation() {
    let src = r#"m : Build Nat
m = failBuild "stop"
main : Build Nat
main = bind m (n => failBuild "wrong")"#;
    assert_eq!(
        evaluate(&checked(src)).unwrap_err().to_string(),
        "build failed: stop"
    );
}

#[test]
fn symbolic_laws_preserve_selected_outputs_and_defer_unknown_keys() {
    for expr in [
        "bind m f",
        "bind (bind m pure) f",
        "bind m (s => bind (pure s) f)",
    ] {
        let src = format!(
            r#"main = p => {{
          selected = output p.tool "dev";
          m = readText selected;
          f : Text -> Build Objects = key => pure (Exports [ExportStore key selected]);
          {expr} }}"#
        );
        let v = checked(&src);
        let graph = naktam_nix::lower(&v).unwrap();
        assert!(graph.outputs.is_empty() && graph.nodes.is_empty());
        assert_eq!(
            graph.deferred,
            Some(Frontier::ReadText(Export::Selected {
                drv: Ref::Input("tool".into()),
                name: "dev".into()
            }))
        );
        assert!(
            naktam_nix::register(&v, Default::default())
                .unwrap_err()
                .to_string()
                .contains("deferred Build")
        );
    }
}

#[test]
fn computed_exports_forward_identity_and_reject_duplicates() {
    let src = r#"main = p => bind (pure "tool") (key => pure (Exports [ExportDrv key p.tool, ExportStore "dev" (output p.tool "dev")]))"#;
    let g = naktam_nix::lower(&checked(src)).unwrap();
    assert_eq!(g.inputs["tool"], g.outputs["tool"]);
    assert!(g.nodes.is_empty());
    assert!(
        naktam_nix::lower(&checked(
            &src.replace("ExportStore \"dev\"", "ExportStore key")
        ))
        .unwrap_err()
        .to_string()
        .contains("duplicate export")
    );
    for bad in [
        "main = TextRef \"fake\"",
        "main = store (pure (x => x))",
        "main = store (pure 1)",
    ] {
        assert!(verify(naktam_db::compile(bad.into(), vec![]).unwrap()).is_err());
    }
}

#[test]
fn persistence_does_not_inline_or_duplicate_shared_producers() {
    let src = r#"main = p => bind (store (readText (output p.tool "dev"))) (r =>
      bind (store (load r)) (s => pure { first = refStore r, again = refStore r, second = refStore s }))"#;
    let g = naktam_nix::lower(&checked(src)).unwrap();
    assert_eq!(g.nodes.len(), 2);
    assert_eq!(g.outputs["first"], g.outputs["again"]);
    assert_eq!(
        g.nodes[0].args[0],
        [Part::Named {
            drv: Ref::Input("tool".into()),
            name: "dev".into()
        }]
    );
    assert_eq!(g.nodes[1].args[0], [Part::Output(Ref::Node(0))]);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_text_closure_matches_reference_and_checks_utf8() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let defs = r#"!{ B = "Std/Build.nk", L = "Std/List.nk" }
wrap : Text -> Text -> Text
wrap = prefix => x => "${prefix}${x}!"
transform : Text -> Text
transform = x => { ys = L.map (wrap "✓") [x,x]; foldList (a => b => "${a}${b}") "" ys }
"#;
    let src = format!(
        r#"{defs}main = p => bind (store (B.map transform (readText (output p.tool "out")))) (r => pure {{ default = refStore r }})"#
    );
    let g = naktam_nix::lower(&checked(&src)).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    let bin = file("builder");
    fs::write(&bin, g.nodes[0].image.as_ref().unwrap()).unwrap();
    fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
    let run = |data: &[u8]| {
        fs::write(file("input"), data).unwrap();
        Command::new(&bin)
            .arg(file("input"))
            .arg(file("output"))
            .status()
            .unwrap()
    };
    for text in ["", "é🐧漢字", "sample"] {
        let expected = eval(&format!("{defs}main = transform \"{text}\""));
        assert!(run(text.as_bytes()).success());
        assert_eq!(
            format!("{:?}", fs::read_to_string(file("output")).unwrap()),
            expected
        );
        fs::remove_file(file("output")).unwrap();
    }
    for bad in [
        &[0xff][..],
        &[0xc0, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xe2, 0x80],
    ] {
        assert_eq!(run(bad).code(), Some(65));
        assert!(!file("output").exists());
    }
}

#[test]
fn objects_identity_and_composition() {
    for body in ["pure", "xs => bind (pure xs) pure"] {
        let src = format!("main : Objects -> Build Objects\nmain = {body}");
        let g = naktam_nix::lower(&checked(&src)).unwrap();
        assert_eq!(g.inputs, g.outputs);
        assert!(g.nodes.is_empty());
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_runtime_branches_and_bytes() {
    use std::{fs, process::Command};
    let src = r#"!{ B = "Std/Build.nk", L = "Std/List.nk" }
Tree ::= Leaf Nat | Branch Tree Tree
sum : Tree -> Nat
sum = \{ Leaf n => n; Branch a b => sum a + sum b; }
transform : Text -> List Nat
transform = s => {
  choose : Bool -> Nat = \{ True => 65; False => 66; };
  big = 184467440737095516170;
  f = n => {
    t = Branch (Leaf n) (Leaf big);
    doubled = ((sum t) * 6) / 3;
    choose ((doubled - (big * 2)) == 240)
  };
  L.map f (utf8Bytes s)
}
main = p => bind (persistBytes (B.map transform (readText (output p.tool "out")))) (s => pure { default = s })"#;
    let g = naktam_nix::lower(&checked(src)).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let file = |s: &str| dir.path().join(s);
    let native = g.nodes[0].native.as_ref().unwrap();
    let selected = naktam_eval::selected_graph(&checked(src), "default").unwrap();
    assert_eq!(
        selected.nodes[0].native.as_ref().unwrap().source,
        native.source
    );
    fs::write(file("builder.rs"), &native.source).unwrap();
    assert!(
        Command::new("rustc")
            .args(["--edition=2024", "builder.rs"])
            .current_dir(dir.path())
            .status()
            .unwrap()
            .success()
    );
    for (input, expected) in [("x!x", "ABA"), ("漢", "BBB"), ("", "")] {
        fs::write(file("input"), input).unwrap();
        assert!(
            Command::new(file("builder"))
                .env("out", file("output"))
                .arg(file("input"))
                .status()
                .unwrap()
                .success()
        );
        assert_eq!(fs::read_to_string(file("output")).unwrap(), expected);
    }
}

#[test]
fn versioned_data_round_trips_and_rejects_malformed_payloads() {
    let run = |body: &str| {
        eval(&format!(
            r#"!{{ C = "Std/Codec.nk", L = "Std/List.nk" }}
main = {body}"#
        ))
    };
    for (ty, x, expected) in [
        (
            "C.natural",
            "[0,1,255,256,511]",
            "Some [0, 1, 255, 256, 511]",
        ),
        ("C.bytes", "[[],[0,1,255]]", "Some [[], [0, 1, 255]]"),
        (
            "C.list C.text",
            r#"[[""],[],["🐧", "a"]]"#,
            r#"Some [[""], [], ["🐧", "a"]]"#,
        ),
    ] {
        assert_eq!(
            run(&format!(
                "{{ c = C.list ({ty}); C.decode c (C.encode c {x}) }}"
            )),
            expected
        );
    }
    for invalid in [
        "C.decode C.text []",
        "C.decode C.text [1]",
        "C.decode C.text [78,1,75,1,2,1,1,1,0,0]",
        "C.decode C.text [78,1,75,1,1,1,1,1,0,255,1,0]",
        "C.decode C.text (L.append (C.encode C.text \"ok\") [0])",
        "C.decode C.text (C.encode C.bytes [97])",
        "C.natural.decode [1,0]",
        "C.natural.decode [256]",
        "C.bytes.decode [300]",
    ] {
        assert_eq!(run(invalid), "None", "{invalid}");
    }
    let v = checked("main = p => utf8Bytes p.tool.out");
    assert!(format!("{:#}", evaluate(&v).unwrap_err()).contains("context-free"));
}

#[test]
fn task_batches_keep_independent_dependencies_and_staging_keeps_capabilities() {
    let src = r#"!{ T = "Std/Task.nk" }
main = p => {
  tasks = T.map (name => readText (output p.tool name)) (T.parallelBy (x => x) "dev" ["out"]);
  bind (T.sequence tasks) (xs => pure { default = p.tool })
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    let frontier = graph.deferred.unwrap();
    assert!(matches!(frontier, Frontier::Independent(_)));
    assert_eq!(frontier.inputs().len(), 2);
    let program = r#"!{ IO = "Std/IO.nk", T = "Std/Task.nk" }
main = IO.compileBuild (IO.scheduleBuild IO.build (T.serial [pure (IO.pure IO.build IO.Done)]))"#;
    let staged = program
        .replace("IO.compileBuild", "IO.compile")
        .replace("IO.scheduleBuild", "IO.schedule")
        .replace(
            "pure (IO.pure IO.build IO.Done)",
            "IO.pure IO.build IO.Done",
        );
    assert_eq!(
        naktam_eval::executable(&checked(program)).unwrap(),
        naktam_eval::executable(&checked(&staged)).unwrap()
    );
    let restricted = program.replace("IO.build", "IO.none");
    assert!(verify(naktam_db::compile(restricted, vec![]).unwrap()).is_err());
}
