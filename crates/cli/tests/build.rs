use naktam_eval::{Export, Frontier, Part, Ref, evaluate};
use naktam_verify::{Verified, verify};

fn checked(src: &str) -> Verified {
    verify(naktam_db::compile(src.into(), vec!["tool".into()]).unwrap()).unwrap()
}
fn eval(src: &str) -> String {
    evaluate(&checked(src)).unwrap()
}

#[test]
fn monadic_blocks_require_an_explicit_computation_result() {
    let bad = naktam_db::compile("main = { x <- pure 1; x + 1 }".into(), vec![])
        .and_then(|program| verify(program).map(|_| ()));
    assert!(
        bad.is_err(),
        "an ordinary final value must not be implicitly lifted"
    );
}

#[test]
fn monadic_blocks_are_equivalent_to_explicit_build_bind() {
    let block = r#"main = {
      x : Nat <- pure 20;
      _ <- pure x;
      y = x + 1;
      pure y
    }"#;
    assert_eq!(
        eval(block),
        eval("main = bind (pure 20) (x => bind (pure x) (ignored => pure (x + 1)))")
    );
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
step : Nat -> Maybe Nat -> Build Nat
step = n => \{{ Nothing => pure n; Just x => f (n + x); }}
main = bind m (n => B.both (B.traverse (step n) [Nothing, Just 1])
 (B.then (pure 0) (B.sequence [B.apply (pure (x => x + n)) m, g n])))"#
    );
    assert_eq!(eval(&src), "{ first = [20, 22], second = [40, 40] }");
    assert_eq!(eval(&format!("{defs}main = B.traverse f []")), "[]");
}

#[test]
fn independent_returns_an_ordinary_product_and_shares_selected_outputs() {
    let src = r#"!{ R = "Std/Record.nk" }
left = independent @{Nat} @{Text} (pure 7)
main = bind (left (pure "ok")) (p => pure (R.put "first" (p.first + 1) p))"#;
    assert_eq!(eval(src), r#"{ first = 8, second = "ok" }"#);

    let program = checked(
        r#"make = (name : Text) => drv { name = name, system = "os", builder = "cmd", args = [], outputs = ["out", "dev"] }
main = {
  d = make "shared";
  pair <- independent (pure d) (pure (output d "dev"));
  pure pair
}"#,
    );
    let graph = naktam_eval::graph(&program).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    assert_eq!(graph.outputs["first"], Export::Drv(Ref::Node(0)));
    assert_eq!(
        graph.outputs["second"],
        Export::Selected {
            drv: Ref::Node(0),
            name: "dev".into()
        }
    );

    let lazy = checked(
        r#"main = p => independent (pure p.tool)
  (pure (drv { name = "unused", system = "os", builder = "cmd", args = [] }))"#,
    );
    let first = naktam_eval::selected_graph(&lazy, "first").unwrap();
    assert_eq!(first.outputs["first"], first.inputs["tool"]);
    assert!(first.nodes.is_empty());
}

#[test]
fn independent_text_specialization_does_not_force_unused_pure_fields() {
    // utf8Bytes would reject contextual text if the second field were
    // forced. The real read must still appear once, with its named output.
    let program = checked(
        r#"main = p => {
  job = independent (readText (output p.tool "dev")) (pure (utf8Bytes p.tool.out));
  result <- persistText (bind job (pair => pure pair.first));
  pure { default = result }
}"#,
    );
    let graph = naktam_eval::graph(&program).unwrap();
    let [node] = graph.nodes.as_slice() else {
        panic!()
    };
    assert!(node.image.is_some());
    assert_eq!(node.args.len(), 2); // input and output placeholder
    assert_eq!(
        node.args[0],
        [Part::Named {
            drv: Ref::Input("tool".into()),
            name: "dev".into()
        }]
    );
}

#[test]
fn failure_does_not_enter_the_continuation() {
    let src = r#"m : Build Nat
m = failBuild "stop"
main : Build Nat
main = bind m (n => failBuild "wrong")"#;
    let block = src.replace(
        "bind m (n => failBuild \"wrong\")",
        "{ _ <- m; failBuild \"wrong\" }",
    );
    for program in [src, &block] {
        assert_eq!(
            evaluate(&checked(program)).unwrap_err().to_string(),
            "build failed: stop"
        );
    }
}

#[test]
fn symbolic_laws_preserve_selected_outputs_and_defer_unknown_keys() {
    for expr in [
        "bind m f",
        "{ s <- m; f s }",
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
    let block = r#"main = p => {
        r <- store (readText (output p.tool "dev"));
        s <- store (load r);
        pure { first = refStore r, again = refStore r, second = refStore s }
    }"#;
    let linear = naktam_nix::lower(&checked(block)).unwrap();
    assert_eq!(
        serde_json::to_value(&linear).unwrap(),
        serde_json::to_value(&g).unwrap()
    );
    for (left, right) in linear.nodes.iter().zip(&g.nodes) {
        assert_eq!(left.image, right.image);
    }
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
    // Route the very same function through the general compiler by requesting
    // raw bytes. The extra pure bind must not change the observable result.
    let bytes_src = format!(
        r#"{defs}main = p => {{
        m = bind (readText (output p.tool "out")) pure;
        bind (persistBytes (B.map (x => utf8Bytes (transform x)) m)) (s => pure {{ default = s }})
    }}"#
    );
    let general = naktam_nix::lower(&checked(&bytes_src)).unwrap();
    assert_eq!(g.nodes[0].args[0], general.nodes[0].args[0]);
    install(&file("general"), general.nodes[0].native.as_ref().unwrap());
    let general_run = || {
        Command::new(file("general"))
            .arg(file("input"))
            .env("out", file("bytes"))
            .output()
            .unwrap()
    };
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
        assert!(general_run().status.success());
        assert_eq!(
            fs::read(file("bytes")).unwrap(),
            fs::read(file("output")).unwrap()
        );
        fs::remove_file(file("bytes")).unwrap();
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
        assert!(!general_run().status.success());
        assert!(!file("bytes").exists());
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
Tree ::= { Leaf : Nat -> Tree; Branch : Tree -> Tree -> Tree; }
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
        selected.nodes[0].native.as_ref().unwrap().image().unwrap(),
        native.image().unwrap()
    );
    install(&file("builder"), native);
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
fn known_persistence_reuses_only_the_wire_bytes() {
    let src = r#"!{ B = "Std/Build.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { encode = x => utf8Bytes "wire" }
main = {
  r <- B.persist codec (pure "source");
  key <- B.load r;
  pure (Exports [B.exportRef key r, B.exportRef "alias" r])
}"#;
    let g = naktam_nix::lower(&checked(src)).unwrap();
    assert!(g.generator.is_none() && g.deferred.is_none());
    assert_eq!(g.nodes.len(), 1);
    assert_eq!(
        g.outputs["wire"],
        Export::Selected {
            drv: Ref::Node(0),
            name: "out".into()
        }
    );
    assert_eq!(g.outputs["wire"], g.outputs["alias"]);
    for invalid in [
        src.replace(
            "B.load r",
            "B.load (B.reference (override codec { tag = [2] }) (refStore r))",
        ),
        src.replace(
            "B.persist codec (pure \"source\")",
            "B.persistBytes (pure [119,105,114,101])",
        )
        .replace("B.load r", "B.load (B.reference codec (refStore r))"),
    ] {
        let error = naktam_nix::lower(&checked(&invalid)).unwrap_err();
        assert!(
            format!("{error:#}").contains("invalid persisted data"),
            "{error:#}"
        );
    }
}

#[test]
fn persistence_keeps_captures_and_suspended_producers_deferred() {
    let src = r#"!{ B = "Std/Build.nk" }
constant : Store -> List Nat
constant = s => [42]
nested : Drv -> List Nat
nested = d => [42]
main = p => {
  bytes <- B.persistBytes (pure (PAYLOAD));
  xs <- load bytes;
  pure { default = refStore bytes }
}"#;
    // A closure can capture an input even if its result is a constant.
    let captured = src.replace("PAYLOAD", r#"constant (output p.tool "dev")"#);
    let nested = src.replace(
        "PAYLOAD",
        r#"nested (package (B.recipe "inner" "linux" "builder" []))"#,
    );
    for program in [&captured, &nested] {
        let g = naktam_nix::lower(&checked(program)).unwrap();
        assert_eq!(g.nodes.len(), 1);
        assert!(g.generator.is_some());
        assert_eq!(
            g.deferred,
            Some(Frontier::ReadBytes(Export::Selected {
                drv: Ref::Node(0),
                name: "out".into()
            }))
        );
        if program == &captured {
            assert!(!g.nodes[0].args.is_empty());
        } else {
            assert!(g.nodes[0].native.as_ref().unwrap().generator);
        }
    }
    // Exporting the reference alone must not force the encoding computation.
    let suspended = src
        .replace("PAYLOAD", "utf8Bytes p.tool.out")
        .replace("xs <- load bytes;", "");
    let g = naktam_nix::lower(&checked(&suspended)).unwrap();
    assert!(g.deferred.is_none());
    assert_eq!(g.nodes.len(), 1);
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
            "Just [0, 1, 255, 256, 511]",
        ),
        ("C.bytes", "[[],[0,1,255]]", "Just [[], [0, 1, 255]]"),
        (
            "C.list C.text",
            r#"[[""],[],["🐧", "a"]]"#,
            r#"Just [[""], [], ["🐧", "a"]]"#,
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
        assert_eq!(run(invalid), "Nothing", "{invalid}");
    }
    let v = checked("main = p => utf8Bytes p.tool.out");
    assert!(format!("{:#}", evaluate(&v).unwrap_err()).contains("context-free"));
}

#[test]
fn task_batches_keep_independent_dependencies() {
    let src = r#"!{ T = "Std/Task.nk" }
main = p => {
  tasks = T.map (name => readText (output p.tool name)) (T.parallelBy (x => x) "dev" ["out"]);
  bind (T.sequence tasks) (xs => pure { default = p.tool })
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    let frontier = graph.deferred.unwrap();
    assert!(matches!(frontier, Frontier::Independent(_)));
    assert_eq!(frontier.inputs().len(), 2);
}

#[test]
fn ordinary_bytes_validate_and_clip() {
    let run = |body: &str| eval(&format!("!{{ X = \"Std/Bytes.nk\" }}\nmain = {body}"));
    assert_eq!(run("X.fromOctets [0,256]"), "Nothing");
    assert_eq!(run("X.length X.empty"), "0");
    assert_eq!(
        run(r#"X.decodeUtf8 (X.slice 0 1 (X.encodeUtf8 "é"))"#),
        "Nothing"
    );
    assert_eq!(
        run(r#"X.toOctets (X.slice 1 999999999999999999999999 (X.encodeUtf8 "a漢"))"#),
        "[230, 188, 162]"
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn ordinary_bytes_differential() {
    use std::{fs, process::Command};
    let defs = r#"!{ X = "Std/Bytes.nk", B = "Std/Build.nk", L = "Std/List.nk" }
transform : X.Bytes -> Build X.Bytes
transform = input => {
  pair = { original = input, n = X.length input + 184467440737095516170 };
  part = start => b => X.slice start (pair.n - 184467440737095516170) b;
  f = part 0;
  xs = L.map f [pair.original, X.empty];
  (\{ True => failBuild "stopped"; False => pure (foldList X.append X.empty xs); }) (X.toOctets input == [33])
}
"#;
    let src = format!(
        r#"{defs}main = p => bind (X.persist (bind (X.read (output p.tool "dev")) transform)) (r => pure {{ default = refStore r, alias = refStore r }})"#
    );
    let graph = naktam_nix::lower(&checked(&src)).unwrap();
    assert_eq!(graph.outputs["default"], graph.outputs["alias"]);
    assert_eq!(graph.nodes.len(), 1);
    let dir = tempfile::tempdir().unwrap();
    let file = |s: &str| dir.path().join(s);
    install(&file("builder"), graph.nodes[0].native.as_ref().unwrap());
    for data in [&[][..], &[0], &[0xff, 0, 0x80], "é漢".as_bytes(), b"!"] {
        fs::write(file("input"), data).unwrap();
        let result = Command::new(file("builder"))
            .env("out", file("output"))
            .arg(file("input"))
            .output()
            .unwrap();
        let reference = evaluate(&checked(&format!(
            r#"{defs}main = (\{{ Just x => B.map X.toOctets (transform x); Nothing => failBuild "bad"; }}) (X.fromOctets {data:?})"#
        )));
        if data == b"!" {
            assert!(reference.unwrap_err().to_string().contains("stopped"));
            assert!(!result.status.success() && !file("output").exists());
            assert!(String::from_utf8_lossy(&result.stderr).contains("stopped"));
        } else {
            assert!(result.status.success(), "{result:?}");
            assert_eq!(
                reference.unwrap(),
                format!("{:?}", fs::read(file("output")).unwrap())
            );
            fs::remove_file(file("output")).unwrap();
        }
    }
}

#[test]
fn products_forward_names_and_keep_generated_sources_opaque() {
    let src = r#"!{ B = "Std/Build.nk", C = "Std/C.nk", P = "Std/Path.nk", T = "Std/Platform.nk" }
main = p => {
  host = T.Linux T.X86_64;
  cc = C.ccAt host (T.Linux T.AArch64) (P.bin (P.store p.tool) "cross-gcc") C.defaults;
  source = B.select B.file p.tool "dev";
  bind (C.generated C.C "A" source) (input => bind (C.compileStoredPIC cc input) (obj =>
    bind (C.linkShared cc "linked" [obj]) (lib => pure (Exports [B.exportRef "file" source,
      B.exportRef "first" obj, B.exportRef "alias" obj, B.exportRef "default" lib]))))
}"#;
    let g = naktam_nix::lower(&checked(src)).unwrap();
    assert!(g.deferred.is_none());
    assert_eq!(g.nodes.len(), 2);
    assert_eq!(g.nodes[0].system, "x86_64-linux");
    assert_eq!(g.outputs["first"], g.outputs["alias"]);
    assert_eq!(
        g.outputs["file"],
        Export::Selected {
            drv: Ref::Input("tool".into()),
            name: "dev".into()
        }
    );
    assert!(
        g.nodes[0]
            .args
            .iter()
            .flatten()
            .any(|p| matches!(p,Part::Named{name,..} if name == "dev"))
    );
    assert_eq!(
        g.nodes[1].args.last().unwrap(),
        &[Part::Output(Ref::Node(0))]
    );
    for bad in ["", "..", "../a", "a/b", "-o", "A.c", "B C", "é"] {
        let invalid = src.replace("C.C \"A\" source", &format!("C.C {bad:?} source"));
        assert!(
            naktam_nix::lower(&checked(&invalid))
                .unwrap_err()
                .to_string()
                .contains("invalid source name")
        );
    }
}

#[test]
fn workspace_sequencing_and_lifetime() {
    let defs = r#"!{ B = "Std/Build.nk", F = "Std/File.nk", P = "Std/Path.nk",
        T = "Std/Platform.nk", Perm = "Std/Permission.nk", Cmd = "Std/Process.nk" }
env = B.environment Perm.build (T.Linux T.X86_64) ""
main = p => bind (B.construct env "example" (w => {
    write = F.writeText w (P.file P.work "file") "contents";
    unused = F.mkdir w (P.dir P.work "unused");
    command = Cmd.execute w (Cmd.command (P.storeExecutable p.tool) []) [];
"#;
    let lower = |body: &str| {
        naktam_nix::lower(&checked(&format!(
            "{defs}{body}\n}})) (d => pure {{ default = d }})"
        )))
    };
    let g = lower("B.then write (bind command (ignored => write))").unwrap();
    assert_eq!(g.nodes.len(), 1);
    let workspace = g.nodes[0].workspace.as_ref().unwrap();
    let ops = workspace
        .operations
        .iter()
        .map(|op| op.op.as_str())
        .collect::<Vec<_>>();
    assert_eq!(ops, ["write", "run", "write"]);
    for body in [
        "B.then write (readText (output p.tool \"out\"))",
        "B.construct env \"foreign\" (other => write)",
        "persistBytes (B.then write (pure []))",
    ] {
        let error = lower(body).unwrap_err();
        assert!(format!("{error:#}").contains("workspace"), "{error:#}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn install(path: &std::path::Path, native: &naktam_eval::Native) {
    use std::{fs, os::unix::fs::PermissionsExt};
    let bytes = native.image().unwrap();
    fs::write(path, bytes).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn independent_products_agree_in_text_and_native_continuations() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    // The outer pair is a suspended Both. The inner pair is created only
    // inside the continuation, exercising the native independent host tag.
    let src = r#"main = p => {
  job = {
    outer <- independent (readText (output p.tool "dev")) (readText (output p.tool "out"));
    inner <- independent (pure outer.second) (pure outer.first);
    pure "${inner.first}:${inner.second}"
  };
  result <- persistText job;
  pure { default = result }
}"#;
    let native = src.replace(
        "persistText job",
        "persistBytes (bind job (s => pure (utf8Bytes s)))",
    );
    let dir = tempfile::tempdir().unwrap();
    let file = |s: &str| dir.path().join(s);
    fs::write(file("dev"), "headers").unwrap();
    fs::write(file("out"), "program").unwrap();
    for (text, source) in [(true, src), (false, native.as_str())] {
        let graph = naktam_eval::graph(&checked(source)).unwrap();
        let [node] = graph.nodes.as_slice() else {
            panic!()
        };
        assert_eq!(
            node.args[0],
            [Part::Named {
                drv: Ref::Input("tool".into()),
                name: "dev".into()
            }]
        );
        assert_eq!(node.args[1], [Part::Output(Ref::Input("tool".into()))]);
        let exe = file("builder");
        let out = file("result");
        let mut run = Command::new(&exe);
        run.env_clear().arg(file("dev")).arg(file("out"));
        if text {
            fs::write(&exe, node.image.as_ref().unwrap()).unwrap();
            fs::set_permissions(&exe, fs::Permissions::from_mode(0o755)).unwrap();
            run.arg(&out);
        } else {
            install(&exe, node.native.as_ref().unwrap());
            run.env("out", &out);
        }
        assert!(run.status().unwrap().success());
        assert_eq!(fs::read_to_string(&out).unwrap(), "program:headers");
        fs::remove_file(out).unwrap();
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_workspace_sequences_capture_once_and_preserves_bytes() {
    use std::{fs, process::Command};
    let src = r#"!{ B = "Std/Build.nk", P = "Std/Path.nk", F = "Std/File.nk",
        T = "Std/Platform.nk", Perm = "Std/Permission.nk", X = "Std/Bytes.nk", Cmd = "Std/Process.nk" }
main = p => {
    env = B.environment Perm.build (T.Linux T.X86_64) "";
    job = B.workspaceBytes env "capture" (w => {
        sh = P.storeExecutable p.tool;
        file = P.file P.work "log";
        append = Cmd.execute w (Cmd.command sh ["-c", "printf a >> log"]) [];
        unused = Cmd.execute w (Cmd.command sh ["-c", "exit 19"]) [];
        capture = Cmd.capture w (Cmd.command sh ["-c", "printf b >> log; printf '\\000\\377'"]) [];
        B.then append (B.then append (bind capture (data =>
            B.map (log => X.append log (X.append data data)) (F.readLocal w file))))
    });
    bind job (r => pure { default = refStore r })
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    let d = &graph.nodes[0];
    let native = d.native.as_ref().unwrap();
    assert!(!native.generator);
    let dir = tempfile::tempdir().unwrap();
    let builder = dir.path().join("builder");
    install(&builder, native);
    let out = dir.path().join("out");
    let args = d.args.iter().map(|xs| {
        xs.iter()
            .map(|x| match x {
                Part::Literal(s) => s.as_str(),
                Part::Output(Ref::Input(k)) if k == "tool" => "/bin/sh",
                _ => panic!("unexpected argument {x:?}"),
            })
            .collect::<String>()
    });
    let result = Command::new(builder)
        .args(args)
        .current_dir(dir.path())
        .env_clear()
        .env("PATH", "")
        .env("out", &out)
        .env("naktamProduct", "bytes")
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(fs::read(out).unwrap(), b"aab\0\xff\0\xff");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn pure_function_compiles_without_store_or_nix_backend() {
    use std::{fs, process::Command};
    let defs = r#"!{ L = "Std/List.nk" }
transform : Nat -> List Nat -> List Nat
transform = offset => xs => {
    large = 18446744073709551615;
    step = delta => x => ((large + x + delta) * 9 / 9) - large;
    L.map (step offset) xs
}
value = transform 2 [0, 1, 253]
"#;
    let expected = eval(&format!("{defs}main = value"));
    let verified = checked(&format!(
        "{defs}main = bind (persistBytes (pure value)) (file => pure {{ default = file }})"
    ));
    let graph = naktam_eval::graph(&verified).unwrap();
    let node = &graph.nodes[0];
    assert!(node.args.is_empty());
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("pure");
    let out = dir.path().join("value");
    install(&exe, node.native.as_ref().unwrap());
    assert!(
        Command::new(exe)
            .env_clear()
            .env("out", &out)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(expected, format!("{:?}", fs::read(out).unwrap()));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_map_probe_after_replacement_handles_both_branches() {
    use std::{fs, process::Command};
    // Probe follows the deleted transfer tag in the continuation ABI. Keep
    // the key dynamic so dispatch happens in the generated builder.
    let program = checked(
        r#"check : Maybe Drv -> List Nat
check = \{ Nothing => [0]; Just _ => [1]; }
main = p => {
  job = {
    key <- readText (output p.tool "dev");
    changed = override p { tool = p.tool };
    pure (check changed[key])
  };
  file <- persistBytes job;
  pure { default = file }
}"#,
    );
    let graph = naktam_eval::graph(&program).unwrap();
    let [node] = graph.nodes.as_slice() else {
        panic!()
    };
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("builder");
    let key = dir.path().join("key");
    let out = dir.path().join("out");
    install(&exe, node.native.as_ref().unwrap());
    let mut run = Command::new(exe);
    run.env_clear().env("out", &out);
    for arg in &node.args {
        match arg.as_slice() {
            [Part::Producer(Ref::Input(k))] if k == "tool" => run.arg("unused-producer"),
            [
                Part::Named {
                    drv: Ref::Input(k),
                    name,
                },
            ] if k == "tool" && name == "dev" => run.arg(&key),
            _ => panic!("unexpected capture: {arg:?}"),
        };
    }
    for (text, expected) in [("tool", 1), ("missing", 0)] {
        fs::write(&key, text).unwrap();
        assert!(run.status().unwrap().success());
        assert_eq!(fs::read(&out).unwrap(), [expected]);
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_operator_capture_preserves_selected_output() {
    use std::{fs, process::Command};
    let program = checked(
        r#"!{ F = "Std/Function.nk", M = "Std/Monad.nk" }
main = p => {
  _+_ = _*_;
  source = output p.tool "dev" F.& readText;
  job = source M.>>= (s => pure (\{ True => [6 + 7]; False => [0]; } (s == "yes" || False)));
  file <- persistBytes job;
  pure { default = file }
}"#,
    );
    let graph = naktam_eval::graph(&program).unwrap();
    let [node] = graph.nodes.as_slice() else {
        panic!()
    };
    assert_eq!(
        node.args,
        [vec![Part::Named {
            drv: Ref::Input("tool".into()),
            name: "dev".into()
        }]]
    );
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("builder");
    let input = dir.path().join("data");
    let out = dir.path().join("out");
    install(&exe, node.native.as_ref().unwrap());
    fs::write(&input, "yes").unwrap();
    assert!(
        Command::new(exe)
            .arg(input)
            .env_clear()
            .env("out", &out)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read(out).unwrap(), [42]);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_continuation_runs_scoped_methods_and_state_traversal() {
    use std::{fs, process::Command};
    let state = include_str!("../../../examples/monads/State.nk")
        .split("main =")
        .next()
        .unwrap();
    let src = format!(
        r#"{state}
Offset : Type -> Type
Offset = a => {{ change : a -> a }}
shift : ?{{impl : Offset Nat}} -> Nat -> Nat
shift = x => impl.change x
transform : List Nat -> List Nat
transform = xs => {{
  offset : Offset Nat = {{ change = x => x + 1 }};
  steps = M.traverse (x => increment) xs (shift 6);
  steps.value
}}
"#
    );
    let expected = eval(&format!("{src}main = transform [1, 2, 3]"));
    let program = checked(&format!(
        r#"{src}main = p => {{
      job = {{ bytes <- readBytes (output p.tool "dev"); pure (transform bytes) }};
      file <- persistBytes job;
      pure {{ default = file }}
    }}"#
    ));
    let graph = naktam_eval::graph(&program).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    let node = &graph.nodes[0];
    assert_eq!(
        node.args[0],
        [Part::Named {
            drv: Ref::Input("tool".into()),
            name: "dev".into()
        }]
    );
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("builder");
    let input = dir.path().join("data");
    let out = dir.path().join("out");
    fs::write(&input, [1, 2, 3]).unwrap();
    install(&exe, node.native.as_ref().unwrap());
    assert!(
        Command::new(exe)
            .arg(input)
            .env_clear()
            .env("out", &out)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(expected, "[7, 8, 9]");
    assert_eq!(expected, format!("{:?}", fs::read(out).unwrap()));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_recipe_decodes_an_environment_after_a_deferred_read() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let program = checked(
        r#"main = p => {
  body <- readText (output p.tool "dev");
  vars = { FROM = p.tool.out, DATA = body };
  pure { default = drv { name = "generated", system = "os", builder = "cmd", args = [], env = vars } }
}"#,
    );
    let graph = naktam_eval::graph(&program).unwrap();
    let generator = graph.generator.unwrap();
    let dir = tempfile::tempdir().unwrap();
    let file = |s: &str| dir.path().join(s);
    install(&file("builder"), generator.native.as_ref().unwrap());
    fs::write(file("input"), "after read").unwrap();
    // Record the emitted JSON using a local stand-in. No store access.
    fs::write(file("client"), r#"#!/bin/sh
IFS= read -r data || :
case "$3" in
  derivation) printf '%s\n' "$data" >> recipes; echo /nix/store/00000000000000000000000000000000-generated.drv ;;
  hash) echo placeholder ;;
  store) : ;;
  *) exit 1 ;;
esac
"#).unwrap();
    fs::set_permissions(file("client"), fs::Permissions::from_mode(0o755)).unwrap();
    let mut run = Command::new(file("builder"));
    run.current_dir(dir.path())
        .env_clear()
        .env("naktamClient", file("client"))
        .env("naktamWriter", "/nix/store/writer")
        .env("naktamSelect", "default")
        .env("builder", "/nix/store/builder");
    for (i, arg) in generator.args.iter().enumerate() {
        match arg.as_slice() {
            [Part::Producer(Ref::Input(_))] => {
                run.arg("/nix/store/tool.drv").env(
                    format!("naktamRef{i}"),
                    "/nix/store/tool.drv  out /nix/store/tool",
                );
            }
            [Part::Named { name, .. }] if name == "dev" => {
                run.arg(file("input"));
            }
            _ => panic!("unexpected capture: {arg:?}"),
        }
    }
    assert!(run.status().unwrap().success());
    let specs = fs::read_to_string(file("recipes")).unwrap();
    let spec: serde_json::Value = serde_json::from_str(specs.lines().next().unwrap()).unwrap();
    assert_eq!(spec["env"]["DATA"], "after read");
    assert_eq!(spec["env"]["FROM"], "/nix/store/tool");
    assert_eq!(
        spec["inputs"]["drvs"]["tool.drv"]["outputs"],
        serde_json::json!(["out"])
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn mixed_product_slots_survive_native_continuation_capture() {
    use naktam_db::lock::Object;
    use std::{fs, process::Command};
    let src = r#"main = p => {
  job = {
    a <- readText p.src;
    b <- readText p.header;
    c <- readText p.src;
    pure (utf8Bytes "${a}:${b}:${c}")
  };
  file <- persistBytes job;
  pure { default = file, alias = file }
}"#;
    let mut p = naktam_db::compile(src.into(), vec!["src".into(), "header".into()]).unwrap();
    let header = Object::Output {
        drv: "symbolic".into(),
        name: "dev".into(),
    };
    p.stores
        .insert("header".into(), header.store_input().unwrap());
    p.stores.insert(
        "src".into(),
        Object::Store("symbolic".into()).store_input().unwrap(),
    );
    let graph = naktam_eval::graph(&verify(p).unwrap()).unwrap();
    assert_eq!(graph.outputs["default"], graph.outputs["alias"]);
    let [node] = graph.nodes.as_slice() else {
        panic!()
    };
    assert_eq!(node.args.len(), 2);
    let dir = tempfile::tempdir().unwrap();
    let file = |s: &str| dir.path().join(s);
    install(&file("builder"), node.native.as_ref().unwrap());
    fs::write(file("src"), "source").unwrap();
    fs::write(file("header"), "include").unwrap();
    let mut run = Command::new(file("builder"));
    run.env_clear().env("out", file("out"));
    for arg in &node.args {
        match arg.as_slice() {
            [Part::Store(k)] if k == "src" => run.arg(file(k)),
            [
                Part::Named {
                    drv: Ref::Input(k),
                    name,
                },
            ] if k == "header" && name == "dev" => run.arg(file(k)),
            _ => panic!("unexpected capture: {arg:?}"),
        };
    }
    assert!(run.status().unwrap().success());
    assert_eq!(fs::read(file("out")).unwrap(), b"source:include:source");
}
