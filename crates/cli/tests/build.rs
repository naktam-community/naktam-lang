mod abi;
use naktam_eval::{Export, Frontier, Part, Ref, evaluate};
use naktam_verify::{Verified, verify};

fn checked(src: &str) -> Verified {
    verify(naktam_db::compile(src.into(), vec!["tool".into()]).unwrap()).unwrap()
}
fn eval(src: &str) -> String {
    evaluate(&checked(src)).unwrap()
}

#[test]
fn recipe_discovery_keeps_only_frontier_selections_eager() {
    use naktam_db::lock::Object;
    let source = r#"!{ O = "Std/Object.nk", B = "Std/Build.nk",
  plan : O.StoreRef = "plan", tool : O.StoreRef = "tool" }
main = {
  name <- readText (refStore plan);
  builder = (refStore tool).path;
  job = B.recipe name "x86_64-linux" builder [(refStore plan).path];
  pure { default = B.allocate evidence job }
}"#;
    let pin = |key: &str| Object::Output {
        drv: "symbolic.drv".into(),
        name: key.into(),
    };
    for name in ["out", "bin"] {
        let pins = [("plan".into(), pin("rows")), ("tool".into(), pin(name))].into();
        let program =
            verify(naktam_db::compile_with_inputs(source.into(), &pins).unwrap()).unwrap();
        let graph = naktam_nix::lower(&program).unwrap();
        assert!(graph.nodes.is_empty());
        assert_eq!(
            graph.generator.unwrap().args,
            vec![
                vec![Part::Named {
                    drv: Ref::Input("plan".into()),
                    name: "rows".into()
                }],
                vec![Part::Deferred {
                    input: "tool".into(),
                    name: name.into()
                }],
            ]
        );
        let report = naktam_nix::inspect(&program).unwrap();
        assert!(report.contains(&format!("deferred selection: input tool^{name}")));
    }
}

#[test]
fn late_command_defers_imported_selections_and_shares_the_static_worker() {
    use naktam_db::lock::Object;
    let source = r#"!{ O = "Std/Object.nk", B = "Std/Build.nk", P = "Std/Path.nk",
  Cmd = "Std/Process.nk", Perm = "Std/Permission.nk", T = "Std/Platform.nk",
  plan : O.StoreRef = "plan", tool : O.StoreRef = "tool" }
main = {
  label <- readText (refStore plan);
  cmd = Cmd.command (B.executable tool) [label];
  env = B.environment (override Perm.none { process = True }) (T.Linux T.X86_64) "";
  B.workspaceBytes env "job" (w => Cmd.capture w cmd [])
}"#;
    let pin = |name: &str| Object::Output {
        drv: "symbolic.drv".into(),
        name: name.into(),
    };
    let pins = [("plan".into(), pin("rows")), ("tool".into(), pin("bin"))].into();
    let lower = |s: &str| {
        let program = verify(naktam_db::compile_with_inputs(s.into(), &pins).unwrap()).unwrap();
        naktam_nix::lower(&program).unwrap()
    };
    let late = lower(source);
    assert!(late.nodes.is_empty());
    let generator = late.generator.unwrap();
    assert_eq!(
        generator.args,
        vec![
            vec![Part::Named {
                drv: Ref::Input("plan".into()),
                name: "rows".into()
            }],
            vec![Part::Deferred {
                input: "tool".into(),
                name: "bin".into()
            }],
        ]
    );
    let direct = lower(&source.replace("label <- readText (refStore plan)", "label = \"known\""));
    let image = direct.nodes[0].native.as_ref().unwrap().image().unwrap();
    let generator = generator.native.unwrap();
    let mut workers = generator.worker_images();
    assert_eq!(workers.next().unwrap().unwrap(), image);
    assert!(workers.next().is_none());
}

#[test]
fn deferred_workspace_keeps_persisted_file_available() {
    let program = checked(
        r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", F = "Std/File.nk", P = "Std/Path.nk",
  Perm = "Std/Permission.nk", T = "Std/Platform.nk" }
main = {
  file <- store (pure "contents");
  name <- Object.readOutput tool "dev";
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  d <- B.construct env name (w => F.importFile w (P.artifact (refStore file)) (P.file P.work "data"));
  pure { default = d }
}"#,
    );
    let generator = naktam_eval::graph(&program).unwrap().generator.unwrap();
    assert!(generator.args.contains(&vec![Part::Output(Ref::Node(0))]));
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
    let defs = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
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
    let src = r#"!{ Object = "Std/Object.nk", R = "Std/Record.nk" }
left = independent @{Nat} @{Text} (pure 7)
main = bind (left (pure "ok")) (p => pure (R.put "first" (p.first + 1) p))"#;
    assert_eq!(eval(src), r#"{ first = 8, second = "ok" }"#);

    let program = checked(
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
make = (name : Text) => B.allocate evidence { name = name, system = "os", builder = "cmd", args = [], outputs = ["out", "dev"] }
main = {
  d = make "shared";
  dev <- B.select B.file d "dev";
  pair <- independent (pure d) (pure dev);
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
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool" }
main = independent (pure tool)
  (pure (B.allocate evidence { name = "unused", system = "os", builder = "cmd", args = [] }))"#,
    );
    let first = naktam_eval::selected_graph(&lazy, "first").unwrap();
    assert_eq!(first.outputs["first"], first.inputs["tool"]);
    assert!(first.nodes.is_empty());
}

#[test]
fn named_collection_preserves_types_and_shared_selections() {
    // A wide record uses a fork in addition to the ordinary cell spine.
    let program = checked(
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
main = {
  d = B.allocate evidence { name = "shared", system = "os", builder = "cmd", args = [], outputs = ["out", "dev"] };
  header <- B.select B.file d "dev";
  jobs = {
    producer = B.pure d, headers = B.pure header,
    count = B.pure 7, name = B.pure "dev", enabled = B.pure True,
    a = B.pure 1, b = B.pure 2, c = B.pure 3, e = B.pure 4,
  };
  result <- B.collect jobs;
  alias <- B.select B.file d result.name;
  pure { default = result.producer, headers = result.headers, alias }
}"#,
    );
    let graph = naktam_eval::graph(&program).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    assert_eq!(graph.outputs["default"], Export::Drv(Ref::Node(0)));
    assert_eq!(graph.outputs["headers"], graph.outputs["alias"]);
    assert_eq!(
        graph.outputs["headers"],
        Export::Selected {
            drv: Ref::Node(0),
            name: "dev".into()
        }
    );
}

#[test]
fn named_selection_before_collection_skips_unrequested_effects() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk" }
main = {
  jobs = { direct = B.pure tool, config = Object.readOutput tool "dev" };
  tool <- jobs.direct;
  pure { default = tool }
}"#;
    let all = src.replace(
        "tool <- jobs.direct;",
        "values <- B.collect jobs; tool = values.direct;",
    );
    let failing = |s: &str| {
        s.replace(
            "Object.readOutput tool \"dev\"",
            "failBuild @{Text} \"unused\"",
        )
    };
    for program in [checked(src), checked(&failing(src))] {
        let graph = naktam_eval::graph(&program).unwrap();
        assert!(graph.generator.is_none() && graph.nodes.is_empty());
        assert_eq!(graph.outputs["default"], graph.inputs["tool"]);
    }
    let graph = naktam_eval::graph(&checked(&all)).unwrap();
    assert!(graph.generator.is_some());
    assert_eq!(
        graph.deferred.unwrap().inputs(),
        [&Export::Selected {
            drv: Ref::Input("tool".into()),
            name: "dev".into()
        }]
    );
    assert!(
        naktam_eval::graph(&checked(&failing(&all)))
            .unwrap_err()
            .to_string()
            .contains("unused")
    );
}

#[test]
fn independent_text_specialization_does_not_force_unused_pure_fields() {
    // utf8Bytes would reject contextual text if the second field were
    // forced. The real read must still appear once, with its named output.
    let program = checked(
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool" }
main = {
  job = independent (Object.readOutput tool "dev") (pure (utf8Bytes (Object.default tool).path));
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
            r#"!{{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" }}
main = {{
          selected = output tool "dev";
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
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool" }
main = bind (pure "tool") (key => bind (pure (Object.select tool "dev")) (dev =>
  pure (Exports [B.exportProducer key tool, ExportStore "dev" (refStore dev)])))"#;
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
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" }
main = bind (store (Object.readOutput tool "dev")) (r =>
      bind (store (load r)) (s => pure { first = refStore r, again = refStore r, second = refStore s }))"#;
    let g = naktam_nix::lower(&checked(src)).unwrap();
    let block = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" }
main = {
        r <- store (Object.readOutput tool "dev");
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
    let defs = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", L = "Std/List.nk" }
wrap : Text -> Text -> Text
wrap = prefix => x => "${prefix}${x}!"
transform : Text -> Text
transform = x => { ys = L.map (wrap "✓") [x,x]; foldList (a => b => "${a}${b}") "" ys }
"#;
    let src = format!(
        r#"{defs}main = bind (store (B.map transform (Object.readOutput tool "out"))) (r => pure {{ default = refStore r }})"#
    );
    let g = naktam_nix::lower(&checked(&src)).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    let bin = file("builder");
    // Route the very same function through the general compiler by requesting
    // raw bytes. The extra pure bind must not change the observable result.
    let bytes_src = format!(
        r#"{defs}main = {{
        m = bind (Object.readOutput tool "out") pure;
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
    for body in ["pure tool", "bind (pure tool) pure"] {
        let src = format!(
            "!{{ Object = \"Std/Object.nk\", tool : Object.ProducerRef = \"tool\" }}\nmain = bind ({body}) (d => pure {{ default = d }})"
        );
        let g = naktam_nix::lower(&checked(&src)).unwrap();
        assert_eq!(g.outputs["default"], g.inputs["tool"]);
        assert!(g.nodes.is_empty());
    }
}

#[test]
fn typed_imports_reject_store_producer_kind_mismatches() {
    use naktam_db::lock::Object;
    for (source, input) in [
        (
            "!{ Object = \"Std/Object.nk\", value : Object.ProducerRef = \"value\" }\nmain = pure value",
            Object::Store("value".into()),
        ),
        (
            "!{ Object = \"Std/Object.nk\", value : Object.StoreRef = \"value\" }\nmain = pure (refStore value)",
            Object::Drv("value".into()),
        ),
    ] {
        let inputs = std::collections::BTreeMap::from([("value".into(), input)]);
        let program = naktam_db::compile_with_inputs(source.into(), &inputs).unwrap();
        let error = verify(program).unwrap_err().to_string();
        assert!(error.contains("Type mismatch"), "{error}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_runtime_branches_and_bytes() {
    use std::{fs, process::Command};
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", L = "Std/List.nk" }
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
main = bind (persistBytes (B.map transform (Object.readOutput tool "out"))) (s => pure { default = s })"#;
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
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", C = "Std/Codec.nk" }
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
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk" }
constant : Object.Store -> List Nat
constant = s => [42]
nested : Object.Producer -> List Nat
nested = d => [42]
main = {
  bytes <- B.persistBytes (pure (PAYLOAD));
  xs <- load bytes;
  pure { default = refStore bytes }
}"#;
    // A closure can capture an input even if its result is a constant.
    let captured = src.replace("PAYLOAD", r#"constant (output tool "dev")"#);
    let nested = src.replace(
        "PAYLOAD",
        r#"nested (B.allocate evidence (B.recipe "inner" "linux" "builder" []))"#,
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
        .replace("PAYLOAD", "utf8Bytes (Object.default tool).path")
        .replace("xs <- load bytes;", "");
    let g = naktam_nix::lower(&checked(&suspended)).unwrap();
    assert!(g.deferred.is_none());
    assert_eq!(g.nodes.len(), 1);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_codec_decodes_a_large_framed_plan_without_retaining_the_fold() {
    use std::{fs, process::Command};
    let src = r#"!{ O = "Std/Object.nk", tool : O.ProducerRef = "tool",
  C = "Std/Codec.nk", L = "Std/List.nk" }
main = {
  file <- persistBytes ({
    raw <- O.readOutputBytes tool "dev";
    (\{ Nothing => failBuild "invalid plan"; Just rows => pure (L.concat rows); }) (C.decode (C.list C.bytes) raw)
  });
  pure { default = file }
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("decode");
    let input = dir.path().join("plan");
    let out = dir.path().join("out");
    install(&exe, graph.nodes[0].native.as_ref().unwrap());
    let frame = |bytes: &[u8]| {
        bytes
            .iter()
            .flat_map(|&b| [b, 1])
            .chain([0])
            .collect::<Vec<_>>()
    };
    let rows = (0..256).map(|i| vec![i as u8; 32]).collect::<Vec<_>>();
    let body = rows.iter().flat_map(|row| frame(row)).collect::<Vec<_>>();
    fs::write(&input, [frame(b"NK\x01\x02\x03"), frame(&body)].concat()).unwrap();
    let result = Command::new(exe)
        .arg(&input)
        .env_clear()
        .env("out", &out)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(fs::read(out).unwrap(), rows.concat());
}

#[test]
fn versioned_data_round_trips_and_rejects_malformed_payloads() {
    let run = |body: &str| {
        eval(&format!(
            r#"!{{ Object = "Std/Object.nk", C = "Std/Codec.nk", L = "Std/List.nk" }}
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
        "(C.list C.bytes).decode [7,1]", // missing frame terminator
        "(C.list C.bytes).decode [1,0]", // marker without payload
        "(C.list C.bytes).decode [2,0]", // invalid marker
        "C.natural.decode [1,0]",
        "C.natural.decode [256]",
        "C.bytes.decode [300]",
    ] {
        assert_eq!(run(invalid), "Nothing", "{invalid}");
    }
    let v = checked(
        r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" } main = utf8Bytes (Object.default tool).path"#,
    );
    assert!(format!("{:#}", evaluate(&v).unwrap_err()).contains("context-free"));
}

#[test]
fn task_batches_keep_independent_dependencies() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", T = "Std/Task.nk" }
main = {
  tasks = T.map (name => readText (output tool name)) (T.parallelBy (x => x) "dev" ["out"]);
  bind (T.sequence tasks) (xs => pure { default = tool })
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    let frontier = graph.deferred.unwrap();
    assert!(matches!(frontier, Frontier::Independent(_)));
    assert_eq!(frontier.inputs().len(), 2);
}

#[test]
fn ordinary_bytes_validate_and_clip() {
    let run = |body: &str| {
        eval(&format!(
            "!{{ Object = \"Std/Object.nk\", X = \"Std/Bytes.nk\" }}\nmain = {body}"
        ))
    };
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
    let defs = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", X = "Std/Bytes.nk", B = "Std/Build.nk", L = "Std/List.nk" }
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
        r#"{defs}main = bind (X.persist (bind (X.read (Object.artifactRef (output tool "dev"))) transform)) (r => pure {{ default = refStore r, alias = refStore r }})"#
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
            let error = reference.unwrap_err().to_string();
            assert_eq!(error, "build failed: stopped");
            assert_eq!(result.status.code(), Some(1));
            assert!(!file("output").exists());
            assert_eq!(
                String::from_utf8_lossy(&result.stderr),
                format!("naktam builder: {error}\n")
            );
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
fn compiler_search_and_link_inputs_keep_order_repetition_and_named_outputs() {
    let src = r#"!{ O = "Std/Object.nk", tool : O.ProducerRef = "tool",
    C = "Std/C.nk", P = "Std/Path.nk", T = "Std/Platform.nk", L = "Std/List.nk" }
main = {
  host = T.Linux T.X86_64;
  inc = name => P.dir (P.artifact (output tool name)) "include dir";
  lib = name => C.library host (P.artifact (output tool name));
  a : C.Dependency host = {
    includes = [inc "devA"], definitions = [C.Define "A"], libraries = [lib "libA"],
  };
  b : C.Dependency host = {
    includes = [inc "devB"], definitions = [C.Define "B"], libraries = [lib "libB"],
  };
  base = override C.defaults { flags = C.codegenFlags C.O2 C.StackStrong, definitions = [C.Define "BASE"] };
  config = C.dependencies base (L.append [a] [b, a]);
  driver = C.ccAt host host (P.bin (P.store tool) "gcc") config.options;
  input <- C.sourceFile C.C "main" (O.select tool "source");
  obj <- C.compileStored driver input;
  C.linkStored driver "app" obj config.libraries
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    assert_eq!(graph.nodes.len(), 2);
    let compile = &graph.nodes[0].args;
    let link = &graph.nodes[1].args;
    let named = |name: &str| Part::Named {
        drv: Ref::Input("tool".into()),
        name: name.into(),
    };
    for (arg, name) in compile[3..6].iter().zip(["devA", "devB", "devA"]) {
        assert!(arg.contains(&named(name)));
        assert!(arg.contains(&Part::Literal("-I".into())));
        assert!(arg.contains(&Part::Literal("include dir".into())));
    }
    for (arg, name) in compile[6..10].iter().zip(["BASE", "A", "B", "A"]) {
        assert!(arg.contains(&Part::Literal("-D".into())));
        assert!(arg.contains(&Part::Literal(name.into())));
    }
    assert_eq!(link.len(), 6);
    assert_eq!(link[0], [Part::Output(Ref::Node(0))]);
    for (arg, name) in link[3..].iter().zip(["libA", "libB", "libA"]) {
        assert_eq!(*arg, [named(name)]);
    }
}

#[test]
fn stored_executable_preserves_object_selection_and_omits_compile_flags() {
    let src = r#"!{ O = "Std/Object.nk", tool : O.ProducerRef = "tool", B = "Std/Build.nk",
   C = "Std/C.nk", P = "Std/Path.nk", T = "Std/Platform.nk" }
main = {
  host = T.Linux T.X86_64;
  target = T.Linux T.AArch64;
  cc = C.ccAt host target (P.bin (P.store tool) "cross-gcc") (override C.defaults { flags = ["-O2"] });
  obj = B.selectRef (C.objectSpec target C.C C.Ordinary) tool "object";
  C.linkStored cc "app" obj [C.math target]
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    let link = &graph.nodes[0];
    assert_eq!(link.system, "x86_64-linux");
    assert_eq!(link.args.len(), 4);
    assert_eq!(
        link.args[0],
        [Part::Named {
            drv: Ref::Input("tool".into()),
            name: "object".into()
        }]
    );
    assert_eq!(link.args[1], [Part::Literal("-o".into())]);
    assert_eq!(link.args[3], [Part::Literal("-lm".into())]);

    let many = |rest: &str| {
        let source = src.replace(
            r#"C.linkStored cc "app" obj"#,
            &format!(r#"C.linkStoredObjects cc "app" obj {rest}"#),
        );
        naktam_nix::lower(&checked(&source)).unwrap()
    };
    assert_eq!(many("[]").nodes[0].args, link.args);
    let group = many(r#"[B.selectRef (C.objectSpec target C.C C.Ordinary) tool "codec", obj]"#);
    assert_eq!(group.nodes.len(), 1);
    let argv = &group.nodes[0].args;
    assert_eq!(argv[0], link.args[0]);
    assert_eq!(
        argv[1],
        [Part::Named {
            drv: Ref::Input("tool".into()),
            name: "codec".into()
        }]
    );
    assert_eq!(&argv[2..], link.args.as_slice());
}

#[test]
fn products_forward_names_and_keep_generated_sources_opaque() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", C = "Std/C.nk", P = "Std/Path.nk", T = "Std/Platform.nk" }
main = {
  host = T.Linux T.X86_64;
  cc = C.ccAt host (T.Linux T.AArch64) (P.bin (P.store tool) "cross-gcc") C.defaults;
  source = B.selectRef B.file tool "dev";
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
fn member_reads_retain_the_directory_selection_and_path() {
    let src = include_str!("../../../tests/build/member.nk")
        .replace(
            "tree : Object.StoreRef = \"tree\"",
            "tool : Object.ProducerRef = \"tool\"",
        )
        .replace("readMember tree", "readMember (Object.select tool \"dev\")");
    let program = checked(&src);
    let g = naktam_nix::lower(&program).unwrap();
    assert!(g.nodes.is_empty() && g.outputs.is_empty());
    let root = Ref::Input("tool".into());
    assert_eq!(
        g.deferred,
        Some(Frontier::ReadMember {
            root: Export::Selected {
                drv: root.clone(),
                name: "dev".into()
            },
            parts: vec!["include".into(), "data.bin".into()],
        })
    );
    assert_eq!(
        g.generator.unwrap().args,
        [vec![Part::Named {
            drv: root,
            name: "dev".into()
        }]]
    );
    for parts in [
        "[]",
        r#"[""]"#,
        r#"["."]"#,
        r#"["x", ".."]"#,
        r#"["a/b"]"#,
        r#"["/tmp"]"#,
    ] {
        let invalid = src.replace(r#"["include", "data.bin"]"#, parts);
        let err = naktam_nix::lower(&checked(&invalid)).unwrap_err();
        assert!(err.to_string().contains("member"), "{parts}: {err:#}");
    }
    let contextual = src.replace(r#""data.bin""#, "(Object.default tool).path");
    let err = naktam_nix::lower(&checked(&contextual)).unwrap_err();
    assert!(format!("{err:#}").contains("context-free"), "{err:#}");
}

#[test]
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn persisted_member_job_needs_only_the_selected_directory() {
    use std::{fs, process::Command};
    // The index chooses another member at runtime, not another output.
    // Reading it must not turn a local byte writer into an RPC generator.
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", X = "Std/Bytes.nk" }
main = {
  job = {
    index <- X.readMember (Object.select tool "dev") ["index"];
    name = foldMaybe "missing" (s => s) (X.decodeUtf8 index);
    X.readMember (Object.select tool "dev") ["include", name]
  };
  saved <- X.persist job;
  pure { default = refStore saved }
}"#;
    let g = naktam_nix::lower(&checked(src)).unwrap();
    assert!(g.generator.is_none());
    let [node] = g.nodes.as_slice() else {
        panic!("expected one writer")
    };
    assert_eq!(
        node.args,
        [vec![Part::Named {
            drv: Ref::Input("tool".into()),
            name: "dev".into()
        }]]
    );
    let tmp = tempfile::tempdir().unwrap();
    let file = |s: &str| tmp.path().join(s);
    let native = node.native.as_ref().unwrap();
    assert!(!native.generator);
    install(&file("writer"), native);
    fs::create_dir_all(file("dev/include")).unwrap();
    for (name, data) in [("empty", &[][..]), ("data.bin", &[0xff, 0, 0x80])] {
        fs::write(file("dev/index"), name).unwrap();
        fs::write(file("dev/include").join(name), data).unwrap();
        let result = Command::new(file("writer"))
            .env_clear()
            .env("out", file("output"))
            .arg(file("dev"))
            .output()
            .unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(fs::read(file("output")).unwrap(), data);
        fs::remove_file(file("output")).unwrap();
    }
}

#[test]
fn workspace_sequencing_and_lifetime() {
    let defs = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", F = "Std/File.nk", P = "Std/Path.nk",
        T = "Std/Platform.nk", Perm = "Std/Permission.nk", Cmd = "Std/Process.nk" }
env = B.environment Perm.build (T.Linux T.X86_64) ""
main = bind (B.construct env "example" (w => {
    write = F.writeText w (P.file P.work "file") "contents";
    unused = F.mkdir w (P.dir P.work "unused");
    command = Cmd.execute w (Cmd.command (P.storeExecutable tool) []) [];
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
        "B.then write (readText (output tool \"out\"))",
        "B.then write (F.readMember (Object.select tool \"dev\") [\"x\"])",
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
fn discovered_worker_uses_plain_codec_and_explicit_arguments() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk", L = "Std/List.nk" }
count : List Text -> List Object.Store -> Build Nat
count = labels => inputs => pure (L.sum (L.map (x => L.length (utf8Bytes x)) labels))
main = {
  label <- Object.readOutput tool "dev";
  r <- P.persist (P.worker count [label] []);
  pure { default = refStore r }
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    assert!(graph.nodes.is_empty());
    let native = graph.generator.unwrap().native.unwrap();
    let mut images = native.worker_images();
    let dir = tempfile::tempdir().unwrap();
    let worker = dir.path().join("worker");
    fs::write(&worker, images.next().unwrap().unwrap()).unwrap();
    assert!(images.next().is_none());
    fs::set_permissions(&worker, fs::Permissions::from_mode(0o755)).unwrap();
    let ordinary = naktam_nix::lower(&checked(
        r#"!{ Object = "Std/Object.nk", P = "Std/Persist.nk" }
main = { r <- P.persist (pure 3); pure { default = refStore r } }"#,
    ))
    .unwrap();
    let reference = dir.path().join("ordinary");
    install(&reference, ordinary.nodes[0].native.as_ref().unwrap());
    let output = dir.path().join("out");
    let expected = dir.path().join("expected");
    assert!(
        Command::new(worker)
            .env_clear()
            .env("out", &output)
            .env("naktamLabels", "1")
            .arg("c3a900")
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(reference)
            .env_clear()
            .env("out", &expected)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read(output).unwrap(), fs::read(expected).unwrap());

    // A locally captured label cannot be silently dropped by closure conversion.
    let local = src.replace("P.worker count [label]", "P.worker (countWith label) []")
        .replace("main =", "countWith : Text -> List Text -> List Object.Store -> Build Nat\ncountWith = x => labels => count [x]\nmain =");
    let fallback = naktam_nix::lower(&checked(&local)).unwrap();
    assert_eq!(
        fallback
            .generator
            .unwrap()
            .native
            .unwrap()
            .worker_images()
            .count(),
        0
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn independent_products_agree_in_text_and_native_continuations() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    // The outer pair is a suspended Both. The inner pair is created only
    // inside the continuation, exercising the native independent host tag.
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" }
main = {
  job = {
    outer <- independent (Object.readOutput tool "dev") (Object.readOutput tool "out");
    inner <- independent (pure outer.second) (pure outer.first);
    pure "${inner.first}:${inner.second}"
  };
  result <- persistText job;
  pure { default = result }
}"#;
    let named = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk" }
main = {
  job = {
    values <- B.collect { headers = Object.readOutput tool "dev", program = Object.readOutput tool "out" };
    result <- B.collect { label = B.pure values.program, suffix = B.pure values.headers };
    pure "${result.label}:${result.suffix}"
  };
  result <- persistText job;
  pure { default = result }
}"#;
    let as_bytes = |src: &str| {
        src.replace(
            "persistText job",
            "persistBytes (bind job (s => pure (utf8Bytes s)))",
        )
    };
    let dir = tempfile::tempdir().unwrap();
    let file = |s: &str| dir.path().join(s);
    fs::write(file("dev"), "headers").unwrap();
    fs::write(file("out"), "program").unwrap();
    for (text, source) in [
        (true, src),
        (false, &as_bytes(src)),
        (true, named),
        (false, &as_bytes(named)),
    ] {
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
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", P = "Std/Path.nk", F = "Std/File.nk",
        T = "Std/Platform.nk", Perm = "Std/Permission.nk", X = "Std/Bytes.nk", Cmd = "Std/Process.nk" }
main = {
    env = B.environment Perm.build (T.Linux T.X86_64) "";
    job = B.workspaceBytes env "capture" (w => {
        sh = P.storeExecutable tool;
        file = P.file P.work "log";
        append = Cmd.execute w (Cmd.command sh ["-c", "printf a >> log"]) [];
        unused = Cmd.execute w (Cmd.command sh ["-c", "exit 19"]) [];
        capture = Cmd.capture w (Cmd.command sh ["-c", "printf b >> log; printf '\\000\\377'"]) [];
        B.then append (B.then append (bind capture (data =>
            B.map (log => X.append log (X.append data data)) (F.readLocal w file))))
    });
    bind job (r => pure { default = refStore r })
}"#;
    let dir = tempfile::tempdir().unwrap();
    let result = run_bytes_workspace(src, dir.path());
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(
        std::fs::read(dir.path().join("out")).unwrap(),
        b"aab\0\xff\0\xff"
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn run_bytes_workspace(src: &str, dir: &std::path::Path) -> std::process::Output {
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    let d = &graph.nodes[0];
    let native = d.native.as_ref().unwrap();
    assert!(!native.generator);
    let builder = dir.join("builder");
    install(&builder, native);
    let args = d.args.iter().map(|xs| {
        xs.iter()
            .map(|x| match x {
                Part::Literal(s) => s.as_str(),
                Part::Output(Ref::Input(k)) if k == "tool" => "/bin/sh",
                _ => panic!("unexpected argument {x:?}"),
            })
            .collect::<String>()
    });
    std::process::Command::new(builder)
        .args(args)
        .current_dir(dir)
        .env_clear()
        .env("PATH", "")
        .env("out", dir.join("out"))
        .env("naktamProduct", "bytes")
        .output()
        .unwrap()
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn workspace_command_failures_preserve_stderr_without_publishing() {
    let src = r#"!{ O = "Std/Object.nk", tool : O.ProducerRef = "tool", B = "Std/Build.nk",
        P = "Std/Path.nk", T = "Std/Platform.nk", Perm = "Std/Permission.nk", Cmd = "Std/Process.nk" }
env = B.environment Perm.build (T.Linux T.X86_64) ""
main = B.workspaceBytes env "check" (w => {
    sh = P.storeExecutable tool;
    _ <- Cmd.execute w (Cmd.command sh ["-c", "FIRST"]) [];
    Cmd.capture w (Cmd.command sh ["-c", "printf partial; echo invalid >&2; exit 23"]) []
})"#;
    for (first, op, exit) in [
        ("echo invalid >&2; exit 19", "run", 19),
        (":", "capture", 23),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let result = run_bytes_workspace(&src.replace("FIRST", first), dir.path());
        assert_eq!(result.status.code(), Some(1));
        assert!(result.stdout.is_empty() && !dir.path().join("out").exists());
        assert_eq!(
            String::from_utf8_lossy(&result.stderr),
            format!(
                "invalid\nnaktam builder: workspace {op} failed: /bin/sh: exit status: {exit}\n"
            )
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn pure_function_compiles_without_store_or_nix_backend() {
    use std::{fs, process::Command};
    let defs = r#"!{ Object = "Std/Object.nk", L = "Std/List.nk" }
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
    let program = abi::verify_map(
        r#"!{ Object = "Std/Object.nk" }
check : Maybe Object.Producer -> List Nat
check = \{ Nothing => [0]; Just _ => [1]; }
main = {
  job = {
    key <- Object.readOutput p.tool "dev";
    changed = override p { tool = p.tool };
    pure (check changed[key])
  };
  file <- persistBytes job;
  pure { default = file }
}"#,
        vec!["tool".into()],
    )
    .unwrap();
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
        r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", F = "Std/Function.nk", M = "Std/Monad.nk" }
main = {
  _+_ = _*_;
  source = output tool "dev" F.& readText;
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
        .unwrap()
        .replace(
            "!{",
            r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool","#,
        );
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
        r#"{src}main = {{
      job = {{ bytes <- readBytes (output tool "dev"); pure (transform bytes) }};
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
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool" }
main = {
  body <- Object.readOutput tool "dev";
  vars = { FROM = (Object.default tool).path, DATA = body };
  pure { default = B.allocate evidence { name = "generated", system = "os", builder = "cmd", args = [], env = vars } }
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
fn staged_projection_uses_the_row_of_each_closure_instance() {
    use naktam_db::lock::Object;
    use std::{fs, process::Command};
    let src = r#"!{ Object = "Std/Object.nk", src : Object.StoreRef = "src", a : Object.StoreRef = "a", b : Object.StoreRef = "b", other : Object.StoreRef = "other" }
read = (row : { src : Object.Store, selected : Object.Store, ignored : Object.Store }) => {
  _ <- readText row.src;
  readText row.selected
}
main = {
  pair = independent (read { src = refStore src, selected = refStore a, ignored = refStore other })
                     (read { src = refStore src, selected = refStore b, ignored = refStore other });
  job = bind pair (x => pure (utf8Bytes "${x.first}:${x.second}"));
  file <- persistBytes job;
  pure { default = file }
}"#;
    let keys = ["src", "other", "b", "a"].map(String::from);
    let pins = keys
        .into_iter()
        .map(|k| (k, Object::Store("symbolic".into())))
        .collect();
    let g = naktam_eval::graph(
        &verify(naktam_db::compile_with_inputs(src.into(), &pins).unwrap()).unwrap(),
    )
    .unwrap();
    let [node] = g.nodes.as_slice() else {
        panic!("expected one writer")
    };
    assert_eq!(
        node.args,
        ["src", "a", "b"].map(|k| vec![Part::Store(k.into())])
    );
    let tmp = tempfile::tempdir().unwrap();
    let file = |s: &str| tmp.path().join(s);
    install(&file("builder"), node.native.as_ref().unwrap());
    for key in ["src", "a", "b"] {
        fs::write(file(key), key).unwrap();
    }
    let output = Command::new(file("builder"))
        .env_clear()
        .env("out", file("out"))
        .args(["src", "a", "b"].map(file))
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert_eq!(fs::read(file("out")).unwrap(), b"a:b");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn mixed_product_slots_survive_native_continuation_capture() {
    use naktam_db::lock::Object;
    use std::{fs, process::Command};
    let src = r#"!{ Object = "Std/Object.nk", src : Object.StoreRef = "src", header : Object.StoreRef = "header" }
main = {
  job = {
    a <- readText (refStore src);
    b <- readText (refStore header);
    c <- readText (refStore src);
    pure (utf8Bytes "${a}:${b}:${c}")
  };
  file <- persistBytes job;
  pure { default = file, alias = file }
}"#;
    let pins = [
        ("src".into(), Object::Store("symbolic".into())),
        (
            "header".into(),
            Object::Output {
                drv: "symbolic".into(),
                name: "dev".into(),
            },
        ),
    ]
    .into();
    let graph = naktam_eval::graph(
        &verify(naktam_db::compile_with_inputs(src.into(), &pins).unwrap()).unwrap(),
    )
    .unwrap();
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

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn persistence_site_names_are_not_part_of_producer_identity() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk" }
main = {
  label <- Object.readOutput tool "dev";
  render = source => { text <- readText source; pure "${label}:${text}" };
  page <- P.persist (render (output tool "out"));
  pure { default = refStore page }
}"#;
    let images = |name: &str| {
        let graph = naktam_nix::lower(&checked(&src.replace("render", name))).unwrap();
        let generator = graph.generator.unwrap();
        let native = generator.native.as_ref().unwrap();
        assert_eq!(native.persistence_sites.len(), 1);
        assert_eq!(native.persistence_sites[0].job, name);
        let workers = native
            .worker_images()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(workers.len(), 1);
        (
            serde_json::to_value(&generator).unwrap(),
            native.image().unwrap(),
            workers,
        )
    };
    // Avoid dumping binary images if the comparison fails.
    assert!(images("render") == images("formatPage"));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn residual_images_ignore_unrelated_declarations() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", IMPORTS C = "Std/Codec.nk", B = "Std/Build.nk" }
DECLARATIONS
main = {
  r <- JOB (Object.readOutput tool "dev");
  pure { default = refStore r }
}"#;
    let image = |imports: &str, declarations: &str, job: &str| {
        let src = src
            .replace("IMPORTS", imports)
            .replace("DECLARATIONS", declarations)
            .replace("JOB", job);
        let graph = naktam_eval::graph(&checked(&src)).unwrap();
        assert_eq!(graph.nodes.len(), 1);
        assert_eq!(
            graph.nodes[0].args,
            [vec![Part::Named {
                drv: Ref::Input("tool".into()),
                name: "dev".into(),
            }]]
        );
        graph.nodes[0].native.as_ref().unwrap().image().unwrap()
    };
    let baseline = image("", "", "B.persist C.text");
    for (imports, declarations) in [
        (r#"I = "Std/Interface.nk", "#, "unused = x => y => x"),
        (r#"P = "Std/Persist.nk", "#, "unused = x => x"),
        (
            "",
            "unused = x => y => z => { first = x, second = y, third = z }",
        ),
    ] {
        assert!(
            baseline == image(imports, declarations, "B.persist C.text"),
            "unused declarations changed a residual builder"
        );
    }
    let changed = image(
        "",
        r#"encode = s => B.persist C.text (B.map (x => "${x}!") s)"#,
        "encode",
    );
    assert!(
        baseline != changed,
        "changed computation reused the original image"
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn worker_images_ignore_unrelated_imports_and_keep_capture_order() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let jobs = [
        r#"render : Text -> Text -> Build Text
render = a => b => pure "${a}:${b}"
main = {
  a <- Object.readOutput tool "dev";
  b <- Object.readOutput tool "out";
  r <- P.persist (render a b);
  pure { default = refStore r }
}"#,
        r#"render : List Text -> List Object.Store -> Build Text
render = labels => sources => pure (foldList (x => rest => "${x}:${rest}") "" labels)
main = {
  a <- Object.readOutput tool "dev";
  r <- P.persist (P.worker render [a] []);
  pure { default = refStore r }
}"#,
    ];
    for (i, job) in jobs.iter().enumerate() {
        let images = |extra: &str| {
            let src = format!(
                "!{{ Object = \"Std/Object.nk\", tool : Object.ProducerRef = \"tool\", {extra} P = \"Std/Persist.nk\" }}\n{job}"
            );
            let graph = naktam_nix::lower(&checked(&src)).unwrap();
            let native = graph.generator.unwrap().native.unwrap();
            let mut workers = native.worker_images();
            let image = workers.next().unwrap().unwrap();
            assert!(workers.next().is_none());
            image
        };
        let baseline = images("");
        assert!(
            baseline == images(r#"I = "Std/Interface.nk", "#),
            "unused import changed a worker image"
        );
        let dir = tempfile::tempdir().unwrap();
        let exe = dir.path().join("worker");
        let out = dir.path().join("out");
        fs::write(&exe, baseline).unwrap();
        fs::set_permissions(&exe, fs::Permissions::from_mode(0o755)).unwrap();
        let mut cmd = Command::new(exe);
        cmd.env_clear().env("out", &out);
        if i == 0 {
            // Two text captures in their externally assigned slots 0 and 1.
            cmd.env("naktamCaptureShape", "7474")
                .arg("000000000100000041000000000100000042");
        } else {
            cmd.env("naktamLabels", "1").arg("41");
        }
        assert!(cmd.status().unwrap().success());
        let decoded = if i == 0 { "A:B" } else { "A:" };
        let frame = |bytes: &[u8]| {
            bytes
                .iter()
                .flat_map(|b| [*b, 1])
                .chain([0])
                .collect::<Vec<_>>()
        };
        let expected = [frame(b"NK\x01\x01"), frame(decoded.as_bytes())].concat();
        assert_eq!(fs::read(out).unwrap(), expected);
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn worker_identity_does_not_depend_on_which_globals_discovery_forced() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk" }
decorate : Text -> Text
decorate = x => "${x}v"
render : Text -> Build Text
render = x => pure (decorate x)
main = {
  label <- Object.readOutput tool KEY;
  result <- P.persist (render label);
  pure { default = refStore result }
}"#;
    let worker = |key| {
        let graph = naktam_nix::lower(&checked(&src.replace("KEY", key))).unwrap();
        let generator = graph.generator.unwrap();
        let native = generator.native.as_ref().unwrap();
        let mut images = native.worker_images();
        let image = images.next().unwrap().unwrap();
        assert!(images.next().is_none());
        (generator.args, image)
    };
    // Force decorate before reaching the deferred read, or leave it pending.
    let (forced_args, forced) = worker(r#"(decorate "de")"#);
    let (pending_args, pending) = worker(r#""dev""#);
    assert_eq!(forced_args, pending_args);
    assert!(forced == pending);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_workers_keep_record_captures_and_plain_wire_bytes() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk" }
render : { source : Object.Store, title : Text } -> Build Text
render = doc => { body <- readText doc.source; pure "${doc.title}:${body}" }
main = {
  title <- Object.readOutput tool "dev";
  r <- P.persist (render { source = refStore (Object.select tool "out"), title });
  pure { default = refStore r }
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    assert!(graph.nodes.is_empty());
    let native = graph.generator.unwrap().native.unwrap();
    let images = native
        .worker_images()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(images.len(), 1);
    let dir = tempfile::tempdir().unwrap();
    let worker = dir.path().join("worker");
    fs::write(&worker, &images[0]).unwrap();
    fs::set_permissions(&worker, fs::Permissions::from_mode(0o755)).unwrap();
    let source = dir.path().join("source");
    fs::write(&source, "body").unwrap();
    let output = dir.path().join("out");
    let expected = dir.path().join("expected");
    let hex = |data: &[u8]| data.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let mut shape = b"r".to_vec();
    shape.extend_from_slice(&2u32.to_le_bytes());
    for (key, tag) in [("source", b's'), ("title", b't')] {
        shape.extend_from_slice(&(key.len() as u32).to_le_bytes());
        shape.extend_from_slice(key.as_bytes());
        shape.push(tag);
    }
    let mut data = 0u32.to_le_bytes().to_vec(); // source path index
    data.extend_from_slice(&0u32.to_le_bytes()); // context-free Text
    data.extend_from_slice(&3u32.to_le_bytes());
    data.extend_from_slice("é\0".as_bytes());
    let result = Command::new(&worker)
        .env_clear()
        .env("out", &output)
        .env("naktamCaptureShape", hex(&shape))
        .arg(hex(&data))
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let ordinary = naktam_nix::lower(&checked(
        r#"!{ Object = "Std/Object.nk", P = "Std/Persist.nk" }
main = { r <- P.persist (pure "é\0:body"); pure { default = refStore r } }"#
            .replace("\\0", "\0")
            .as_str(),
    ))
    .unwrap();
    let reference = dir.path().join("reference");
    install(&reference, ordinary.nodes[0].native.as_ref().unwrap());
    assert!(
        Command::new(reference)
            .env_clear()
            .env("out", &expected)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read(output).unwrap(), fs::read(expected).unwrap());

    let conditional = src.replace(
        "render = doc => { body <- readText doc.source; pure \"${doc.title}:${body}\" }",
        "render = doc => (\\{ True => readText doc.source; False => pure doc.title; }) True",
    );
    let nested = src
        .replace("title : Text", "title : { inner : Text }")
        .replace("doc.title", "doc.title.inner")
        .replace(", title });", ", title = { inner = title } });");
    for fallback in [conditional, nested] {
        let graph = naktam_nix::lower(&checked(&fallback)).unwrap();
        assert_eq!(
            graph
                .generator
                .unwrap()
                .native
                .unwrap()
                .worker_images()
                .count(),
            0,
            "{fallback}"
        );
    }
    // Only the source crosses the boundary. Demanding title would fail
    // because the recording client has no such output.
    let unused = src
        .replace("pure \"${doc.title}:${body}\"", "pure body")
        .replace("title : Text", "title : Object.Store")
        .replace(", title });", r#", title = output tool "absent" });"#);
    let worker = registered_worker(&unused, "body");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"][1], "/nix/store/tool-out");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_workers_respect_codec_choices_and_keep_unsupported_jobs_checked() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { encode = x => utf8Bytes "wire" }
compute : Text -> Build Text
compute = x => pure "source:${x}"
main = {
  label <- Object.readOutput tool "dev";
  r <- P.persist @{Build Text} @{Ref Text} ?{P.using codec} (compute label);
  pure { default = refStore r }
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    let native = graph.generator.unwrap().native.unwrap();
    let images = native
        .worker_images()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(images.len(), 1);
    let dir = tempfile::tempdir().unwrap();
    let worker = dir.path().join("worker");
    fs::write(&worker, &images[0]).unwrap();
    fs::set_permissions(&worker, fs::Permissions::from_mode(0o755)).unwrap();
    let output = dir.path().join("out");
    let result = Command::new(worker)
        .env_clear()
        .env("out", &output)
        .env("naktamCaptureShape", "74")
        .arg("000000000100000078")
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let reference = naktam_nix::lower(&checked(
        r#"!{ Object = "Std/Object.nk", P = "Std/Persist.nk" }
main = { r <- P.persist (pure "wire"); pure { default = refStore r } }"#,
    ))
    .unwrap();
    let ordinary = dir.path().join("ordinary");
    install(&ordinary, reference.nodes[0].native.as_ref().unwrap());
    let expected = dir.path().join("expected");
    assert!(
        Command::new(ordinary)
            .env_clear()
            .env("out", &expected)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read(output).unwrap(), fs::read(expected).unwrap());

    let discarded = src
        .replace(
            "compute : Text -> Build Text",
            "compute : (Text -> Text) -> Text -> Build Text",
        )
        .replace("compute = x =>", "compute = ignored => x =>")
        .replace("(compute label)", "(compute (x => label) label)");
    let graph = naktam_nix::lower(&checked(&discarded)).unwrap();
    assert_eq!(
        graph
            .generator
            .unwrap()
            .native
            .unwrap()
            .worker_images()
            .count(),
        1
    );

    let custom = src
        .replace(
            "main =",
            "chosen : P.Persistent (Ref Text) (Build Text)\nchosen = P.using codec\nmain =",
        )
        .replace("?{P.using codec}", "?{chosen}");
    let local = src
        .replace("r <- P.persist", "f = x => pure label;\n  r <- P.persist")
        .replace("(compute label)", "(f label)");
    let nested = src.replace(
        "compute = x => pure \"source:${x}\"",
        "compute = x => { r <- P.persist (pure x); pure x }",
    );
    assert_eq!(
        naktam_nix::lower(&checked(&local))
            .unwrap()
            .generator
            .unwrap()
            .native
            .unwrap()
            .worker_images()
            .count(),
        1
    );
    // A function provided by a bind is a runtime value, not lexical code.
    let opaque = src
        .replace("r <- P.persist", "f <- pure compute;\n  r <- P.persist")
        .replace("(compute label)", "(f label)");
    // Do not reach back through an evaluator closure into an earlier scope.
    let earlier = src
        .replace(
            "label <-",
            "before = x => pure (computeText x);\n  label <-",
        )
        .replace("main =", "computeText = (x : Text) => x\nmain =")
        .replace("(compute label)", "(before label)");
    let conditional = src.replace(
        "(compute label)",
        r#"((\{ True => readText (output tool "absent"); False => pure label; }) False)"#,
    );
    let bare = src.replace("(compute label)", "(pure label)");
    for fallback in [custom, nested, opaque, earlier, conditional, bare] {
        let graph = naktam_nix::lower(&checked(&fallback)).unwrap();
        assert_eq!(
            graph
                .generator
                .unwrap()
                .native
                .unwrap()
                .worker_images()
                .count(),
            0
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
// Run discovery with a recording RPC client, then execute the worker from
// exactly the emitted recipe, resolving its first Store argument locally.
fn registered_worker(src: &str, expected: &str) -> serde_json::Value {
    registered_worker_with_input(src, b"body", expected)
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn registered_worker_with_input(src: &str, input: &[u8], expected: &str) -> serde_json::Value {
    let reference = format!(
        r#"!{{ Object = "Std/Object.nk", P = "Std/Persist.nk" }}
main = {{ r <- P.persist (pure "{expected}"); pure {{ default = refStore r }} }}"#,
    );
    registered_worker_with_reference(src, input, &reference)
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn registered_worker_with_reference(src: &str, input: &[u8], reference: &str) -> serde_json::Value {
    registered_verified_worker_with_reference(&checked(src), input, reference)
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn registered_verified_worker_with_input(
    program: &Verified,
    input: &[u8],
    expected: &str,
) -> serde_json::Value {
    let reference = format!(
        r#"!{{ Object = "Std/Object.nk", P = "Std/Persist.nk" }}
main = {{ r <- P.persist (pure "{expected}"); pure {{ default = refStore r }} }}"#,
    );
    registered_verified_worker_with_reference(program, input, &reference)
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
fn registered_verified_worker_with_reference(
    program: &Verified,
    input: &[u8],
    reference: &str,
) -> serde_json::Value {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let graph = naktam_nix::lower(program).unwrap();
    assert!(graph.nodes.is_empty());
    let generator = graph.generator.unwrap();
    let native = generator.native.as_ref().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let file = |name: &str| dir.path().join(name);
    install(&file("builder"), native);
    let images = native
        .worker_images()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(images.len(), 1, "{:?}", native.persistence_sites);
    fs::write(file("worker"), &images[0]).unwrap();
    fs::set_permissions(file("worker"), fs::Permissions::from_mode(0o755)).unwrap();
    // The first read and later worker capture share the same selected
    // artifact. Supply its local path and the selection metadata that real
    // registration attaches to this slot, not a context-free source file.
    fs::write(file("tool-dev"), "discovered").unwrap();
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
    let mut command = Command::new(file("builder"));
    command
        .current_dir(dir.path())
        .env_clear()
        .env("naktamClient", file("client"))
        .env("naktamWriter", "/nix/store/writer")
        .env("naktamWorker0", "/nix/store/worker")
        .env("naktamSelect", "default")
        .env("builder", "/nix/store/builder");
    for (i, arg) in generator.args.iter().enumerate() {
        match arg.as_slice() {
            [Part::Producer(Ref::Input(_))] => {
                command.arg("/nix/store/tool.drv").env(
                    format!("naktamRef{i}"),
                    "/nix/store/tool.drv  out /nix/store/tool-out dev /nix/store/tool-dev",
                );
            }
            [Part::Named { name, .. }] if name == "dev" => {
                command
                    .arg("tool-dev")
                    .env(format!("naktamRef{i}"), "/nix/store/tool.drv dev");
            }
            _ => panic!("unexpected capture {arg:?}"),
        }
    }
    let result = command.output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let recipes = fs::read_to_string(file("recipes")).unwrap();
    let specs = recipes
        .lines()
        .map(|s| serde_json::from_str::<serde_json::Value>(s).unwrap())
        .collect::<Vec<_>>();
    let workers = specs
        .iter()
        .filter(|s| s["builder"] == "/nix/store/worker")
        .collect::<Vec<_>>();
    assert_eq!(workers.len(), 1, "{specs:?}");
    let worker = workers[0];
    fs::write(file("source"), input).unwrap();
    let mut run = Command::new(file("worker"));
    run.env_clear().env("out", file("result")).env(
        "naktamCaptureShape",
        worker["env"]["naktamCaptureShape"].as_str().unwrap(),
    );
    for (i, arg) in worker["args"].as_array().unwrap().iter().enumerate() {
        if i == 1 {
            run.arg(file("source"));
        } else {
            run.arg(arg.as_str().unwrap());
        }
    }
    let result = run.output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let reference = naktam_nix::lower(&checked(reference)).unwrap();
    if let Some(native) = &reference.nodes[0].native {
        install(&file("reference"), native);
    } else {
        fs::write(
            file("reference"),
            reference.nodes[0].image.as_ref().unwrap(),
        )
        .unwrap();
        fs::set_permissions(file("reference"), fs::Permissions::from_mode(0o755)).unwrap();
    }
    let mut reference_command = Command::new(file("reference"));
    reference_command.env_clear().env("out", file("expected"));
    if reference.nodes[0].native.is_none() {
        reference_command.arg(file("expected"));
    }
    assert!(reference_command.status().unwrap().success());
    assert_eq!(
        fs::read(file("result")).unwrap(),
        fs::read(file("expected")).unwrap()
    );
    worker.clone()
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_worker_does_not_capture_an_erased_record_index() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", other : Object.ProducerRef = "other", P = "Std/Persist.nk" }
Title : Object.Producer -> Type
Title = tag => Text
render : { title : Text } -> Text
render = doc => "${doc.title}!"
main = {
  label <- Object.readOutput tool "dev";
  title : Title other = label;
  result <- P.persist (pure (render { title }));
  pure { default = refStore result }
}"#;
    let compile = |src| {
        verify(naktam_db::compile(src, vec!["tool".into(), "other".into()]).unwrap()).unwrap()
    };
    let indexed = compile(src.into());
    let plain = compile(src.replace("title : Title other", "title : Text"));
    let code = |program| {
        let generator = naktam_eval::graph(program).unwrap().generator.unwrap();
        assert_eq!(
            generator.args,
            [vec![Part::Named {
                drv: Ref::Input("tool".into()),
                name: "dev".into()
            }]]
        );
        serde_json::to_value(generator.native.unwrap().code()).unwrap()
    };
    assert!(
        code(&indexed) == code(&plain),
        "record index changed generated code"
    );
    // Capturing the private input binder would make the job require a KnownMap
    // capture, falling back to checked execution instead of a Text worker.
    let worker = registered_verified_worker_with_input(&indexed, b"", "discovered!");
    assert_eq!(worker["env"]["naktamCaptureShape"], "74");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_workers_project_the_selected_reference_column_only() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", P = "Std/Persist.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { decode = bytes => Just "selected" }
book : List { alternative : Ref Text, page : Ref Text, title : Text } -> Build Text
book = rows => {
  pages <- B.traverse (row => load row.page) rows;
  pure (foldList (page => rest => "${page}${rest}") "" pages)
}
main = {
  name <- Object.readOutput tool "dev";
  save = title => {
    page <- pure (B.reference codec (output tool "dev"));
    alternative <- pure (B.reference C.text (output tool "missing"));
    pure { title, page, alternative }
  };
  saved <- B.traverse save [name];
  result <- P.persist (book saved);
  pure { default = refStore result }
}"#;
    let input = b"N\x01K\x01\x01\x01\x01\x01\0b\x01o\x01d\x01y\x01\0";
    let worker = registered_worker_with_input(src, input, "selected");
    assert_eq!(worker["env"]["naktamCaptureShape"], "6c73");
    assert_eq!(
        worker["args"],
        serde_json::json!(["0100000000000000", "tool-dev"])
    );
    assert_eq!(
        worker["inputs"]["drvs"]["tool.drv"]["outputs"],
        serde_json::json!(["dev"])
    );

    // Both reads must see the same restored reference, not two copies of
    // the column or a second projection applied to an already projected Ref.
    let repeated = src.replace(
        "load row.page",
        r#"{ a <- load row.page; b <- load row.page; pure "${a}:${b}" }"#,
    );
    let again = registered_worker_with_input(&repeated, input, "selected:selected");
    assert_eq!(worker["args"], again["args"]);
    assert_eq!(worker["inputs"], again["inputs"]);

    // Neither a conditional selection nor a second consumer of the complete
    // rows may be silently rewritten to use only the projected column.
    let branch = src.replace(
        "load row.page",
        r#"(\{ True => load row.page; False => load row.alternative; }) True"#,
    );
    let twice = src.replace(
        "pages <-",
        "other <- B.traverse (row => load row.alternative) rows; pages <-",
    );
    let raw = src.replace(
        r#"B.reference codec (output tool "dev")"#,
        r#"TextRef (output tool "dev")"#,
    );
    for fallback in [branch, twice, raw] {
        let graph = naktam_nix::lower(&checked(&fallback)).unwrap();
        assert_eq!(
            graph
                .generator
                .unwrap()
                .native
                .unwrap()
                .worker_images()
                .count(),
            0
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_ref_inputs_preserve_the_producing_decoder() {
    // A valid C.text file containing "body". Decoding by type instead of by
    // provenance would incorrectly return "body" rather than "custom".
    let input = b"N\x01K\x01\x01\x01\x01\x01\0b\x01o\x01d\x01y\x01\0";
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", P = "Std/Persist.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { decode = bytes => Just "custom" }
consume : Ref Text -> Build Text
consume = r => load r
main = {
  label <- Object.readOutput tool "dev";
  page <- pure (B.reference codec (output tool "dev"));
  result <- P.persist (consume page);
  pure { default = refStore result }
}"#;
    let worker = registered_worker_with_input(src, input, "custom");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"][1], "tool-dev");
    assert_eq!(
        worker["inputs"]["drvs"]["tool.drv"]["outputs"],
        serde_json::json!(["dev"])
    );

    // A captured free reference uses the same slot for both loads. Its
    // producer is the ordinary writer, not a second computation worker.
    let bound = src
        .replace(
            r#"pure (B.reference codec (output tool "dev"))"#,
            "P.persist @{Build Text} @{Ref Text} ?{P.using codec} (pure label)",
        )
        .replace(
            "consume page",
            r#"{ a <- load page; b <- load page; pure "${a}:${b}" }"#,
        );
    let worker = registered_worker_with_input(&bound, input, "custom:custom");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"].as_array().unwrap().len(), 2);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn reference_readers_follow_higher_order_calls_and_require_agreement() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", P = "Std/Persist.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { decode = bytes => Just "custom" }
choose : Object.Store -> Text -> Build (Ref Text)
choose = source => label => (\{
  True => pure (B.reference codec source);
  False => pure (B.reference codec source);
}) (label == "discovered")
collect : (Text -> Build (Ref Text)) -> Text -> Build (Ref Text)
collect = get => label => {
  page <- get label;
  P.persist (load page)
}
main = {
  label <- Object.readOutput tool "dev";
  source = output tool "dev";
  result <- collect (choose source) label;
  pure { default = refStore result }
}"#;
    let input = b"N\x01K\x01\x01\x01\x01\x01\0b\x01o\x01d\x01y\x01\0";
    let worker = registered_worker_with_input(src, input, "custom");
    assert_eq!(worker["args"][1], "tool-dev");
    assert_eq!(
        worker["inputs"]["drvs"]["tool.drv"]["outputs"],
        serde_json::json!(["dev"])
    );

    // The same compiled site must work for every caller, not just the
    // first caller or the branch selected by the fixture's input text.
    let count = |source: &str| {
        let graph = naktam_nix::lower(&checked(source)).unwrap();
        graph
            .generator
            .unwrap()
            .native
            .unwrap()
            .worker_images()
            .count()
    };
    let two = src.replace(
        "pure { default = refStore result }",
        r#"second <- collect (x => pure (B.reference codec source)) label;
  pure { default = refStore result, other = refStore second }"#,
    );
    assert_eq!(count(&two), 1);
    for different in [
        "B.reference C.text source",
        "TextRef source",
        "DataRef source decodeUtf8",
    ] {
        let branch = src.replace(
            "False => pure (B.reference codec source)",
            &format!("False => pure ({different})"),
        );
        let caller = two.replace(
            "x => pure (B.reference codec source)",
            &format!("x => pure ({different})"),
        );
        assert_eq!(count(&branch), 0, "{different}");
        assert_eq!(count(&caller), 0, "{different}");
    }
    let escaped = two.replace("second <- collect", "use = collect; second <- use");
    assert_eq!(count(&escaped), 0);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_ref_inputs_require_a_known_uniform_wire() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", B = "Std/Build.nk", P = "Std/Persist.nk", C = "Std/Codec.nk" }
consume : List (Ref Text) -> Build Text
consume = pages => {
  texts <- B.traverse load pages;
  pure (foldList (x => xs => "${x}${xs}") "" texts)
}
main = {
  label <- Object.readOutput tool "dev";
  source = output tool "out";
  local : C.Codec Text = override C.text { decode = bytes => Just label };
  save = (x : Text) => pure (REF);
  pages <- B.traverse save [label, ""];
  result <- P.persist (consume pages);
  pure { default = refStore result }
}"#;
    for (value, workers) in [
        ("B.reference C.text source", 1),
        ("TextRef source", 0),
        ("ProvidedRef source (s => label)", 0),
        ("DataRef source decodeUtf8", 0),
        ("B.reference local source", 0),
        (
            r#"(\{ True => TextRef source; False => B.reference C.text source; }) (x == "")"#,
            0,
        ),
    ] {
        let graph = naktam_nix::lower(&checked(&src.replace("REF", value))).unwrap();
        let generator = graph.generator.unwrap().native.unwrap();
        assert_eq!(generator.worker_images().count(), workers, "{value}");
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_worker_registration_preserves_context_and_named_dependencies() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { encode = x => utf8Bytes "wire" }
render : { source : Object.Store, title : Text } -> Build Text
render = doc => { body <- readText doc.source; pure "${doc.title}:${body}" }
main = {
  label <- Object.readOutput tool "dev";
  header = output tool "dev";
  result <- P.persist @{Build Text} @{Ref Text} ?{P.using codec} (render {
    source = refStore (Object.select tool "out"), title = "${label}:${header}\0tail"
  });
  pure { default = refStore result, alias = refStore result }
}"#
    .replace("\\0", "\0");
    let worker = registered_worker(&src, "wire");
    assert_eq!(
        worker["inputs"]["drvs"]["tool.drv"]["outputs"],
        serde_json::json!(["dev", "out"])
    );
    assert_eq!(worker["args"][1], "/nix/store/tool-out");
    assert_eq!(worker["args"][2], "tool-dev");
    assert_eq!(worker["args"][3], "discovered:tool-dev");
    assert_eq!(worker["args"][4], "tail");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_workers_close_lexical_functions_and_inline_jobs() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk", B = "Std/Build.nk" }
main = {
  label <- Object.readOutput tool "dev";
  unused = output tool "missing";
  prefix = "${label}:";
  decorate = x => "${prefix}${x}:${label}";
  render : Object.StoreRef -> Build Text = source => { body <- readText (refStore source); pure (decorate body) };
  source = Object.select tool "out";
  ready = { body <- readText (refStore source); pure (decorate body) };
  captured = (ignored : Text) => { body <- readText (refStore source); pure (decorate body) };
  result <- P.persist (JOB);
  pure { default = refStore result, alias = refStore result }
}"#;
    for job in [
        r#"render (Object.select tool "out")"#,
        "ready",
        "captured label",
        r#"B.map (x => decorate x) (readText (refStore (Object.select tool "out")))"#,
        r#"{ body <- readText (refStore (Object.select tool "out")); pure (decorate body) }"#,
    ] {
        let worker = registered_worker(&src.replace("JOB", job), "discovered:body:discovered");
        // One Store and one copy of label, even though both decorate and
        // prefix use it. The compiler never demands the unused output.
        assert_eq!(worker["env"]["naktamCaptureShape"], "7374", "{job}");
        assert_eq!(worker["args"].as_array().unwrap().len(), 2);
        assert_eq!(worker["args"][1], "/nix/store/tool-out");
        assert_eq!(
            worker["inputs"]["drvs"]["tool.drv"]["outputs"],
            serde_json::json!(["out"])
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn inferred_worker_data_layouts_keep_lists_booleans_and_large_naturals() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk", L = "Std/List.nk" }
count : List Nat -> Bool -> Build Nat
count = xs => enabled => pure ((\{ True => L.sum (L.map (x => x - x) xs) + L.length xs; False => 0; }) enabled)
main = {
  label <- Object.readOutput tool "dev";
  r <- P.persist (count [0, 256] (label == "yes"));
  pure { default = refStore r }
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    let images = graph
        .generator
        .unwrap()
        .native
        .unwrap()
        .worker_images()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(images.len(), 1);
    let dir = tempfile::tempdir().unwrap();
    let worker = dir.path().join("worker");
    fs::write(&worker, &images[0]).unwrap();
    fs::set_permissions(&worker, fs::Permissions::from_mode(0o755)).unwrap();
    let mut data = 3u32.to_le_bytes().to_vec();
    for digits in [vec![], vec![0, 1], vec![255; 16]] {
        data.extend_from_slice(&(digits.len() as u32).to_le_bytes());
        data.extend(digits);
    }
    data.push(1);
    let hex = data.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let out = dir.path().join("out");
    assert!(
        Command::new(worker)
            .env_clear()
            .env("out", &out)
            .env("naktamCaptureShape", "6c6e62")
            .arg(hex)
            .status()
            .unwrap()
            .success()
    );
    let reference = naktam_nix::lower(&checked(
        r#"!{ Object = "Std/Object.nk", P = "Std/Persist.nk" }
main = { r <- P.persist (pure 3); pure { default = refStore r } }"#,
    ))
    .unwrap();
    let ordinary = dir.path().join("ordinary");
    install(&ordinary, reference.nodes[0].native.as_ref().unwrap());
    let expected = dir.path().join("expected");
    assert!(
        Command::new(ordinary)
            .env_clear()
            .env("out", &expected)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(fs::read(out).unwrap(), fs::read(expected).unwrap());
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn interface_persistence_infers_independent_workers() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
compute : Object.StoreRef -> Build Text
compute = source => readText (refStore source)
main = {
  label <- Object.readOutput tool "dev";
  result <- I.persist (I.stored "default" (I.Framed C.text)) (compute (Object.select tool "dev"));
  pure (Exports [I.export (I.stored "default" (I.Framed C.text)) result])
}"#;
    let binary = src
        .replace(
            "!{ Object = \"Std/Object.nk\",",
            "!{ Object = \"Std/Object.nk\", X = \"Std/Bytes.nk\",",
        )
        .replace(
            "compute : Object.StoreRef -> Build Text",
            "compute : Object.StoreRef -> Build X.Bytes",
        )
        .replace(
            "readText (refStore source)",
            "bind (readText (refStore source)) (label => pure (X.encodeUtf8 label))",
        )
        .replace("I.Framed C.text", "I.Framed C.binary");
    for source in [src.to_owned(), binary] {
        let images = |source: &str| {
            let graph = naktam_nix::lower(&checked(source)).unwrap();
            graph
                .generator
                .unwrap()
                .native
                .unwrap()
                .worker_images()
                .collect::<Result<Vec<_>, _>>()
                .unwrap()
        };
        let baseline = images(&source);
        assert_eq!(
            baseline.len(),
            1,
            "representation-aware persistence should retain independent computation"
        );
        let unrelated = source.replace(
            "!{ Object = \"Std/Object.nk\",",
            "!{ Object = \"Std/Object.nk\", Unused = \"Std/Config.nk\",",
        );
        assert!(
            baseline == images(&unrelated),
            "unused import changed an interface worker image"
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn interface_workers_preserve_representation_bytes_and_named_inputs() {
    for (format, ty, read, value) in [
        (
            "I.RawText",
            "Text",
            "readText (refStore source)",
            "\"é\0body\"",
        ),
        (
            "I.Framed C.text",
            "Text",
            "readText (refStore source)",
            "\"é\0body\"",
        ),
        (
            "I.Framed codec",
            "Text",
            "readText (refStore source)",
            "\"é\0body\"",
        ),
        (
            "I.RawBytes",
            "X.Bytes",
            "X.read (Object.artifactRef (refStore source))",
            "bytes",
        ),
        (
            "I.Framed C.binary",
            "X.Bytes",
            "X.read (Object.artifactRef (refStore source))",
            "bytes",
        ),
    ] {
        let header = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk", X = "Std/Bytes.nk" }
codec : C.Codec Text
codec = override C.text { encode = text => utf8Bytes "custom" }
bytes : X.Bytes
bytes = (\{ Just value => value; Nothing => X.empty; }) (X.fromOctets [0, 255, 1])
"#;
        let src = format!(
            r#"{header}
compute : Object.StoreRef -> Build {ty}
compute = source => {read}
main = {{
  label <- Object.readOutput tool "dev";
  result <- I.persist (I.stored "default" ({format})) (compute (Object.select tool "dev"));
  pure (Exports [I.export (I.stored "default" ({format})) result])
}}"#
        );
        let reference = format!(
            r#"{header}
main = {{
  result <- I.persist (I.stored "default" ({format})) (pure ({value}));
  pure (Exports [I.export (I.stored "default" ({format})) result])
}}"#
        );
        let input: &[u8] = if ty == "Text" {
            "é\0body".as_bytes()
        } else {
            &[0, 255, 1]
        };
        let saved = src
            .replace("compute : Object.StoreRef", &format!("compute : I.Saved {ty} ({format})"))
            .replace(&format!("compute = source => {read}"), "compute = saved => I.load saved")
            .replace(
                "(compute (Object.select tool \"dev\"))",
                &format!(r#"(compute (I.get (I.stored "page" ({format})) {{ page = output tool "dev" }}))"#),
            );
        let frame = |bytes: &[u8]| {
            bytes
                .iter()
                .flat_map(|byte| [*byte, 1])
                .chain([0])
                .collect::<Vec<_>>()
        };
        let stored = if format.starts_with("I.Framed") {
            let mut bytes = frame(&[b'N', b'K', 1, if ty == "Text" { 1 } else { 3 }]);
            bytes.extend(frame(input));
            bytes
        } else {
            input.to_vec()
        };
        for (source, bytes) in [(&src, input), (&saved, stored.as_slice())] {
            let worker = registered_worker_with_reference(source, bytes, &reference);
            assert_eq!(worker["env"]["naktamCaptureShape"], "73", "{format}");
            assert_eq!(worker["args"][1], "tool-dev");
            assert_eq!(
                worker["inputs"]["drvs"]["tool.drv"]["outputs"],
                serde_json::json!(["dev"])
            );
        }
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn interface_saved_inputs_restore_the_checked_format() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { decode = bytes => Just "custom" }
consume : I.Saved Text (I.Framed codec) -> Build Text
consume = saved => I.load saved
main = {
  label <- Object.readOutput tool "dev";
  saved <- pure (I.get (I.stored "page" (I.Framed codec)) { page = output tool "dev" });
  result <- I.persist (I.stored "default" (I.Framed C.text)) (consume saved);
  pure (Exports [I.export (I.stored "default" (I.Framed C.text)) result])
}"#;
    let input = b"N\x01K\x01\x01\x01\x01\x01\0b\x01o\x01d\x01y\x01\0";
    let worker = registered_worker_with_input(src, input, "custom");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"][1], "tool-dev");
    let lexical = src.replace(
        "(consume saved)",
        "{ a <- I.load saved; b <- I.load saved; pure \"${a}:${b}\" }",
    );
    let worker = registered_worker_with_input(&lexical, input, "custom:custom");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"].as_array().unwrap().len(), 2);
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn interface_saved_lists_and_projected_fields_select_only_their_stores() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk", B = "Std/Build.nk" }
codec : C.Codec Text
codec = override C.text { decode = bytes => Just "selected" }
consume : List (I.Saved Text (I.Framed codec)) -> Build Text
consume = refs => {
  values <- B.traverse I.load refs;
  pure (foldList (value => rest => "${value}${rest}") "" values)
}
main = {
  label <- Object.readOutput tool "dev";
  saved <- pure (I.get (I.stored "page" (I.Framed codec)) { page = output tool "dev" });
  result <- I.persist (I.stored "default" (I.Framed C.text)) (consume [saved]);
  pure (Exports [I.export (I.stored "default" (I.Framed C.text)) result])
}"#;
    let input = b"N\x01K\x01\x01\x01\x01\x01\0b\x01o\x01d\x01y\x01\0";
    for source in [
        src.to_owned(),
        src.replace(
            "List (I.Saved Text (I.Framed codec))",
            "List { ignored : Object.Store, page : I.Saved Text (I.Framed codec) }",
        )
        .replace(
            "B.traverse I.load refs",
            "B.traverse (row => I.load row.page) refs",
        )
        .replace(
            "(consume [saved])",
            "(consume [{ ignored = output tool \"absent\", page = saved }])",
        ),
    ] {
        let worker = registered_worker_with_input(&source, input, "selected");
        assert_eq!(worker["env"]["naktamCaptureShape"], "6c73");
        assert_eq!(worker["args"].as_array().unwrap().len(), 2);
        assert_eq!(worker["args"][1], "tool-dev");
        assert_eq!(
            worker["inputs"]["drvs"]["tool.drv"]["outputs"],
            serde_json::json!(["dev"])
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn interface_workers_keep_loading_errors_in_the_worker() {
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    for (format, input, error) in [
        ("I.RawText", &b"\xff"[..], "invalid UTF-8"),
        (
            "I.Framed C.text",
            &b"not a frame"[..],
            "invalid persisted data",
        ),
    ] {
        let src = format!(
            r#"!{{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }}
consume : I.Saved Text ({format}) -> Build Text
consume = saved => I.load saved
main = {{
  label <- Object.readOutput tool "dev";
  saved <- pure (I.get (I.stored "page" ({format})) {{ page = output tool "dev" }});
  result <- I.persist (I.stored "default" (I.Framed C.text)) (consume saved);
  pure (Exports [I.export (I.stored "default" (I.Framed C.text)) result])
}}"#
        );
        let wrapped = src.replace(
            "main =",
            "save : Build Text -> Build (I.Saved Text (I.Framed C.text))\nsave = I.persist (I.stored \"default\" (I.Framed C.text))\nmain =",
        ).replace(
            "result <- I.persist (I.stored \"default\" (I.Framed C.text))",
            "result <- save",
        );
        for src in [src, wrapped] {
            let graph = naktam_nix::lower(&checked(&src)).unwrap();
            let native = graph.generator.unwrap().native.unwrap();
            let images = native
                .worker_images()
                .collect::<Result<Vec<_>, _>>()
                .unwrap();
            assert_eq!(images.len(), 1);
            let dir = tempfile::tempdir().unwrap();
            let worker = dir.path().join("worker");
            let source = dir.path().join("source");
            fs::write(&worker, &images[0]).unwrap();
            fs::set_permissions(&worker, fs::Permissions::from_mode(0o755)).unwrap();
            fs::write(&source, input).unwrap();
            let result = Command::new(worker)
                .env_clear()
                .env("out", dir.path().join("result"))
                .env("naktamCaptureShape", "73")
                .arg("00000000")
                .arg(source)
                .output()
                .unwrap();
            assert!(!result.status.success());
            assert!(
                String::from_utf8_lossy(&result.stderr).contains(error),
                "{}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
    }
}

#[test]
fn interface_persistence_keeps_runtime_formats_and_functions_checked() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
compute : Object.Store -> Build Text
compute = source => readText source
main = {
  label <- Object.readOutput tool "dev";
  format = I.Framed C.text;
  result <- I.persist (I.stored "default" format) (compute (refStore (Object.select tool "dev")));
  pure (Exports [I.export (I.stored "default" format) result])
}"#;
    let function = src
        .replace(
            "format = I.Framed C.text;",
            "format = I.Framed C.text;\n  f <- pure compute;",
        )
        .replace(
            "(compute (refStore (Object.select tool \"dev\")))",
            "(f (refStore (Object.select tool \"dev\")))",
        );
    let runtime = src.replace(
        "format = I.Framed C.text;",
        "format <- pure (I.Framed C.text);",
    );
    let writer = src.replace(
        r#"(compute (refStore (Object.select tool "dev")))"#,
        "(pure label)",
    );
    let captured_codec = src.replace(
        "format = I.Framed C.text;",
        "format = I.Framed (override C.text { encode = value => utf8Bytes label });",
    );
    for source in [src.to_owned(), runtime, function, writer, captured_codec] {
        let graph = naktam_nix::lower(&checked(&source)).unwrap();
        assert_eq!(
            graph
                .generator
                .unwrap()
                .native
                .unwrap()
                .worker_images()
                .count(),
            usize::from(source == src),
            "{source}"
        );
    }
}
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_persistence_wrappers_keep_independent_workers() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
compute : Object.StoreRef -> Build Text
compute = source => readText (refStore source)
save : Build Text -> Build (I.Saved Text (I.Framed C.text))
save = job => I.persist (I.stored "default" (I.Framed C.text)) job
main = {
  label <- Object.readOutput tool "dev";
  result <- SAVE (compute (Object.select tool "dev"));
  pure (Exports [I.export (I.stored "default" (I.Framed C.text)) result])
}"#;
    let images = |call: &str| {
        let graph = naktam_nix::lower(&checked(&src.replace("SAVE", call))).unwrap();
        graph
            .generator
            .unwrap()
            .native
            .unwrap()
            .worker_images()
            .collect::<Result<Vec<_>, _>>()
            .unwrap()
    };
    let direct = images("I.persist (I.stored \"default\" (I.Framed C.text))");
    assert_eq!(direct.len(), 1);
    let wrapped = images("save");
    assert_eq!(
        wrapped.len(),
        1,
        "a forwarding wrapper must retain the worker boundary"
    );
    assert!(
        direct == wrapped,
        "forwarding changed the computation image"
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_wrappers_follow_aliases_chains_and_local_bindings() {
    let header = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
field = I.stored "default" (I.Framed C.text)
compute : Object.StoreRef -> Build Text
compute = source => readText (refStore source)
"#;
    let body = r#"main = {
  label <- Object.readOutput tool "dev";
  LOCAL
  result <- CALL (compute (Object.select tool "dev"));
  pure (Exports [I.export field result])
}"#;
    let images = |declarations: &str, local: &str, call: &str| {
        let source = format!(
            "{header}{declarations}\n{}",
            body.replace("LOCAL", local).replace("CALL", call)
        );
        let graph = naktam_nix::lower(&checked(&source)).unwrap();
        let native = graph.generator.unwrap().native.unwrap();
        let workers = native
            .worker_images()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(workers.len(), 1, "{:?}", native.persistence_sites);
        workers
    };
    let baseline = images("", "", "I.persist field");
    let signature = "Build Text -> Build (I.Saved Text (I.Framed C.text))";
    for declarations in [
        format!("save : {signature}\nsave = I.persist field"),
        format!(
            "save : {signature}\nsave = job => I.persist field job\nagain : {signature}\nagain = job => save job\nlast : {signature}\nlast = again"
        ),
    ] {
        let call = if declarations.contains("last =") {
            "last"
        } else {
            "save"
        };
        assert!(baseline == images(&declarations, "", call));
    }
    for local in [
        "save = (job : Build Text) => I.persist field job;",
        "save = (job : Build Text) => I.persist field job; again = (job : Build Text) => save job;",
        "chosen = I.stored \"other-${label}\" (I.Framed C.text); save : Build Text -> Build (I.Saved Text (I.Framed C.text)) = I.persist chosen;",
    ] {
        let call = if local.contains("again =") {
            "again"
        } else {
            "save"
        };
        assert!(baseline == images("", local, call));
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_wrappers_preserve_saved_readers_and_named_dependencies() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { decode = bytes => Just "decoded" }
save : Build Text -> Build (I.Saved Text (I.Framed C.text))
save = job => I.persist (I.stored "default" (I.Framed C.text)) job
consume : I.Saved Text (I.Framed codec) -> Build Text
consume = saved => { a <- I.load saved; b <- I.load saved; pure "${a}:${b}" }
main = {
  label <- Object.readOutput tool "dev";
  saved <- pure (I.get (I.stored "page" (I.Framed codec)) { page = output tool "dev" });
  result <- save (consume saved);
  pure (Exports [I.export (I.stored "default" (I.Framed C.text)) result])
}"#;
    let input = b"N\x01K\x01\x01\x01\x01\x01\0b\x01o\x01d\x01y\x01\0";
    let worker = registered_worker_with_input(src, input, "decoded:decoded");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"].as_array().unwrap().len(), 2);
    assert_eq!(worker["args"][1], "tool-dev");
    assert_eq!(
        worker["inputs"]["drvs"]["tool.drv"]["outputs"],
        serde_json::json!(["dev"])
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_wrappers_keep_sequencing_branches_and_runtime_callbacks_checked() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk", B = "Std/Build.nk" }
field = I.stored "default" (I.Framed C.text)
compute : Object.StoreRef -> Build Text
compute = source => readText (refStore source)
save : Build Text -> Build (I.Saved Text (I.Framed C.text))
save = job => BODY
main = {
  label <- Object.readOutput tool "dev";
  LOCAL
  result <- CALL (compute (Object.select tool "dev"));
  pure (Exports [I.export field result])
}"#;
    for (body, local, call) in [
        ("{ ignored <- pure True; I.persist field job }", "", "save"),
        (
            "(\\{ True => I.persist field job; False => I.persist field job; }) True",
            "",
            "save",
        ),
        ("I.persist field job", "f <- pure save;", "f"),
    ] {
        let source = src
            .replace("BODY", body)
            .replace("LOCAL", local)
            .replace("CALL", call);
        let graph = naktam_nix::lower(&checked(&source)).unwrap();
        let native = graph.generator.unwrap().native.unwrap();
        assert_eq!(native.worker_images().count(), 0, "{source}");
        assert!(
            native.persistence_sites.iter().any(|site| matches!(
                site.execution,
                naktam_eval::PersistenceExecution::Checked(_)
            )),
            "{:?}",
            native.persistence_sites
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_wrappers_preserve_raw_framed_and_binary_bytes() {
    for (format, ty, read, value, input) in [
        (
            "I.RawText",
            "Text",
            "readText (refStore source)",
            "\"é\0body\"",
            &b"\xc3\xa9\0body"[..],
        ),
        (
            "I.Framed C.text",
            "Text",
            "readText (refStore source)",
            "\"é\0body\"",
            &b"\xc3\xa9\0body"[..],
        ),
        (
            "I.RawBytes",
            "X.Bytes",
            "X.read (Object.artifactRef (refStore source))",
            "bytes",
            &b"\0\xff\x01"[..],
        ),
        (
            "I.Framed C.binary",
            "X.Bytes",
            "X.read (Object.artifactRef (refStore source))",
            "bytes",
            &b"\0\xff\x01"[..],
        ),
    ] {
        let header = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk", X = "Std/Bytes.nk" }
bytes : X.Bytes
bytes = (\{ Just value => value; Nothing => X.empty; }) (X.fromOctets [0, 255, 1])
"#;
        let src = format!(
            r#"{header}
save : Build {ty} -> Build (I.Saved {ty} ({format}))
save = I.persist (I.stored "default" ({format}))
compute : Object.StoreRef -> Build {ty}
compute = source => {read}
main = {{
  label <- Object.readOutput tool "dev";
  result <- save (compute (Object.select tool "dev"));
  pure (Exports [I.export (I.stored "default" ({format})) result])
}}"#
        );
        let reference = format!(
            r#"{header}
main = {{
  result <- I.persist (I.stored "default" ({format})) (pure ({value}));
  pure (Exports [I.export (I.stored "default" ({format})) result])
}}"#
        );
        let worker = registered_worker_with_reference(&src, input, &reference);
        assert_eq!(worker["env"]["naktamCaptureShape"], "73");
        assert_eq!(
            worker["inputs"]["drvs"]["tool.drv"]["outputs"],
            serde_json::json!(["dev"])
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_plain_persistence_preserves_the_codec() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { encode = value => utf8Bytes "wire" }
save : Build Text -> Build (Ref Text)
save = job => P.persist @{Build Text} @{Ref Text} ?{P.using codec} job
compute : Object.StoreRef -> Build Text
compute = source => readText (refStore source)
main = {
  label <- Object.readOutput tool "dev";
  result <- save (compute (Object.select tool "dev"));
  pure { default = refStore result }
}"#;
    let worker = registered_worker(src, "wire");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"][1], "tool-dev");
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_alias_analysis_preserves_long_chains() {
    let signature = "Build Text -> Build (I.Saved Text (I.Framed C.text))";
    let mut src = format!(
        r#"!{{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }}
field = I.stored "default" (I.Framed C.text)
save0 : {signature}
save0 = I.persist field
"#
    );
    for i in 1..24 {
        src.push_str(&format!("save{i} : {signature}\nsave{i} = save{}\n", i - 1));
    }
    src.push_str(
        r#"compute : Object.StoreRef -> Build Text
compute = source => readText (refStore source)
main = {
  label <- Object.readOutput tool "dev";
  result <- save23 (compute (Object.select tool "dev"));
  pure (Exports [I.export field result])
}"#,
    );
    let graph = naktam_nix::lower(&checked(&src)).unwrap();
    let native = graph.generator.unwrap().native.unwrap();
    let images = native
        .worker_images()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(images.len(), 1);
    let direct = src.replace("result <- save23", "result <- I.persist field");
    let graph = naktam_nix::lower(&checked(&direct)).unwrap();
    let baseline = graph
        .generator
        .unwrap()
        .native
        .unwrap()
        .worker_images()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert!(
        images == baseline,
        "a long forwarding chain changed the worker"
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_wrappers_do_not_demand_discarded_arguments() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
field = I.stored "default" (I.Framed C.text)
save : Object.StoreRef -> Build Text -> Build (I.Saved Text (I.Framed C.text))
save = ignored => job => I.persist field job
compute : Object.StoreRef -> Build Text
compute = source => readText (refStore source)
main = {
  label <- Object.readOutput tool "dev";
  result <- save (Object.select tool "absent") (compute (Object.select tool "dev"));
  pure (Exports [I.export field result])
}"#;
    let worker = registered_worker(src, "body");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"].as_array().unwrap().len(), 2);
    assert_eq!(
        worker["inputs"]["drvs"]["tool.drv"]["outputs"],
        serde_json::json!(["dev"])
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn forwarding_worker_specializations_are_local_to_each_call() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", I = "Std/Interface.nk", C = "Std/Codec.nk" }
field = I.stored "default" (I.Framed C.text)
save : Build Text -> Build (I.Saved Text (I.Framed C.text))
save = job => I.persist field job
first : Text -> Build Text
first = label => pure "first:${label}"
second : Text -> Build Text
second = label => pure "second:${label}"
main = {
  label <- Object.readOutput tool "dev";
  a <- SAVE (first label);
  b <- SAVE (second label);
  pure (Exports [I.export (I.stored "a" (I.Framed C.text)) a,
                 I.export (I.stored "b" (I.Framed C.text)) b])
}"#;
    let images = |call| {
        let graph = naktam_nix::lower(&checked(&src.replace("SAVE", call))).unwrap();
        graph
            .generator
            .unwrap()
            .native
            .unwrap()
            .worker_images()
            .collect::<Result<Vec<_>, _>>()
            .unwrap()
    };
    let direct = images("I.persist field");
    assert_eq!(direct.len(), 2);
    assert!(direct[0] != direct[1]);
    assert!(
        direct == images("save"),
        "one invocation changed another's worker"
    );
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn imported_forwarding_helper_preserves_custom_reader_provenance() {
    let mut db = naktam_db::Database::default();
    let ws = naktam_db::Workspace::new(&db, Default::default());
    ws.put(
        &mut db,
        "ReaderHelper.nk".into(),
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", C = "Std/Codec.nk" }
codec : C.Codec Text
codec = override C.text { decode = bytes => Just "custom" }
reference : Object.Store -> Build (Ref Text)
reference = source => pure (B.reference codec source)
plainReference : Object.Store -> Build (Ref Text)
plainReference = source => pure (B.reference C.text source)
{ reference, plainReference }"#
            .into(),
        vec![],
    );
    let root = ws.put(
        &mut db,
        "Main.nk".into(),
        r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", H = "ReaderHelper.nk", P = "Std/Persist.nk" }
consume : Ref Text -> Build Text
consume = page => load page
main = {
  label <- Object.readOutput tool "dev";
  page <- H.reference (output tool "dev");
  result <- P.persist (consume page);
  pure { default = refStore result }
}"#
        .into(),
        vec!["tool".into()],
    );
    let program = naktam_db::link(&db, ws, root).verify().unwrap();
    let input = b"N\x01K\x01\x01\x01\x01\x01\0b\x01o\x01d\x01y\x01\0";
    let worker = registered_verified_worker_with_input(&program, input, "custom");
    assert_eq!(worker["env"]["naktamCaptureShape"], "73");
    assert_eq!(worker["args"][1], "tool-dev");
    assert_eq!(
        worker["inputs"]["drvs"]["tool.drv"]["outputs"],
        serde_json::json!(["dev"])
    );

    let matching = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", H = "ReaderHelper.nk", P = "Std/Persist.nk" }
consume : Ref Text -> Build Text
consume = page => load page
main = {
  label <- Object.readOutput tool "dev";
  source = output tool "dev";
  page <- (\{ True => H.reference source; False => H.reference source; }) (label == "discovered");
  result <- P.persist (consume page);
  pure { default = refStore result }
}"#;
    let matching = ws.put(
        &mut db,
        "Matching.nk".into(),
        matching.into(),
        vec!["tool".into()],
    );
    let matching = naktam_db::link(&db, ws, matching).verify().unwrap();
    assert_eq!(
        naktam_nix::lower(&matching)
            .unwrap()
            .generator
            .unwrap()
            .native
            .unwrap()
            .worker_images()
            .count(),
        1,
        "matching imported reader paths should preserve the worker"
    );

    let conflicting = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", H = "ReaderHelper.nk", P = "Std/Persist.nk" }
consume : Ref Text -> Build Text
consume = page => load page
main = {
  label <- Object.readOutput tool "dev";
  source = output tool "dev";
  page <- (\{ True => H.reference source; False => H.plainReference source; }) (label == "discovered");
  result <- P.persist (consume page);
  pure { default = refStore result }
}"#;
    let conflicting = ws.put(
        &mut db,
        "Conflict.nk".into(),
        conflicting.into(),
        vec!["tool".into()],
    );
    let conflicting = naktam_db::link(&db, ws, conflicting).verify().unwrap();
    assert_eq!(
        naktam_nix::lower(&conflicting)
            .unwrap()
            .generator
            .unwrap()
            .native
            .unwrap()
            .worker_images()
            .count(),
        0,
        "imported reader paths with different decoders must retain checked execution"
    );
}

#[test]
fn deferred_single_reference_has_only_the_default_selection() {
    let program = checked(
        r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool" }
main = {
  value <- Object.readOutput tool "dev";
  store (pure value)
}"#,
    );
    let graph = naktam_eval::selected_graph(&program, "default").unwrap();
    assert!(graph.generator.is_some());
    assert_eq!(
        graph.deferred,
        Some(Frontier::ReadText(Export::Selected {
            drv: Ref::Input("tool".into()),
            name: "dev".into()
        }))
    );
    let err = naktam_eval::selected_graph(&program, "other").unwrap_err();
    assert!(err.to_string().contains("choose --output from: default"));
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn discovered_collection_errors_match_static_selection_before_rpc() {
    use std::{fs, process::Command};
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("key");
    let builder = dir.path().join("builder");
    for (key, entries, message) in [
        (
            "z",
            r#"ExportStore key s, ExportStore "a" s"#,
            "unknown output `missing`; choose --output from: a, z",
        ),
        (
            "a",
            r#"ExportStore key s, ExportStore "a" s"#,
            "duplicate export `a`",
        ),
        (
            "bad=name",
            "ExportStore key s",
            r#"invalid export name "bad=name""#,
        ),
        ("z", "ExportStore s.path s", "invalid ObjectEntry name"),
        ("z", "", "empty package collection"),
    ] {
        let src = format!(
            r#"!{{ O = "Std/Object.nk", tool : O.ProducerRef = "tool" }}
main = {{
  s = output tool "dev";
  key <- readText s;
  pure (Exports [{entries}])
}}"#
        );
        let known = checked(&src.replace("readText s", &format!("pure \"{key}\"")));
        let err = naktam_eval::selected_graph(&known, "missing").unwrap_err();
        assert_eq!(err.to_string(), message);
        let graph = naktam_eval::selected_graph(&checked(&src), "missing").unwrap();
        let generator = graph.generator.unwrap();
        assert_eq!(generator.args.len(), 1);
        install(&builder, generator.native.as_ref().unwrap());
        fs::write(&input, key).unwrap();
        let result = Command::new(&builder)
            .env_clear()
            .env("naktamSelect", "missing")
            .arg(&input)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(1));
        assert_eq!(
            String::from_utf8_lossy(&result.stderr),
            format!("naktam builder: {message}\n")
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn native_continuation_publishes_a_single_persisted_reference() {
    let src = r#"!{ Object = "Std/Object.nk", tool : Object.ProducerRef = "tool", P = "Std/Persist.nk" }
main = {
  title <- Object.readOutput tool "dev";
  P.persist (pure "${title}!")
}"#;
    // Run the generator's default selection and the captured worker without Nix.
    registered_worker_with_input(src, b"", "discovered!");
}

#[test]
fn derivation_records_are_editable_but_not_producer_identities() {
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
spec : B.Drv
spec = { name = "original", system = "os", builder = "cmd", args = [] }
main = B.derive B.file (override spec { name = "edited" })"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    assert_eq!(graph.nodes[0].name, "edited");
    assert_eq!(graph.outputs["default"], Export::Drv(Ref::Node(0)));
    let head = src.split_once("main =").unwrap().0;
    for bad in [
        "output spec \"out\"",
        "ProductRef spec B.file",
        "TextRef spec",
        "readText spec",
    ] {
        let program = naktam_db::compile(format!("{head}main = {bad}"), vec![]).unwrap();
        assert!(verify(program).is_err(), "{bad}");
    }
}

#[test]
fn typed_derivation_helpers_accept_extended_rows() {
    let base = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", P = "Std/Producer.nk" }
spec : B.Drv
spec = B.recipe "consumer" "os" "cmd" []
vars = { LABEL = "consumer" }
extended = B.withEnv vars spec
main = B.derive B.file extended"#;
    let named = base.replace(
        "main = B.derive B.file extended",
        r#"layout = {
  one = P.field (P.outputs ["out", "dev"]) "runtime" "out" B.file;
  P.contract (P.field one "headers" "dev" B.file)
}
main = { origin <- P.derive layout extended; pair <- P.views origin; pure { default = pair.runtime, header = pair.headers } }"#,
    );
    for (src, outputs) in [(base, vec!["out"]), (named.as_str(), vec!["out", "dev"])] {
        let graph = naktam_eval::graph(&checked(src)).unwrap();
        assert_eq!(graph.nodes.len(), 1);
        assert_eq!(graph.nodes[0].outputs, outputs);
        assert_eq!(
            graph.nodes[0].env["LABEL"],
            [Part::Literal("consumer".into())]
        );
    }
}

#[test]
fn typed_recipe_adapters_check_literals_and_aliases() {
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
make = B.derive B.file
main = {
  a <- make { name = "a", system = "os", builder = "cmd", args = [], sha256 = "digest" };
  b <- B.derive B.file { name = "b", system = "os", builder = "cmd", args = [], env = { LABEL = "ok" }, sha256 = "digest" };
  pure { a, b }
}"#;
    let graph = naktam_eval::graph(&checked(src)).unwrap();
    assert_eq!(graph.nodes.len(), 2);
    for node in &graph.nodes {
        assert_eq!(node.sha256.as_deref(), Some("digest"));
        assert!(node.args.is_empty());
    }
    for (field, expected) in [
        ("extra = 1", "unexpected derivation field"),
        (
            "outputs = [\"out\", \"dev\"]",
            "unexpected derivation field",
        ),
        (
            "env = { __bad = \"value\" }",
            "reserved environment variable",
        ),
        ("env = { LABEL = 1 }", "Text"),
    ] {
        let bad = src.replace("env = { LABEL = \"ok\" }", field);
        let error = naktam_db::compile(bad, vec![])
            .and_then(verify)
            .err()
            .expect("invalid recipe")
            .to_string();
        assert!(error.contains(expected), "{field}: {error}");
    }
}

#[test]
fn checked_derivation_accepts_an_extended_recipe_when_derived_at_its_call_site() {
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
spec = B.recipe "consumer" "os" "cmd" []
vars = { LABEL = "value" }
extended = B.withEnv vars spec
main = {
  producer = B.allocate evidence (B.withOutputs ["out", "dev"] extended);
  default <- B.select B.file producer "out";
  dev <- B.select B.file producer "dev";
  pure { default, dev }
}"#;
    let graph = naktam_eval::graph(&checked(src)).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    assert_eq!(graph.nodes[0].outputs, ["out", "dev"]);
    assert_eq!(graph.nodes[0].env["LABEL"], [Part::Literal("value".into())]);
    assert_eq!(
        graph.outputs["default"],
        Export::Selected {
            drv: Ref::Node(0),
            name: "out".into()
        }
    );
    assert_eq!(
        graph.outputs["dev"],
        Export::Selected {
            drv: Ref::Node(0),
            name: "dev".into()
        }
    );
}

#[test]
fn named_derivation_views_share_one_producer() {
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", P = "Std/Producer.nk" }
layout = {
  base = P.field (P.outputs ["out", "dev"]) "runtime" "out" B.directory;
  P.contract (P.field base "headers" "dev" B.directory)
}
main = {
  origin <- P.derive layout (B.recipe "pair" "os" "cmd" []);
  pair <- P.views origin;
  pure { default = pair.runtime, headers = pair.headers }
}"#;
    let graph = naktam_nix::lower(&checked(src)).unwrap();
    assert_eq!(graph.nodes.len(), 1);
    assert_eq!(graph.nodes[0].outputs, ["out", "dev"]);
    for (field, name) in [("default", "out"), ("headers", "dev")] {
        assert_eq!(
            graph.outputs[field],
            Export::Selected {
                drv: Ref::Node(0),
                name: name.into()
            }
        );
    }
}
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
#[test]
fn deferred_recipe_dependencies_follow_final_fields() {
    use naktam_db::lock::Object;
    use std::{fs, os::unix::fs::PermissionsExt, process::Command};
    let src = include_str!("../../../tests/build/recipe-dependencies.nk")
        .replace(
            "!{ Object = \"Std/Object.nk\",",
            "!{ Object = \"Std/Object.nk\", trigger : Object.StoreRef = \"trigger\",",
        )
        .replace("main = {", "main = { label <- readText (refStore trigger);")
        .replace("\"consumer\"", "label");
    let pins = [
        ("trigger".into(), Object::Store("trigger".into())),
        ("source".into(), Object::Store("source".into())),
        ("shell".into(), Object::Drv("shell".into())),
        ("lib".into(), Object::Drv("lib".into())),
    ]
    .into();
    let program = verify(naktam_db::compile_with_inputs(src, &pins).unwrap()).unwrap();
    let generator = naktam_eval::graph(&program).unwrap().generator.unwrap();
    let dir = tempfile::tempdir().unwrap();
    let file = |s: &str| dir.path().join(s);
    install(&file("builder"), generator.native.as_ref().unwrap());
    fs::write(file("trigger"), "consumer").unwrap();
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
        .env("naktamSelect", "full")
        .env("builder", "/nix/store/builder");
    for (i, arg) in generator.args.iter().enumerate() {
        match arg.as_slice() {
            [Part::Producer(Ref::Input(k))] => {
                run.arg(format!("/nix/store/{k}.drv")).env(
                    format!("naktamRef{i}"),
                    format!("/nix/store/{k}.drv  out /nix/store/{k} dev /nix/store/{k}-dev"),
                );
            }
            [Part::Store(k)] if k == "trigger" => {
                run.arg(file("trigger"));
            }
            [Part::Store(k)] if k == "source" => {
                run.arg("/nix/store/source");
            }
            _ => panic!("unexpected capture {arg:?}"),
        }
    }
    assert!(run.status().unwrap().success());
    let recipes = fs::read_to_string(file("recipes")).unwrap();
    let specs = recipes
        .lines()
        .map(|line| serde_json::from_str::<serde_json::Value>(line).unwrap())
        .collect::<Vec<_>>();
    for key in [
        "full", "renamed", "noDev", "fewer", "noSource", "noTool", "edited",
    ] {
        let name = if key == "full" {
            "consumer".to_string()
        } else {
            format!("consumer-{key}")
        };
        let spec = specs
            .iter()
            .find(|s| s["name"] == name)
            .unwrap_or_else(|| panic!("missing {name}: {recipes}"));
        let inputs = &spec["inputs"];
        let drvs = inputs["drvs"].as_object().unwrap();
        assert_eq!(
            drvs.len(),
            if key == "noTool" { 1 } else { 2 },
            "{key}: {spec}"
        );
        if key != "noTool" {
            assert_eq!(drvs["shell.drv"]["outputs"], serde_json::json!(["out"]));
        }
        let mut outputs = drvs["lib.drv"]["outputs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|x| x.as_str().unwrap())
            .collect::<Vec<_>>();
        outputs.sort();
        assert_eq!(
            outputs,
            if matches!(key, "noDev" | "edited") {
                vec!["out"]
            } else {
                vec!["dev", "out"]
            },
            "{key}: {spec}"
        );
        assert_eq!(
            inputs["srcs"],
            if matches!(key, "noSource" | "edited") {
                serde_json::json!([])
            } else {
                serde_json::json!(["source"])
            },
            "{key}: {spec}"
        );
    }
}

#[test]
fn producer_identity_cannot_be_reconstructed_from_views() {
    let src = r#"!{ Object = "Std/Object.nk", P = "Std/Producer.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool" }
layout = P.contract (P.field (P.outputs ["out"]) "file" "out" B.file)
accept : P.Producer layout -> Build Object.ProducerRef
accept = origin => B.map (row => row.drv) (P.views origin)
main = {
  first = P.assume layout tool;
  fields <- P.views first;
  other = B.allocate evidence (B.recipe "other" "os" "cmd" []);
  pure (accept first)
}"#;
    checked(src);
    for forged in [
        "fields",
        "override fields { drv = other }",
        "{ drv = other, file = fields.file }",
        "P.assume layout (refStore fields.file)",
    ] {
        let bad = src.replace("accept first", &format!("accept ({forged})"));
        let program = naktam_db::compile(bad, vec!["tool".into()]).unwrap();
        assert!(verify(program).is_err(), "accepted {forged}");
    }
}
