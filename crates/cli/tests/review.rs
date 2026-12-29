mod abi;
mod offline;
use offline::{ROOT, read, run};
use serde_json::{Value, json};
use std::{fs, path::Path};

fn compare(a: &str, b: &str, pins: &str) -> Value {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("a.nk"), a).unwrap();
    fs::write(dir.join("b.nk"), b).unwrap();
    fs::write(dir.join("naktam.lock"), format!("# naktam.lock v3\n{pins}")).unwrap();
    read(dir, &["diff", "a.nk", "b.nk", "--json"])
}

#[test]
fn explicit_manifests_compose_without_shadowing_or_implicit_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.nk"),
        r#"!{ O = "Std/Object.nk", cc : O.ProducerRef = "cc",
        plan : O.StoreRef = "plan" }
        main = pure { cc, plan }"#,
    )
    .unwrap();
    let compiler = "cc=drv:/nix/store/compiler.drv\n";
    let plan = "plan=drv:/nix/store/select.drv.drv^out^dev\n";
    let write = |file: &str, pins: &str| {
        fs::write(dir.join(file), format!("# naktam.lock v3\n{pins}")).unwrap();
    };
    write("naktam.lock", &format!("{compiler}{plan}"));
    write("tools", compiler);
    write("selection", plan);
    write("other", "plan=store:/nix/store/other\n");
    write("empty", "");
    let graph = read(dir, &["graph"]);
    for (a, b) in [("tools", "selection"), ("selection", "tools")] {
        assert_eq!(read(dir, &["graph", "--inputs", a, "--inputs", b]), graph);
    }
    let diff = "diff . . --json --inputs tools --left-inputs selection --right-inputs other";
    let report = read(dir, &diff.split_whitespace().collect::<Vec<_>>());
    assert_eq!(report["exports"]["cc"]["status"], "unchanged");
    assert_eq!(report["inputs"]["plan"]["status"], "directly_changed");

    for (args, error) in [
        (
            "graph --inputs empty --inputs tools",
            "missing artifact input `plan`",
        ),
        (
            "check --inputs tools --inputs selection extra",
            "--inputs replaces",
        ),
        (
            "diff . . --inputs naktam.lock --right-inputs other",
            "duplicate input `plan`",
        ),
        (
            "add --inputs tools --inputs tools --manifest result.lock",
            "duplicate input `cc`",
        ),
    ] {
        let result = run(dir, &args.split_whitespace().collect::<Vec<_>>());
        assert!(
            !result.status.success() && result.stdout.is_empty(),
            "{result:?}"
        );
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(error),
            "{result:?}"
        );
    }
    assert!(!dir.join("result.lock").exists());
}

#[test]
fn staged_field_capture_is_independent_of_aliases_and_unused_inputs() {
    let src = r#"!{ Object = "Std/Object.nk", src : Object.StoreRef = "src", cc : Object.StoreRef = "cc", other : Object.StoreRef = "other" }
main = {
  text <- readText (refStore src);
  pure { default = cc, alias = cc }
}"#;
    let pins = "src=store:/nix/store/source\ncc=drv:/nix/store/compiler.drv^dev\nother=store:/nix/store/unused";
    for input in ["src", "cc"] {
        let inline = src.replace(
            "readText (refStore src)",
            &format!("readText (refStore {input})"),
        );
        let bound = inline
            .replace("= cc", "= bound")
            .replace("text <-", "bound = cc; text <-");
        let report = compare(&inline, &bound, pins);
        assert_eq!(
            report["deferred"]["generator"]["status"], "unchanged",
            "{report}"
        );
    }
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("main.nk"), src).unwrap();
    for (path, data) in [
        ("naktam.lock", pins.to_owned()),
        ("other.lock", pins.replace("unused", "changed")),
    ] {
        fs::write(dir.join(path), format!("# naktam.lock v3\n{data}")).unwrap();
    }
    let graph = read(dir, &["graph"]);
    assert_eq!(
        graph["generator"]["args"],
        json!([
            [{"Store":"src"}], [{"Named":{"drv":{"Input":"cc"},"name":"dev"}}]
        ])
    );
    let report = read(
        dir,
        &["diff", ".", ".", "--right-inputs", "other.lock", "--json"],
    );
    assert!(report["inputs"].get("other").is_some());
    assert_eq!(
        report["deferred"]["generator"]["status"], "unchanged",
        "{report}"
    );
    // A field mentioned in a runtime alternative is no longer unrelated.
    let branch = src.replace(
        "alias = cc",
        r#"alias = (\{ True => cc; False => other; }) (text == "A")"#,
    );
    fs::write(dir.join("main.nk"), branch).unwrap();
    let graph = read(dir, &["graph"]);
    let args = graph["generator"]["args"].as_array().unwrap();
    assert_eq!(args.len(), 3);
    assert!(args.contains(&json!([{"Store":"other"}])));
}

#[test]
fn staged_map_capture_distinguishes_literal_and_runtime_probes() {
    let src = r#"main = {
  name <- readText (output p.src "dev");
  pure { default = RESULT }
}"#;
    let keys = ["cc", "fallback", "other", "src"].map(String::from);
    let args = |program: &str| {
        let v = abi::verify_map(program, keys.to_vec()).unwrap();
        serde_json::to_value(naktam_eval::graph(&v).unwrap().generator.unwrap().args).unwrap()
    };
    let read_src = json!([{"Named":{"drv":{"Input":"src"},"name":"dev"}}]);
    let producer = |key: &str| json!([{"Producer":{"Input":key}}]);
    let cc = producer("cc");
    let fallback = producer("fallback");
    assert_eq!(
        args(&src.replace("RESULT", "p.cc, alias = p.cc")),
        json!([read_src, cc])
    );
    let probe = |key| src.replace("RESULT", &format!("foldMaybe p.fallback (d => d) p[{key}]"));
    assert_eq!(args(&probe(r#""cc""#)), json!([read_src, fallback, cc]));
    let missing = probe(r#""absent""#);
    assert_eq!(args(&missing), json!([read_src, fallback]));
    // A hit must capture the additional producer, unlike a literal miss.
    let mut extended = keys.to_vec();
    extended.push("absent".into());
    let v = abi::verify_map(&missing, extended).unwrap();
    let captured = naktam_eval::graph(&v).unwrap().generator.unwrap().args;
    assert_eq!(
        serde_json::to_value(captured).unwrap(),
        json!([read_src, fallback, producer("absent")])
    );
    let all = json!([read_src, cc, fallback, producer("other"), producer("src")]);
    assert_eq!(args(&probe("name")), all);
    assert_eq!(
        args(&src.replace("RESULT", "(override p { cc = p.other }).cc")),
        all
    );
    // Once the first read has demanded the patched map, use its actual
    // binding, not the same key from the original manifest.
    let ready = src
        .replace("name <-", "q = override p { cc = p.other }; name <-")
        .replace("p.src", "q.src");
    assert_eq!(
        args(&ready.replace("RESULT", "q.cc")),
        json!([read_src, producer("other")])
    );
    assert_eq!(
        args(&ready.replace("RESULT", r#"foldMaybe p.fallback (d => d) q["cc"]"#)),
        json!([read_src, fallback, producer("other")])
    );
}

#[test]
fn staged_selection_reuses_only_an_independently_captured_output() {
    let pins = "cc=drv:/nix/store/cc.drv\nother=drv:/nix/store/other.drv";
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("naktam.lock"), format!("# naktam.lock v3\n{pins}")).unwrap();
    let args = |program: &str| {
        fs::write(dir.join("main.nk"), program).unwrap();
        read(dir, &["graph"])["generator"]["args"].clone()
    };
    let src = r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc", other : Object.ProducerRef = "other" }
main = {
  key <- readText (output cc "dev");
  pure { default = RESULT }
}"#;
    let dev = json!([{"Named":{"drv":{"Input":"cc"},"name":"dev"}}]);
    let producer = |key: &str| json!([{"Producer":{"Input":key}}]);
    let inline = src.replace("RESULT", r#"output cc "dev""#);
    assert_eq!(args(&inline), json!([dev]));
    // The same selection can be suspended or already forced by the read.
    let alias = src
        .replace("RESULT", "headers")
        .replace("key <-", r#"headers = output cc "dev"; key <-"#);
    for bound in [
        alias.clone(),
        alias.replace(r#"(output cc "dev")"#, "headers"),
    ] {
        let report = compare(&inline, &bound, pins);
        assert_eq!(
            report["deferred"]["generator"]["status"], "unchanged",
            "{report}"
        );
    }
    // A later sibling can supply the selection too, independent of the
    // order in which the two branches are compiled.
    let both = r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc", other : Object.ProducerRef = "other" }
main = {
  left = { _ <- readText (output other "out"); pure (output cc "dev") };
  pair <- independent left (readText (output cc "dev"));
  pure { default = pair.first }
}"#;
    assert_eq!(args(both), json!([[{"Output":{"Input":"other"}}], dev]));
    // Keep the producer, not a mandatory selection, for every unknown case.
    for expr in [
        r#"output cc "out""#,
        "output cc key",
        "cc",
        r#"(\{ True => output cc "dev"; False => output cc "absent"; }) (key == "ok")"#,
    ] {
        assert_eq!(
            args(&src.replace("RESULT", expr)),
            json!([dev, producer("cc")])
        );
    }
    assert_eq!(
        args(&src.replace("RESULT", r#"output other "dev""#)),
        json!([dev, producer("other")])
    );
}

#[test]
fn staged_record_indices_are_not_dependencies_but_labels_and_values_are() {
    let pins = "cc=drv:/nix/store/cc.drv\nother=drv:/nix/store/other.drv";
    let indexed = r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc", other : Object.ProducerRef = "other" }
Artifact : Object.ProducerRef -> Type
Artifact = d => Object.Store
main = {
  dev : Artifact other = output cc "dev";
  _ <- readText dev;
  pure { default = dev }
}"#;
    let plain = indexed.replace("dev : Artifact other", "dev : Object.Store");
    let diff = |right: &str| compare(&plain, right, pins)["deferred"]["generator"].clone();
    let same = diff(indexed);
    assert_eq!(same["status"], "unchanged", "{same}");
    let renamed = diff(&indexed.replace("default = dev", "headers = dev"));
    assert_eq!(renamed["difference"]["field"], "native.code", "{renamed}");
    let redirected = diff(&indexed.replace("default = dev", r#"default = output other "dev""#));
    assert_eq!(redirected["status"], "directly_changed", "{redirected}");
}

#[test]
fn staged_calls_drop_only_verified_erased_arguments() {
    let pins = "cc=drv:/nix/store/cc.drv\nother=drv:/nix/store/other.drv";
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    fs::write(dir.join("naktam.lock"), format!("# naktam.lock v3\n{pins}")).unwrap();
    let args = |program: &str| {
        fs::write(dir.join("main.nk"), program).unwrap();
        read(dir, &["graph"])["generator"]["args"].clone()
    };
    let src = r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc", other : Object.ProducerRef = "other" }
same : (d : Object.ProducerRef) -> d === d
same = d => Refl
Artifact : Object.ProducerRef -> Type
Artifact = d => Object.Store
select : @{d : Object.ProducerRef} -> Object.Store -> Object.Store
select = ignored => output d "dev"
main = {
  alias = other;
  dev = output cc "dev";
  _ <- readText dev;
  RESULT
}"#;
    let dev = json!([{"Named":{"drv":{"Input":"cc"},"name":"dev"}}]);
    for result in [
        "pure { default = transport (d => Object.Store) (same alias) dev }",
        "move = transport (d => Object.Store) (same alias); pure { default = move dev }",
        "pair <- independent @{Artifact alias} @{Object.Store} (pure dev) (pure dev); pure { default = pair.first }",
    ] {
        let program = src.replace("RESULT", result);
        assert_eq!(args(&program), json!([dev]), "{result}");
        // An inline projection still has to prove membership, but neither
        // naming the producer nor changing the erased index adds an edge.
        let inline = src
            .replace("  alias = other;\n", "")
            .replace("RESULT", &result.replace("alias", "other"));
        for variant in [inline, program.replace("alias = other", "alias = cc")] {
            let report = compare(&program, &variant, pins);
            assert_eq!(
                report["deferred"]["generator"]["status"], "unchanged",
                "{report}"
            );
        }
    }
    assert_eq!(
        args(&src.replace("RESULT", "pure { default = select @{other} dev }")),
        json!([dev, [{"Producer":{"Input":"other"}}]])
    );
}

#[test]
fn wide_staged_rows_preserve_the_demanded_fields_or_the_whole_row() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut pins = String::from("# naktam.lock v3\n");
    for key in 'a'..='l' {
        pins.push_str(&format!("{key}=store:/nix/store/{key}\n"));
    }
    fs::write(dir.join("naktam.lock"), pins).unwrap();
    // The first read may leave the input row entirely suspended. The local
    // product is also lazy, with fields on both sides of the input fork.
    let graph = |start: &str, result: &str| {
        let src = r#"!{ Object = "Std/Object.nk", a : Object.StoreRef = "a", b : Object.StoreRef = "b", c : Object.StoreRef = "c", d : Object.StoreRef = "d", e : Object.StoreRef = "e", f : Object.StoreRef = "f", g : Object.StoreRef = "g", h : Object.StoreRef = "h", i : Object.StoreRef = "i", j : Object.StoreRef = "j", k : Object.StoreRef = "k", l : Object.StoreRef = "l" }
main = {
  r = { left = b, right = k, unused = d };
  START
  pure RESULT
}"#
        .replace("START", start)
        .replace("RESULT", result);
        fs::write(dir.join("main.nk"), src).unwrap();
        read(dir, &["graph"])["generator"]["args"].clone()
    };
    let suspended = r#"start <- store (pure "start"); _ <- load start;"#;
    let pair = "{ default = r.left, second = r.right }";
    assert_eq!(
        graph(suspended, pair),
        json!([
            [{"Output":{"Node":0}}], [{"Store":"b"}], [{"Store":"k"}]
        ])
    );
    // Reading a first memoizes a shared payload on the left. The remaining
    // projections must work for both that value and the pending right side.
    assert_eq!(
        graph("_ <- readText (refStore a);", pair),
        json!([[{"Store":"a"}], [{"Store":"b"}], [{"Store":"k"}]])
    );
    let all = graph(suspended, "{ a, b, c, d, e, f, g, h, i, j, k, l }");
    assert_eq!(all.as_array().unwrap().len(), 13);
    for key in 'a'..='l' {
        assert!(all.as_array().unwrap().contains(&json!([{"Store":key}])));
    }
}

#[test]
fn changing_a_member_path_changes_the_frontier_without_a_new_store() {
    let src = include_str!("../../../tests/build/member.nk");
    let report = compare(
        src,
        &src.replace("data.bin", "other.bin"),
        "tree=drv:/nix/store/tool.drv^dev",
    );
    assert_eq!(report["inputs"], json!({}));
    assert_eq!(
        report["deferred"]["frontier"]["difference"],
        json!({"field":"member.path", "before":"include/data.bin", "after":"include/other.bin"})
    );
}

#[test]
fn catalog_distinguishes_redirecting_one_edge_from_rebuilding_a_shared_producer() {
    let report = |file| read(Path::new(ROOT), &["diff", "pkgs", file, "--json"]);
    let local = report("pkgs/local.nk");
    let shared = report("pkgs/shared.nk");
    assert_eq!(local["exports"].as_object().unwrap().len(), 17);
    assert_eq!(shared["exports"].as_object().unwrap().len(), 16);
    for (key, change) in local["exports"].as_object().unwrap() {
        assert_eq!(
            change["status"],
            match key.as_str() {
                "libpng" => "directly_changed",
                "zlib-custom" => "added",
                _ => "unchanged",
            },
            "{key}: {change}"
        );
    }
    let redirect = &local["exports"]["libpng"]["difference"];
    assert_eq!(redirect["before"], "zlib");
    assert_eq!(redirect["after"], "zlib-custom");
    for (key, change) in shared["exports"].as_object().unwrap() {
        assert_eq!(
            change["status"],
            match key.as_str() {
                "zlib" => "directly_changed",
                "libpng" | "libdeflate" => {
                    assert_eq!(change["path"], json!(["zlib"]));
                    "transitively_affected"
                }
                _ => "unchanged",
            },
            "{key}: {change}"
        );
    }
    let flags = &shared["exports"]["zlib"]["difference"];
    assert_eq!(flags["before"], "\"-O3\"");
    assert_eq!(flags["after"], "\"-O2\"");
}

#[test]
fn relocated_libraries_renamed_locals_and_reordered_allocations_are_not_changes() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.nk"),
        "!{ L = \"Recipes/Plan.nk\" }\nmain = pure L.plan",
    )
    .unwrap();
    let a = r#"a = B.allocate evidence { name = "one", system = "x", builder = "cmd", args = [] }"#;
    let b = a
        .replace("a = B.allocate evidence", "b = B.allocate evidence")
        .replace("one", "two");
    for (name, src) in [
        (
            "left",
            format!("plan = {{ {a}; {b}; {{ first = a, second = b }} }}"),
        ),
        (
            "right",
            format!(
                "unused = 42\nplan = {{\n {b}; {}; {{ second = b, first = renamed }} }}",
                a.replace("a = B.allocate evidence", "renamed = B.allocate evidence")
            ),
        ),
    ] {
        fs::create_dir(dir.join(name)).unwrap();
        fs::write(
            dir.join(name).join("Plan.nk"),
            format!("!{{ B = \"Std/Build.nk\" }}\n{src}\n{{ plan }}"),
        )
        .unwrap();
    }
    let result = read(
        dir,
        &[
            "diff",
            ".",
            "main.nk",
            "--left-library",
            "Recipes=left",
            "--right-library",
            "Recipes=right",
            "--json",
        ],
    );
    assert_eq!(
        result,
        json!({"inputs":{}, "exports":{"first":{"status":"unchanged"},"second":{"status":"unchanged"}}, "sharing":[]})
    );
}

#[test]
fn binding_changes_propagate_only_through_typed_edges() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("main.nk"),
        r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool", headers : Object.StoreRef = "headers", data : Object.StoreRef = "data", unused : Object.ProducerRef = "unused" }
main = pure {
      app = B.allocate evidence { name = "app", system = "x", builder = tool.out, args = [] },
      literal = B.allocate evidence { name = "data", system = "x", builder = "cmd", args = ["/nix/store/a"] },
      headers = headers, data = data
    }"#,
    )
    .unwrap();
    for (name, v) in [("naktam.lock", "a"), ("new.lock", "b")] {
        fs::write(dir.join(name),format!("# naktam.lock v3\ntool=drv:/nix/store/{v}.drv\nunused=drv:/nix/store/{v}.drv\nheaders=drv:/nix/store/root.drv^out^{v}^dev\ndata=store:/nix/store/{v}\n")).unwrap();
    }
    let result = read(
        dir,
        &["diff", ".", ".", "--right-inputs", "new.lock", "--json"],
    );
    assert_eq!(result["inputs"].as_object().unwrap().len(), 4);
    let exports = &result["exports"];
    assert_eq!(exports["app"]["status"], "transitively_affected");
    assert_eq!(exports["headers"]["status"], "directly_changed");
    assert_eq!(exports["data"]["status"], "directly_changed");
    assert_eq!(exports["literal"]["status"], "unchanged");
    let output = run(dir, &["diff", ".", ".", "--left-inputs", "new.lock"]);
    assert!(String::from_utf8_lossy(&output.stdout).contains("app: transitively affected"));
}

#[test]
fn typed_selections_ordered_argv_and_environment_matter() {
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", tool : Object.ProducerRef = "tool", src : Object.StoreRef = "src" }
main = pure {
      app = B.allocate evidence { name = "box", system = "x", builder = "cmd", args = [(output tool "dev").path] },
      order = B.allocate evidence { name = "box", system = "x", builder = "cmd", args = ["a", "b"] },
      env = B.allocate evidence { name = "box", system = "x", builder = "cmd", args = [], env = { TOOL = (refStore src).path } },
      default = tool, old = src
    }"#;
    let changed = src
        .replace("\"dev\"", "\"out\"")
        .replace("\"a\", \"b\"", "\"b\", \"a\"")
        .replace("(refStore src).path", "\"/nix/store/source\"")
        .replace("default = tool, old", "default = output tool \"out\", new");
    let result = compare(
        src,
        &changed,
        "tool=drv:/nix/store/tool.drv\nsrc=store:/nix/store/source",
    );
    let e = &result["exports"];
    assert_eq!(e["app"]["difference"]["before"], "Drv^dev");
    assert_eq!(e["order"]["difference"]["field"], "args[0]");
    assert_eq!(e["env"]["difference"]["before"], "Store");
    assert_eq!(e["default"]["difference"]["before"], "Drv");
    assert_eq!(e["new"]["status"], "added");
    assert_eq!(e["old"]["status"], "removed");
}

#[test]
fn identical_producers_can_still_have_different_sharing() {
    let src =
        r#"main = { a <- store (pure "same"); pure { first = refStore a, second = refStore a } }"#;
    let changed = src
        .replace("; pure {", "; b <- store (pure \"same\"); pure {")
        .replace("second = refStore a", "second = refStore b");
    let result = compare(src, &changed, "");
    assert_eq!(result["sharing"][0]["after"], "separate");
    let both = changed.replace("same", "edited");
    assert_eq!(compare(src, &both, "")["sharing"][0]["after"], "separate");
    assert_eq!(compare(&both, src, "")["sharing"][0]["before"], "separate");
}

#[test]
fn executable_contents_omitted_by_graph_are_observable() {
    let text = r#"main = { x <- store (pure "red"); pure { default = refStore x } }"#;
    let bytes = r#"main = { x <- persistBytes (pure [1]); pure { default = x } }"#;
    let published = include_str!("../../../examples/native.nk");
    for (src, from, to, field) in [
        (text, "red", "blue", "image"),
        (bytes, "[1]", "[2]", "native.code"),
        (published, "Hello", "Hallo", "published.image"),
    ] {
        let result = compare(src, &src.replace(from, to), "");
        assert_eq!(
            result["exports"]["default"]["difference"]["field"], field,
            "{result}"
        );
    }
}

#[test]
fn compare_generator_worker_and_frontier_without_predicting_exports() {
    let pins = "src=store:/nix/store/missing";
    let src = r#"!{ Object = "Std/Object.nk", src : Object.StoreRef = "src" }
main = { label <- readText (refStore src); x <- store (pure "red${label}"); pure { default = refStore x } }"#;
    let change = compare(src, &src.replace("red", "blue"), pins);
    assert_eq!(
        change["deferred"]["generator"]["difference"]["field"],
        "native.code"
    );
    assert_eq!(change["deferred"]["frontier"]["status"], "unchanged");
    assert_eq!(change["deferred"]["exports"], "unresolved");
    let same = compare(
        src,
        &src.replace("label", "color")
            .replace("main =", "unused = 3\nmain ="),
        pins,
    );
    assert_eq!(same["deferred"]["generator"]["status"], "unchanged");
    assert_eq!(same["deferred"]["exports"], "unresolved");
    let mixed = compare(
        "!{ Object = \"Std/Object.nk\", src : Object.StoreRef = \"src\" } main = pure { known = src }",
        src,
        pins,
    );
    assert_eq!(mixed["exports"]["known"]["status"], "unresolved");
    let worker = r#"!{ Object = "Std/Object.nk", src : Object.StoreRef = "src", P = "Std/Persist.nk" }
job : List Text -> List Object.Store -> Build Nat
job = texts => stores => pure 12
main = {
  label <- readText (refStore src);
  r <- P.persist (P.worker job [label] []);
  pure { default = refStore r }
}"#;
    let changed = compare(worker, &worker.replace("pure 12", "pure 13"), pins);
    assert_eq!(
        changed["deferred"]["generator"]["difference"]["field"],
        "native.code"
    );
}

#[test]
fn a_preselected_input_is_the_same_edge_as_selecting_its_producer() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    for (side, pin, expr) in [
        ("left", "", "output tool \"dev\""),
        ("right", "^dev", "tool"),
    ] {
        let project = dir.join(side);
        fs::create_dir(&project).unwrap();
        fs::write(
            project.join("main.nk"),
            format!(
                r#"!{{ Object = "Std/Object.nk", tool : {} = "tool" }} main = pure {{ default = {expr} }}"#,
                if pin.is_empty() { "Object.ProducerRef" } else { "Object.StoreRef" }
            ),
        )
        .unwrap();
        fs::write(
            project.join("naktam.lock"),
            format!("# naktam.lock v2\ntool=drv:/nix/store/tool.drv{pin}\n"),
        )
        .unwrap();
    }
    let diff = read(dir, &["diff", "left", "right", "--json"]);
    assert_eq!(diff["inputs"]["tool"]["status"], "directly_changed");
    assert_eq!(diff["exports"]["default"]["status"], "unchanged");
    fs::write(dir.join("right/main.nk"), "main : Nat\nmain = True").unwrap();
    let output = run(dir, &["diff", "left", "right", "--json"]);
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success() && output.stdout.is_empty());
    assert!(
        error.contains("right project") && error.contains("Type mismatch"),
        "{error}"
    );
}

#[test]
fn frontier_read_kind_and_fixed_output_identities_matter() {
    let src = "!{ Object = \"Std/Object.nk\", src : Object.StoreRef = \"src\" } main = { x <- readText (refStore src); pure { default = src } }";
    let result = compare(
        src,
        &src.replace("readText", "readBytes"),
        "src=store:/nix/store/missing",
    );
    assert_eq!(result["deferred"]["frontier"]["status"], "directly_changed");
    assert_eq!(result["deferred"]["exports"], "unresolved");
    let src = r#"!{ B = "Std/Build.nk" }
main = pure { default = B.allocate evidence { name = "source", system = "x", builder = "cmd", args = [], sha256 = "sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=" } }"#;
    let result = compare(src, &src.replace("sha256-A", "sha256-B"), "");
    assert_eq!(
        result["exports"]["default"]["difference"]["field"],
        "sha256"
    );
}

#[test]
fn node_indices_are_not_producer_identities_even_with_identical_names() {
    let red = r#"r <- store (pure "red");"#;
    let blue = r#"b <- store (pure "blue");"#;
    let project = |first, second| {
        format!("main = {{ {first} {second} pure {{ red = refStore r, blue = refStore b }} }}")
    };
    let a = project(red, blue);
    let b = project(blue, red);
    let result = compare(&a, &b, "");
    assert_eq!(
        result["exports"],
        json!({"red":{"status":"unchanged"},"blue":{"status":"unchanged"}})
    );
    assert_eq!(result["sharing"], json!([]));
    let swapped = compare(&a, &b.replace("red = refStore r", "red = refStore b"), "");
    assert_eq!(swapped["exports"]["red"]["status"], "directly_changed");
    assert_eq!(swapped["exports"]["blue"]["status"], "unchanged");
}

#[test]
fn why_follows_the_actual_catalog_variant_not_its_display_name() {
    let why = |entry, from, to| read(Path::new(ROOT), &["why", entry, from, to, "--json"]);
    for (entry, from, to) in [
        ("pkgs/local.nk", "libpng", "zlib-custom"),
        ("pkgs/local.nk", "libdeflate", "zlib"),
        ("pkgs/shared.nk", "libpng", "zlib"),
    ] {
        let report = why(entry, from, to);
        assert_eq!(report["status"], "direct");
        let step = &report["paths"][0][0];
        assert_eq!(step["dependency"], to);
        let first = &step["uses"][0];
        assert_eq!(first["operation"], "run gcc");
        assert_eq!(first["context"], "-I<ref>/include");
        assert_eq!(first["reference"], "Drv^out");
        assert!(first["field"].as_str().unwrap().starts_with("workspace["));
    }
    assert_eq!(why("pkgs/local.nk", "libpng", "zlib")["status"], "no_path");
}

#[test]
fn why_finds_shortest_or_all_paths_and_groups_repeated_uses() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(dir.join("main.nk"),r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", cc : Object.ProducerRef = "cc", data : Object.StoreRef = "data" }
main = {
      lib = B.allocate evidence { name = "library", system = "x", builder = cc.out, args = [], outputs = ["dev", "out"] };
      a = B.allocate evidence { name = "same", system = "x", builder = "cmd", args = [lib.out] };
      b = B.allocate evidence { name = "same", system = "x", builder = "cmd", args = [(output lib "dev").path] };
      app = B.allocate evidence { name = "app", system = "x", builder = a.out, args = [b.out, b.out], env = { LIB = lib.out } };
      pure { app, a, b, lib, alias = lib, headers = output lib "dev", data = data }
    }"#).unwrap();
    fs::write(
        dir.join("naktam.lock"),
        "# naktam.lock v2\ncc=drv:/nix/store/cc.drv\ndata=store:/nix/store/data\n",
    )
    .unwrap();
    let why = |from, to| read(dir, &["why", ".", from, to, "--json"]);
    let shortest = why("app", "lib");
    assert_eq!(shortest["status"], "direct");
    assert_eq!(
        shortest["paths"],
        json!([[{"dependency":"lib","uses":[{"field":"env[\"LIB\"]","reference":"Drv^out"}]}]])
    );
    let all = read(dir, &["why", "main.nk", "app", "lib", "--all", "--json"]);
    let paths = all["paths"].as_array().unwrap();
    assert_eq!(paths.len(), 3);
    assert_eq!(paths[0], shortest["paths"][0]);
    assert_eq!(paths[1][0]["dependency"], "a");
    assert_eq!(paths[1][0]["uses"][0]["field"], "builder");
    assert_eq!(paths[2][0]["dependency"], "b");
    assert_eq!(paths[2][0]["uses"].as_array().unwrap().len(), 2);
    assert_eq!(paths[2][1]["uses"][0]["reference"], "Drv^dev");
    let headers = why("app", "headers");
    let dependents = |key| read(dir, &["why", ".", "--dependents", key, "--json"]);
    assert_eq!(
        dependents("headers")["exports"],
        json!({"b":"direct", "app":"transitive"})
    );
    assert_eq!(
        dependents("lib")["exports"],
        json!({"a":"direct", "b":"direct", "app":"direct", "headers":"direct"})
    );
    assert_eq!(dependents("input:cc")["exports"]["app"], "transitive");
    assert_eq!(
        dependents("input:data")["exports"],
        json!({"data":"direct"})
    );
    assert_eq!(headers["status"], "transitive");
    assert_eq!(headers["paths"][0][0]["dependency"], "b");
    assert_eq!(headers["paths"][0][1]["dependency"], "headers");
    assert_eq!(why("a", "headers")["status"], "no_path");
    assert_eq!(why("headers", "lib")["status"], "direct");
    assert_eq!(why("lib", "alias")["status"], "same_object");
    assert_eq!(
        why("data", "input:data")["paths"][0][0]["uses"][0]["reference"],
        "Store"
    );
    assert_eq!(why("app", "input:cc")["status"], "transitive");
    assert_eq!(why("app", "node:0")["status"], "direct");
    let output = run(dir, &["why", ".", "app", "missing", "--json"]);
    assert!(!output.status.success() && output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains("unknown dependency"));
}

#[test]
fn why_keeps_discovery_separate_and_does_not_infer_edges_from_text() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("pins"),
        "# naktam.lock v3\nsrc=store:/nix/store/missing\n",
    )
    .unwrap();
    fs::create_dir(dir.join("recipes")).unwrap();
    fs::write(
        dir.join("recipes/Job.nk"),
        r#"!{ Object = "Std/Object.nk" }
job = (source : Object.Store) => {
      label <- readText source;
      x <- store (pure "red${label}");
      pure { default = refStore x }
    }
{ job }"#,
    )
    .unwrap();
    fs::write(
        dir.join("main.nk"),
        "!{ Object = \"Std/Object.nk\", R = \"Recipes/Job.nk\", src : Object.StoreRef = \"src\" }\nmain = R.job (refStore src)",
    )
    .unwrap();
    let args = [
        "why",
        ".",
        "default",
        "input:src",
        "--library",
        "Recipes=recipes",
        "--inputs",
        "pins",
        "--json",
    ];
    let report = read(dir, &args);
    let reverse = read(
        dir,
        &[
            "why",
            ".",
            "--dependents",
            "input:src",
            "--library",
            "Recipes=recipes",
            "--inputs",
            "pins",
            "--json",
        ],
    );
    assert_eq!(
        reverse,
        json!({"dependency":"input:src", "unresolved":true, "exports":{}})
    );
    assert_eq!(report["status"], "unresolved");
    assert_eq!(report["paths"], json!([]));
    let uses = report["generator_paths"][0][0]["uses"].as_array().unwrap();
    assert!(uses.iter().any(|u| u["field"] == "readText"));
    assert!(uses.iter().any(|u| u["field"] == "native.captures[0]"));
    fs::write(dir.join("main.nk"),r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", src : Object.StoreRef = "src" }
main = pure { default = B.allocate evidence {name = "literal", system = "x", builder = "cmd", args = ["/nix/store/missing"]} }"#).unwrap();
    assert_eq!(read(dir, &args)["status"], "no_path");
}

#[test]
fn a_selected_alias_only_explains_its_own_output() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("naktam.lock"),
        "# naktam.lock v2\ncc=drv:/nix/store/cc.drv\n",
    )
    .unwrap();
    fs::write(dir.join("main.nk"), r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", cc : Object.ProducerRef = "cc" }
main = {
      lib = B.allocate evidence { name = "library", system = "x", builder = cc.out, args = [], outputs = ["dev", "out"] };
      dev = output lib "dev";
      pure { headers = dev,
        build = B.allocate evidence { name = "build", system = "x", builder = "cmd", args = [dev.path] },
        run = B.allocate evidence { name = "run", system = "x", builder = "cmd", args = [lib.out] },
        both = B.allocate evidence { name = "both", system = "x", builder = "cmd", args = [dev.path, lib.out] } }
    }"#).unwrap();
    let via = |from| {
        let report = read(dir, &["why", ".", from, "input:cc", "--json"]);
        assert_eq!(report["status"], "transitive");
        report["paths"][0][0]["dependency"]
            .as_str()
            .unwrap()
            .to_owned()
    };
    assert_eq!(via("build"), "headers");
    let producer = via("run");
    assert!(producer.ends_with(" library"));
    assert_eq!(via("both"), producer);
}

#[test]
fn all_reports_both_flags_even_when_the_summary_is_identical() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let src = r#"!{ B = "Std/Build.nk" }
main = {
      z = B.allocate evidence { name = "zlib", system = "x", builder = "gcc", args = ["-O3", "-static-libgcc"] };
      pure { default = B.allocate evidence { name = "png", system = "x", builder = "gcc", args = [z.out] } }
    }"#;
    let one = src.replace("-O3", "-O2");
    fs::write(dir.join("base.nk"), src).unwrap();
    fs::write(dir.join("one.nk"), &one).unwrap();
    fs::write(
        dir.join("two.nk"),
        one.replace("-static-libgcc", "-shared-libgcc"),
    )
    .unwrap();
    let summary = |file| read(dir, &["diff", "base.nk", file, "--json"]);
    let first = summary("one.nk");
    assert_eq!(first, summary("two.nk"));
    assert!(first.get("details").is_none());
    let report = read(dir, &["diff", "base.nk", "two.nk", "--all", "--json"]);
    assert_eq!(report["exports"], first["exports"]);
    let edits = &report["details"]["producers"][1]["changes"];
    assert_eq!(edits.as_array().unwrap().len(), 2);
    assert_eq!(edits[0]["field"], "args[0]");
    assert_eq!(edits[0]["after"], json!({"literal":"-O2"}));
    assert_eq!(edits[1]["field"], "args[1]");
    assert_eq!(edits[1]["after"], json!({"literal":"-shared-libgcc"}));
    let text = run(dir, &["diff", "base.nk", "two.nk", "--all"]);
    let text = String::from_utf8(text.stdout).unwrap();
    assert!(text.contains("\"-O3\" → \"-O2\""), "{text}");
    assert!(
        text.contains("\"-static-libgcc\" → \"-shared-libgcc\""),
        "{text}"
    );
}

#[test]
fn all_follows_multiple_changed_branches_once_and_keeps_local_edits() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let src = r#"!{ B = "Std/Build.nk" }
main = {
      base = B.allocate evidence { name = "shared", system = "x", builder = "cmd", args = ["base1"] };
      a = B.allocate evidence { name = "same", system = "x", builder = "cmd", args = [base.out, "a1"] };
      b = B.allocate evidence { name = "same", system = "x", builder = "cmd", args = [base.out, "b1"] };
      top = B.allocate evidence { name = "top", system = "x", builder = "cmd", args = [a.out, b.out, a.out, "last"] };
      pure { default = top, alias = top }
    }"#;
    fs::write(dir.join("a.nk"), src).unwrap();
    fs::write(
        dir.join("b.nk"),
        src.replace("base1", "base2")
            .replace("a1", "a2")
            .replace("b1", "b2")
            .replace(
                "\"cmd\", args = [a.out",
                "\"new\", env = { ADDED = \"value\" }, args = [a.out",
            )
            .replace(", \"last\"", ""),
    )
    .unwrap();
    let result = read(dir, &["diff", "a.nk", "b.nk", "--all", "--json"]);
    let d = &result["details"];
    let producers = d["producers"].as_array().unwrap();
    assert_eq!(producers.len(), 4, "{d}");
    assert_eq!(d["exports"]["default"], d["exports"]["alias"]);
    let top = producers[0]["changes"].as_array().unwrap();
    let at = |field: &str| top.iter().find(|e| e["field"] == field).unwrap();
    assert_eq!(at("builder")["after"]["literal"], "new");
    assert!(at("env[\"ADDED\"]")["before"].is_null());
    assert!(at("args[3]")["after"].is_null());
    assert_eq!(at("args[0]")["cause"], at("args[2]")["cause"]);
    for (i, expected) in [(1, "a2"), (2, "b2")] {
        assert_eq!(producers[i]["changes"][0]["cause"], 3);
        assert_eq!(producers[i]["changes"][1]["after"]["literal"], expected);
    }
    assert_eq!(producers[3]["changes"][0]["after"]["literal"], "base2");
}

#[test]
fn all_keeps_selector_and_occurrence_changes_beside_a_sharing_split() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let src = r#"!{ B = "Std/Build.nk" }
main = {
      a = B.allocate evidence { name = "pair", system = "x", builder = "cmd", args = [], outputs = ["dev", "out"] };
      b = a;
      dev = output a "dev";
      pure { default = B.allocate evidence { name = "app", system = "x", builder = "cmd", args = [a.out, b.out, "pre${a.out}post"] } }
    }"#;
    let modified = src.replace("b = a;", "b = B.allocate evidence { name = \"pair\", system = \"x\", builder = \"cmd\", args = [], outputs = [\"dev\", \"out\"] };")
        .replace("pre${a.out}post", "start${dev}end");
    fs::write(dir.join("a.nk"), src).unwrap();
    fs::write(dir.join("b.nk"), modified).unwrap();
    let result = read(dir, &["diff", "a.nk", "b.nk", "--all", "--json"]);
    assert_eq!(result["sharing"][0]["after"], "separate", "{result}");
    let changes = &result["details"]["producers"][0]["changes"];
    assert_eq!(changes.as_array().unwrap().len(), 3);
    assert_eq!(changes[1]["occurrence"], 1);
    assert_eq!(changes[1]["after"]["reference"]["kind"], "Drv^dev");
    assert!(changes[1].get("cause").is_none());
    assert_eq!(changes[2]["after"]["literal"], "end");
}

#[test]
fn all_never_turns_deferred_exports_into_known_additions_or_removals() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    fs::write(
        dir.join("naktam.lock"),
        "# naktam.lock v3\nsrc=store:/nix/store/missing\n",
    )
    .unwrap();
    let src = "!{ Object = \"Std/Object.nk\", src : Object.StoreRef = \"src\" } main = { x <- readText (refStore src); pure { default = src } }";
    fs::write(dir.join("a.nk"), src).unwrap();
    fs::write(dir.join("b.nk"), src.replace("readText", "readBytes")).unwrap();
    fs::write(
        dir.join("static.nk"),
        "!{ Object = \"Std/Object.nk\", src : Object.StoreRef = \"src\" } main = pure { known = src }",
    )
    .unwrap();
    for file in ["b.nk", "static.nk"] {
        let report = read(dir, &["diff", "a.nk", file, "--all", "--json"]);
        assert_eq!(report["deferred"]["exports"], "unresolved");
        assert_eq!(report["details"]["exports"], json!({}));
        for key in ["frontier", "generator"] {
            assert!(
                !report["details"][key].as_array().unwrap().is_empty(),
                "{report}"
            );
        }
    }
}

#[test]
fn all_expands_new_recipes_but_not_an_extra_alias_or_a_reordered_graph() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let src = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk", cc : Object.ProducerRef = "cc" }
main = {
      lib = B.allocate evidence { name = "lib", system = "x", builder = cc.out, args = [] };
      pure { lib }
    }"#;
    let added = src.replace("{ lib }", r#"{ lib, alias = lib, new = B.allocate evidence { name = "app", system = "x", builder = cc.out, args = [lib.out] } }"#);
    fs::write(dir.join("a.nk"), src).unwrap();
    fs::write(dir.join("b.nk"), added).unwrap();
    fs::write(
        dir.join("naktam.lock"),
        "# naktam.lock v3\ncc=drv:/nix/store/cc.drv\n",
    )
    .unwrap();
    for (a, b, side) in [("a.nk", "b.nk", "after"), ("b.nk", "a.nk", "before")] {
        let report = read(dir, &["diff", a, b, "--all", "--json"]);
        let d = &report["details"];
        assert!(d["exports"]["alias"][0].get("cause").is_none());
        assert_eq!(d["producers"].as_array().unwrap().len(), 1, "{d}");
        let p = &d["producers"][0];
        assert_eq!(p[side]["name"], "app");
        assert!(
            p["changes"]
                .as_array()
                .unwrap()
                .iter()
                .any(|e| e[side]["reference"]["input"] == "cc")
        );
    }
    let matrix = Path::new(ROOT).join("tests/composition");
    let report = read(
        &matrix,
        &[
            "diff",
            "dev.nk",
            "reordered.nk",
            "--inputs",
            "../../pkgs/naktam.lock",
            "--all",
            "--json",
        ],
    );
    assert_eq!(
        report["details"],
        json!({"exports":{},"frontier":[],"generator":[],"producers":[]})
    );
}

#[test]
fn sharing_paths_preserve_interpolated_part_positions() {
    let src = r#"!{ B = "Std/Build.nk" }
main = {
      leaf = text => B.allocate evidence { name = "pair", system = "x", builder = text, args = [] };
      a = leaf "cmd";
      b = a;
      pure { default = B.allocate evidence { name = "client", system = "x", builder = "cmd", args = ["prefix${a.out}:${b.out}"] } }
    }"#;
    let result = compare(src, &src.replace("b = a;", "b = leaf \"cmd\";"), "");
    assert_eq!(
        result["sharing"],
        json!([{
            "field": "default.export.args[0][part 3]",
            "before": "shared with default.export.args[0][part 1]",
            "after": "separate",
        }])
    );
}

#[test]
fn competing_project_errors_always_report_left_first() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(d.join("left.nk"), "main : Nat\nmain = False").unwrap();
    let args = ["diff", "left.nk", "missing.nk", "--json"];
    let out = run(d, &args);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("left project: left.nk"));
    assert_eq!(run(d, &args).stderr, out.stderr);
    fs::write(d.join("left.nk"), "main = pure {}").unwrap();
    let out = run(d, &args);
    assert!(String::from_utf8_lossy(&out.stderr).contains("right project: missing.nk"));
}
