//! Explanations inspect checked dictionary searches, never an evaluated graph.
mod offline;
use offline::{read, run};
use serde_json::json;
use std::fs;

#[test]
fn nested_list_example_and_flag_errors() {
    let d = std::path::Path::new(offline::ROOT);
    let entry = "examples/monads/Equal.nk";
    let report = read(d, &["explain", entry, "--json"]);
    let lists = report["resolutions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|r| r["goal"] == "Equal (List (List Nat))")
        .unwrap();
    assert_eq!(lists["provider"], "listEqual");
    let inner = &lists["prerequisites"][0];
    assert_eq!(inner["provider"], "listEqual");
    assert_eq!(inner["prerequisites"][0]["provider"], "natEqual");
    for flag in ["--json", "--all"] {
        let err = run(d, &["explain", flag, entry, flag]);
        assert!(!err.status.success() && err.stdout.is_empty());
        assert!(String::from_utf8_lossy(&err.stderr).contains(&format!("duplicate {flag}")));
    }
}

const LIB: &str = r#"Input = { value : Nat }
Policy = { value : Nat }
Missing = { value : Nat }
blocked : ?{Input} -> ?{Missing} -> Policy
blocked = { value = 0 }
policy : ?{i : Input} -> Policy
policy = { value = i.value }
ask : ?{p : Policy} -> Nat
ask = p.value
fallback : Input
fallback = { value = 1 }
inside = ask
{ Input, ask, policy, blocked, fallback }"#;

#[test]
fn winning_prerequisites_are_scoped_located_and_relocatable() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(d.join("Lib.nk"), LIB).unwrap();
    fs::write(
        d.join("main.nk"),
        r#"!{ L = "Lib.nk" }
main = {
  before = L.ask;
  here : L.Input = { value = 2 };
  [before, L.ask, L.ask ?{L.policy ?{L.fallback}}]
}"#,
    )
    .unwrap();
    let report = read(d, &["explain", "--json"]);
    let roots = report["resolutions"].as_array().unwrap();
    // An explicit dictionary isn't an automatic search, nor is a child
    // that succeeded while searching a subsequently rejected candidate.
    assert_eq!(roots.len(), 2, "{report}");
    for root in roots {
        assert_eq!(root["goal"], "Lib.Policy");
        assert_eq!(root["provider"], "Lib.policy");
        assert_eq!(root["scope"], "import");
        assert_eq!(
            root["definition"],
            json!({"file":"project/Lib.nk", "line":7, "column":1})
        );
        assert_eq!(root["prerequisites"].as_array().unwrap().len(), 1);
        assert_eq!(root["prerequisites"][0]["goal"], "Lib.Input");
    }
    assert_eq!(
        roots[0]["at"],
        json!({"file":"project/main.nk", "line":3, "column":12})
    );
    assert_eq!(roots[0]["prerequisites"][0]["provider"], "Lib.fallback");
    assert_eq!(
        roots[1]["prerequisites"][0],
        json!({
            "goal":"Lib.Input", "provider":"here", "scope":"local", "prerequisites":[],
            "definition":{"file":"project/main.nk", "line":4, "column":3}
        })
    );
    let all = read(d, &["explain", "--all", "main.nk", "--json"]);
    assert_eq!(all["resolutions"].as_array().unwrap().len(), 3);
    assert_eq!(all["resolutions"][2]["at"]["file"], "project/Lib.nk");
    assert_eq!(all["resolutions"][2]["scope"], "module");
    let plain = run(d, &["explain", "main.nk"]);
    assert!(plain.status.success());
    let text = String::from_utf8(plain.stdout).unwrap();
    assert!(text.contains("project/main.nk:3:12\n  Lib.Policy via Lib.policy [import] (project/Lib.nk:7:1)\n    Lib.Input via Lib.fallback"), "{text}");
    assert!(!text.contains("blocked"));
    assert!(run(d, &["freeze"]).status.success());
    assert_eq!(
        read(d, &["explain", "--json", "main.nk", "--frozen"]),
        report
    );
    fs::write(d.join("Lib.nk"), format!("{LIB}\n")).unwrap();
    let stale = run(d, &["explain", "--frozen", "--json"]);
    assert!(!stale.status.success() && stale.stdout.is_empty());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("source changed"));
}

#[test]
fn indexed_children_report_the_inferred_type_not_search_placeholders() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(
        d.join("main.nk"),
        r#"Decode : Type -> Type -> Type
Decode ::= result => { Decoder : @{input : Type} -> (input -> result) -> Decode result input; }
run : @{input : Type} -> @{result : Type} -> ?{d : Decode result input} -> input -> result
run = (\{ Decoder f => f; }) d
base : Decode Text Nat
base = Decoder (x => "ok")
step : @{a : Type} -> @{b : Type} -> ?{Decode b a} -> Decode (List b) (Maybe a)
step = Decoder (\{ Just x => [run x]; Nothing => []; })
main = run (Just (Just 7))"#,
    )
    .unwrap();
    let report = read(d, &["explain", "--json"]);
    let outer = &report["resolutions"][1];
    assert_eq!(
        outer["goal"],
        "Decode (List (List Text)) (Maybe (Maybe Nat))"
    );
    let inner = &outer["prerequisites"][0];
    assert_eq!(inner["goal"], "Decode (List Text) (Maybe Nat)");
    assert_eq!(inner["prerequisites"][0]["goal"], "Decode Text Nat");
}

#[test]
fn two_requests_at_one_call_keep_their_order_and_character_column() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(
        d.join("main.nk"),
        r#"One = { count : Nat }
Two = { count : Nat }
one : One
one = { count = 1 }
two : Two
two = { count = 2 }
ask : ?{first : One} -> ?{second : Two} -> Nat
ask = first.count + second.count
main = { label = "λ", value = ask }"#,
    )
    .unwrap();
    let report = read(d, &["explain", "--json"]);
    let roots = report["resolutions"].as_array().unwrap();
    assert_eq!(roots.len(), 2);
    assert_eq!(roots[0]["at"], roots[1]["at"]);
    assert_eq!(roots[0]["at"]["column"], 31);
    assert_eq!(roots[0]["provider"], "one");
    assert_eq!(roots[1]["provider"], "two");
}

#[test]
fn no_evaluation_or_partial_output_on_failure() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let main = d.join("main.nk");
    fs::write(&main, "main = 1").unwrap();
    assert_eq!(read(d, &["explain", "--json"]), json!({"resolutions":[]}));
    let source = r#"At : Text -> Type
At ::= { Start : At "a"; Next : At "a" -> At "b"; }
make : ?{At "b"} -> Build (Ref Text)
make = failBuild "not evaluated"
main = make"#;
    fs::write(&main, source).unwrap();
    let report = read(d, &["explain", "--json"]);
    assert_eq!(report["resolutions"][0]["provider"], "Next");
    assert_eq!(report["resolutions"][0]["scope"], "constructor");
    assert_eq!(
        report["resolutions"][0]["prerequisites"][0]["provider"],
        "Start"
    );
    let graph = run(d, &["graph"]);
    assert!(String::from_utf8_lossy(&graph.stderr).contains("not evaluated"));
    fs::write(&main, source.replace("Next :", "Other : At \"a\"; Next :")).unwrap();
    let err = run(d, &["explain", "--json"]);
    assert!(!err.status.success() && err.stdout.is_empty());
    assert!(String::from_utf8_lossy(&err.stderr).contains("ambiguous implementation"));
}

const CLIENT: &str = r#"!{ L = "Lib.nk" }
old = L.ask
main = {
  before = L.ask;
  here : L.Input = { value = 1 };
  after = L.ask;
  store (pure ((\{ True => "same"; False => "different"; }) (after == before)))
}"#;

#[test]
fn diff_pairs_repeated_requests_within_declarations_not_by_line() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(d.join("Lib.nk"), LIB).unwrap();
    fs::write(d.join("left.nk"), CLIENT).unwrap();
    let right = CLIENT
        .replace("old =", "new =")
        .replace("  here : L.Input = { value = 1 };\n", "");
    fs::write(d.join("right.nk"), right).unwrap();
    let mut args = vec!["diff", "left.nk", "right.nk", "--resolutions"];
    let text = String::from_utf8(run(d, &args).stdout).unwrap();
    assert!(text.contains("Lib.Policy via Lib.policy [import] (prerequisites changed)"));
    assert!(text.contains("Lib.Input via here [local] → Lib.fallback [import]"));
    assert!(!text.contains("Monad Build"));
    args.push("--json");
    let report = read(d, &args);
    assert_eq!(report["exports"]["default"]["status"], "unchanged");
    let roots = report["resolutions"].as_array().unwrap();
    assert_eq!(roots.len(), 5, "{report}");
    assert_eq!(roots[0]["declaration"], "old");
    assert_eq!(roots[0]["status"], "removed");
    assert_eq!(roots[0]["after"], json!(null));
    assert_eq!(roots[0]["prerequisites"][0]["status"], "removed");
    assert_eq!(roots[1]["before"]["goal"], "Lib.Policy");
    assert_eq!(roots[1]["status"], "unchanged");
    let changed = &roots[2];
    assert_eq!(changed["declaration"], "main");
    assert_eq!(changed["status"], "prerequisites_changed");
    assert_eq!(changed["before"]["at"]["line"], 6);
    assert_eq!(changed["after"]["at"]["line"], 5);
    let child = &changed["prerequisites"][0];
    assert_eq!(child["status"], "changed");
    assert_eq!(child["before"]["provider"], "here");
    assert_eq!(child["after"]["provider"], "Lib.fallback");
    assert_eq!(roots[3]["status"], "unchanged");
    assert_eq!(roots[4]["declaration"], "new");
    assert_eq!(roots[4]["status"], "added");
    assert_eq!(roots[4]["before"], json!(null));

    args.push("--all");
    let mut both = read(d, &args);
    let all = both.as_object_mut().unwrap().remove("resolutions").unwrap();
    assert!(
        all.as_array()
            .unwrap()
            .iter()
            .any(|r| r["declaration"] == "Lib.inside" && r["status"] == "unchanged")
    );
    args.remove(3);
    assert_eq!(both, read(d, &args));
}

#[test]
fn diff_separates_value_edits_from_choice_edits() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    fs::write(d.join("Lib.nk"), LIB).unwrap();
    fs::write(d.join("left.nk"), CLIENT).unwrap();
    let moved = format!("\n\n{CLIENT}");
    let args = ["diff", "left.nk", "right.nk", "--resolutions"];
    for (source, status) in [
        (&moved, "unchanged"),
        (&moved.replace("value = 1", "value = 2"), "directly changed"),
    ] {
        fs::write(d.join("right.nk"), source).unwrap();
        let text = String::from_utf8(run(d, &args).stdout).unwrap();
        assert!(text.starts_with("resolutions: unchanged\n"), "{text}");
        assert!(text.contains(&format!("default: {status}")), "{text}");
    }
    for (args, message) in [
        (
            vec![
                "diff",
                "left.nk",
                "right.nk",
                "--resolutions",
                "--resolutions",
            ],
            "duplicate --resolutions",
        ),
        (vec!["why", "--resolutions"], "unknown why option"),
    ] {
        let err = run(d, &args);
        assert!(!err.status.success() && err.stdout.is_empty());
        assert!(String::from_utf8_lossy(&err.stderr).contains(message));
    }
}
