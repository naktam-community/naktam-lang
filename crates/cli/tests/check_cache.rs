#![cfg(unix)]
use serde_json::Value;
use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

fn check(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(dir)
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .env("XDG_STATE_HOME", dir.join("state"))
        .arg("check")
        .args(args)
        .arg("Client.nk")
        .output()
        .unwrap()
}

fn profile(dir: &Path) -> Vec<Value> {
    let r = check(dir, &["--timings", "--cache", "--reduced"]);
    assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    let v: Value = serde_json::from_slice(&r.stderr).unwrap();
    v["headers"].as_array().unwrap().clone()
}

fn count(rows: &[Value], phase: &str) -> usize {
    rows.iter().filter(|r| r["phase"] == phase).count()
}

#[test]
fn fresh_processes_replay_imported_proposals_and_reject_changed_dependencies() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let dep = dir.join("Lib.nk");
    let client = dir.join("Client.nk");
    fs::write(&dep, "x : Nat\nx = 1\n{ x }").unwrap();
    let source = "!{ L = \"Lib.nk\" }\nlemma : L.x === 1\nlemma = Refl\n";
    fs::write(&client, source).unwrap();
    assert!(check(dir, &[]).status.success());
    assert!(!dir.join("cache").exists());
    let cold = profile(dir);
    assert_eq!(count(&cold, "artifact"), 0);
    let warm = profile(dir);
    assert_eq!(count(&warm, "artifact"), 4);
    assert_eq!(count(&warm, "replay"), 4);
    fs::write(
        &client,
        source.replace("lemma = Refl", "lemma = { a = 0; Refl }"),
    )
    .unwrap();
    let edited = profile(dir);
    assert_eq!(count(&edited, "artifact"), 2);
    assert_eq!(count(&edited, "replay"), 4);
    fs::write(&dep, "x : Nat\nx = 2\n{ x }").unwrap();
    let bad = check(dir, &["--cache"]);
    assert_eq!(bad.status.code(), Some(1));
    assert_eq!(bad.stderr, check(dir, &[]).stderr);
    // A subsequent repair may still use the last independently replayed result.
    fs::write(&dep, "x : Nat\nx = 1\n{ x }").unwrap();
    assert_eq!(count(&profile(dir), "artifact"), 4);
}

#[test]
fn swapped_valid_objects_missing_receipts_and_truncation_are_misses() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let client = dir.join("Client.nk");
    let objects = dir.join("cache/naktam-proposals-v1");
    fs::write(&client, "x : Nat\nx = 1").unwrap();
    profile(dir);
    let path = fs::read_dir(&objects)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let first = fs::read(&path).unwrap();
    fs::write(&client, "x : Nat\nx = 2").unwrap();
    assert_eq!(count(&profile(dir), "artifact"), 0);
    let other = fs::read_dir(&objects)
        .unwrap()
        .map(|p| p.unwrap().path())
        .find(|p| p != &path)
        .unwrap();
    fs::copy(other, &path).unwrap();
    assert_ne!(fs::read(&path).unwrap(), first);
    fs::write(&client, "x : Nat\nx = 1").unwrap();
    assert_eq!(count(&profile(dir), "artifact"), 0);
    assert_eq!(fs::read(&path).unwrap(), first);
    fs::remove_dir_all(dir.join("state")).unwrap();
    assert_eq!(count(&profile(dir), "artifact"), 0);
    fs::write(&path, &first[..5]).unwrap();
    assert_eq!(count(&profile(dir), "artifact"), 0);
    assert_eq!(count(&profile(dir), "artifact"), 2);
}

#[test]
fn changing_exported_dictionary_visibility_invalidates_a_cached_choice() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let library = r#"Equal : Type -> Type
Equal = a => { equal : a -> a -> Bool }
same : @{a : Type} -> ?{eq : Equal a} -> a -> a -> Bool
same = x => y => eq.equal x y
nat : Equal Nat
nat = { equal = x => y => x == y }
alt : Equal Nat
alt = { equal = x => y => True }
{ same, nat }"#;
    fs::write(dir.join("Lib.nk"), library).unwrap();
    fs::write(
        dir.join("Client.nk"),
        "!{ L = \"Lib.nk\" }\nmain = L.same 1 2",
    )
    .unwrap();
    profile(dir);
    assert!(count(&profile(dir), "artifact") > 0);
    fs::write(
        dir.join("Lib.nk"),
        library.replace("same, nat", "same, nat, alt"),
    )
    .unwrap();
    let ambiguous = check(dir, &["--cache"]);
    assert_eq!(ambiguous.status.code(), Some(1));
    assert_eq!(ambiguous.stderr, check(dir, &[]).stderr);
    assert!(
        String::from_utf8(ambiguous.stderr)
            .unwrap()
            .contains("ambiguous implementation")
    );
}
