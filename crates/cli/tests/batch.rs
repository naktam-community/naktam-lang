use serde_json::Value;
use std::{fs, process::Command};

#[test]
fn check_batch_reuses_only_the_common_prefix_and_continues_after_failure() {
    let tmp = tempfile::tempdir().unwrap();
    fs::write(tmp.path().join("Lib.nk"), "n : Nat\nn = 1\n{ n }").unwrap();
    for (file, val) in [("First.nk", "L.n"), ("Bad.nk", "True"), ("Next.nk", "2")] {
        fs::write(
            tmp.path().join(file),
            format!("!{{ L = \"Lib.nk\" }}\nx : Nat\nx = {val}"),
        )
        .unwrap();
    }
    let check = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(tmp.path())
            .arg("check")
            .args(args)
            .output()
            .unwrap()
    };
    let files = ["First.nk", "Bad.nk", "Next.nk", "Next.nk"];
    for flags in [&["--batch"][..], &["--batch", "--reduced"]] {
        let batch = check(&[flags, &files].concat());
        assert_eq!(batch.status.code(), Some(1));
        let rows: Vec<Value> = std::str::from_utf8(&batch.stdout)
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        assert_eq!(rows.len(), files.len());
        for (r, file) in rows.iter().zip(files) {
            assert_eq!(r["file"], file);
            let cold = check(&[file]);
            assert_eq!(cold.status.success(), r["error"].is_null());
            assert_eq!(
                cold.stderr,
                r["error"].as_str().unwrap_or_default().as_bytes()
            );
        }
        assert_eq!(rows[0]["reused"], 0);
        assert_eq!(rows[0]["kernel_reused"], 0);
        assert!(rows[2]["reused"].as_u64().unwrap() >= 2);
        assert_eq!(rows[3]["reused"], rows[3]["headers"]);
        // Same imports, but the entry module always gets fresh replay.
        assert_eq!(rows[3]["kernel_reused"], 2);
        assert_eq!(rows[3]["headers"], 4);
    }
}

#[test]
fn a_new_first_import_keeps_independent_modules_with_and_without_disk_proposals() {
    let tmp = tempfile::tempdir().unwrap();
    for (file, source) in [
        ("Lib.nk", "n : Nat\nn = 1\n{ n }"),
        ("Side.nk", "other = 0\n{ other }"),
        ("First.nk", "!{ L = \"Lib.nk\" }\nmain = L.n"),
        (
            "Next.nk",
            "!{ S = \"Side.nk\", L = \"Lib.nk\" }\nmain = L.n",
        ),
    ] {
        fs::write(tmp.path().join(file), source).unwrap();
    }
    for flags in [&["--batch"][..], &["--batch", "--reduced", "--cache"]] {
        let batch = Command::new(env!("CARGO_BIN_EXE_naktam"))
            .current_dir(tmp.path())
            .env("XDG_CACHE_HOME", tmp.path().join("cache"))
            .env("XDG_STATE_HOME", tmp.path().join("state"))
            .arg("check")
            .args(flags)
            .args(["First.nk", "Next.nk", "First.nk"])
            .output()
            .unwrap();
        assert!(batch.status.success(), "{batch:?}");
        let rows: Vec<Value> = std::str::from_utf8(&batch.stdout)
            .unwrap()
            .lines()
            .map(|s| serde_json::from_str(s).unwrap())
            .collect();
        assert_eq!(rows.len(), 3);
        assert_eq!(rows[1]["reused"], 2);
        assert_eq!(rows[1]["kernel_reused"], 2);
        assert_eq!(rows[2]["kernel_reused"], 2);
        assert!(rows[2]["reused"].as_u64().unwrap() >= 2);
    }
}
