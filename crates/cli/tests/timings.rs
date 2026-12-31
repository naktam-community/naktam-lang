use serde_json::Value;
use std::process::Command;

#[test]
fn timing_does_not_change_diagnostics_or_check_results() {
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("Proof.nk");
    for (body, ok) in [("1", true), ("True", false)] {
        std::fs::write(&file, format!("x : Nat\nx = {body}\n")).unwrap();
        let check = |flags: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_naktam"))
                .arg("check")
                .args(flags)
                .arg(&file)
                .output()
                .unwrap()
        };
        let baseline = check(&[]);
        let timed = check(&["--timings", "--reduced"]);
        assert_eq!(baseline.status.success(), ok);
        assert_eq!(baseline.status, timed.status);
        assert_eq!(baseline.stdout, timed.stdout);
        let output = std::str::from_utf8(&timed.stderr).unwrap();
        let (line, diagnostics) = output.split_once('\n').unwrap();
        assert_eq!(diagnostics.as_bytes(), baseline.stderr);
        let report: Value = serde_json::from_str(line).unwrap();
        assert_eq!(report["success"], ok);
        for phase in ["entry", "discovery", "link", "prelude", "elaborate"] {
            assert!(report["phases_us"][phase].is_u64(), "{phase}: {line}");
        }
        for phase in ["submission", "replay", "export"] {
            assert_eq!(report["phases_us"][phase].is_u64(), ok);
        }
        let headers = report["headers"].as_array().unwrap();
        assert_eq!(headers.len(), if ok { 4 } else { 2 });
        for (i, row) in headers.iter().enumerate() {
            assert_eq!(row["name"], "x");
            assert_eq!(row["phase"], if i < 2 { "elaborate" } else { "replay" });
            assert_eq!(
                row["kind"],
                if i % 2 == 0 {
                    "signature"
                } else {
                    "definition"
                }
            );
            assert!(row["us"].is_u64());
        }
    }
}

#[test]
fn linking_a_library_does_not_report_bootstrap_headers() {
    let tmp = tempfile::tempdir().unwrap();
    std::fs::write(
        tmp.path().join("Lib.nk"),
        "number : Nat\nnumber = 2\n{ number }\n",
    )
    .unwrap();
    std::fs::write(
        tmp.path().join("Client.nk"),
        "!{ Lib = \"Lib.nk\" }\nx = Lib.number\n",
    )
    .unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(tmp.path())
        .args(["check", "Client.nk", "--timings"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: Value = serde_json::from_slice(&output.stderr).unwrap();
    let headers = report["headers"].as_array().unwrap();
    assert!(headers.iter().all(|h| h["name"] != "Nat"));
    assert!(
        headers
            .iter()
            .any(|h| h["name"].as_str().unwrap().ends_with(".number"))
    );
}
