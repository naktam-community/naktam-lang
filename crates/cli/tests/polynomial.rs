use std::process::Command;

fn reject(source: &str, expected: &[&str]) {
    let program = naktam_db::compile(source.into(), vec![]).unwrap();
    let error = naktam_verify::verify(program).unwrap_err().to_string();
    for fragment in expected {
        assert!(error.contains(fragment), "{error}");
    }
}

#[test]
fn embedded_polynomial_computation_checks_outside_the_checkout() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    std::fs::create_dir(path.join("Std")).unwrap();
    std::fs::write(path.join("Std/Polynomial.nk"), "this must never be loaded").unwrap();
    std::fs::write(
        path.join("Client.nk"),
        include_str!("../../../tests/polynomial.nk"),
    )
    .unwrap();
    for reduced in [false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_naktam"));
        command.current_dir(path).arg("check");
        if reduced {
            command.arg("--reduced");
        }
        let output = command.arg("Client.nk").output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let output = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(path)
        .args(["eval", "Client.nk"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        "{ addLeft = [3, 3, 4], addRight = [3, 3, 4], bits = [True, False, True], composed = [17, 14, 3], emptyLeft = [], emptyRight = [0, 0], product = [4, 13, 22, 15], reversed = [3, 2, 3], scaled = [2, 4, 6], trailingZero = [1, 0, 0], value = 55 }\n"
    );
}

#[test]
fn polynomial_addition_rejects_truncating_the_unmatched_tail() {
    reject(
        r#"!{ C = "Std/Polynomial.nk", N = "Std/Numeric.nk" }
bad : C.add N.nat [1] [2,3] === [3]
bad = Refl"#,
        &["cannot establish evidence"],
    );
}

#[test]
fn polynomial_multiplication_rejects_missing_cross_terms() {
    reject(
        r#"!{ C = "Std/Polynomial.nk", N = "Std/Numeric.nk" }
bad : C.multiply N.nat [1,2] [3,4] === [3,8]
bad = Refl"#,
        &["cannot establish evidence"],
    );
}

#[test]
fn polynomial_operations_reject_mismatched_carriers() {
    reject(
        r#"!{ C = "Std/Polynomial.nk", N = "Std/Numeric.nk" }
bad = C.add N.nat [True] [False]"#,
        &["Type mismatch", "expected Nat", "found Bool"],
    );
}

#[test]
fn polynomial_composition_rejects_reversed_arguments() {
    reject(
        r#"!{ C = "Std/Polynomial.nk", N = "Std/Numeric.nk" }
bad : C.compose N.nat [1,2,3] [2,1] === [3,2,3]
bad = Refl"#,
        &["cannot establish evidence", "[17, 14, 3] = [3, 2, 3]"],
    );
}
