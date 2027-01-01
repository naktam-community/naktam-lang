//! Example policy: the trusted CLI, policy and baseline are not supplied by the candidate.
use super::*;

fn compare(cli: &Path, candidate: &Path) -> Value {
    cmd!(cli, "diff", "pkgs", candidate, "--all", "--json")
        .env("PATH", "")
        .env("NAKTAM_IMAGE_CACHE", "0")
        .json()
}

fn validate(r: &Value) -> Result<()> {
    ensure!(
        r["inputs"] == json!({}) && r["sharing"] == json!([]) && r.get("deferred").is_none(),
        "input, sharing or unresolved change"
    );
    let changed: BTreeMap<_, _> = obj(&r["exports"])
        .iter()
        .filter(|(_, e)| e["status"] != "unchanged")
        .map(|(k, v)| (k.as_str(), s(&v["status"])))
        .collect();
    ensure!(
        changed == BTreeMap::from([("libpng", "directly_changed"), ("zlib-custom", "added")]),
        "unexpected export changes: {changed:?}"
    );
    let roots = &r["details"]["exports"];
    let producers = arr(&r["details"]["producers"]);
    ensure!(
        obj(roots).len() == 2 && producers.len() == 2,
        "unexpected producer or export"
    );
    let png = &roots["libpng"][0];
    let z = &roots["zlib-custom"][0];
    let (redirect, flags) = match (png["cause"].as_u64(), z["cause"].as_u64()) {
        (Some(0), Some(1)) => (&producers[0], &producers[1]),
        (Some(1), Some(0)) => (&producers[1], &producers[0]),
        _ => bail!("expected two distinct causes"),
    };
    for (edge, p) in [(png, redirect), (z, flags)] {
        let reference = &edge["after"]["reference"];
        ensure!(
            reference["kind"] == "Drv"
                && reference["producer"] == p["after"]["identity"]
                && !arr(&p["changes"]).is_empty(),
            "expected whole producer and edits"
        );
    }
    for edit in arr(&redirect["changes"]) {
        let old = &edit["before"]["reference"];
        let new = &edit["after"]["reference"];
        ensure!(
            edit["cause"] == z["cause"]
                && old["kind"] == "Drv^out"
                && new["kind"] == "Drv^out"
                && old["label"] == "zlib"
                && old["producer"] == flags["before"]["identity"]
                && new["producer"] == flags["after"]["identity"],
            "unexpected libpng edit: {edit}"
        );
    }
    for edit in arr(&flags["changes"]) {
        let field = s(&edit["field"]);
        ensure!(
            edit["before"] == json!({"literal":"-O3"})
                && edit["after"] == json!({"literal":"-O2"})
                && edit["occurrence"] == 0
                && (field.starts_with("workspace[") || field.starts_with("args[")),
            "unexpected zlib edit: {edit}"
        );
    }
    Ok(())
}

pub fn scope(cli: &Path, candidate: &Path) -> Result<()> {
    validate(&compare(cli, candidate))?;
    println!("local zlib change accepted");
    Ok(())
}

pub fn test(cli: &Path) -> Result<()> {
    let allowed = compare(cli, Path::new("pkgs/local.nk"));
    validate(&allowed)?;
    let tmp = tempdir()?;
    let path = tmp.path().join("pkgs");
    copy("pkgs", &path);
    let file = path.join("Custom.nk");
    write(
        &file,
        read(&file).replace("-static-libgcc", "-shared-libgcc"),
    );
    let hidden = compare(cli, &path.join("local.nk"));
    assert_eq!(allowed["exports"], hidden["exports"]);
    let mut deferred = allowed.clone();
    deferred["deferred"] = json!({});
    let mut inputs = allowed;
    inputs["inputs"] = json!({"compiler":{"status":"directly_changed"}});
    for r in [
        hidden,
        compare(cli, Path::new("pkgs/shared.nk")),
        deferred,
        inputs,
    ] {
        ensure!(validate(&r).is_err(), "accepted out-of-scope change");
    }
    Ok(())
}

pub fn scale(cli: &Path, n: usize, runs: usize) {
    assert!(n.is_power_of_two(), "size must be a power of two");
    let tmp = tempdir().unwrap();
    let dir = tmp.path();
    for (shape, template, size) in [
        ("diamonds", DIAMONDS, n),
        ("wide", WIDE, n.ilog2() as usize),
    ] {
        let src = template
            .replace("JOB", JOB)
            .replace("SIZE", &size.to_string());
        write(dir.join("before.nk"), &src);
        write(dir.join("after.nk"), src.replace("\"before\"", "\"after\""));
        let measure = |args: &[&str]| -> Value {
            let mut prev = None;
            let mut times = vec![];
            for _ in 0..runs {
                let t = Instant::now();
                let data = Command::new(cli)
                    .args(args)
                    .arg("--json")
                    .current_dir(dir)
                    .env("PATH", "")
                    .env("NAKTAM_IMAGE_CACHE", "0")
                    .checked()
                    .stdout;
                times.push(t.elapsed().as_secs_f64());
                if let Some(old) = prev {
                    assert_eq!(old, data, "non-deterministic report");
                }
                prev = Some(data)
            }
            let data = prev.unwrap();
            println!(
                "{shape} {n} {args:?} {:.3}s {} bytes",
                median(times),
                data.len()
            );
            serde_json::from_slice(&data).unwrap()
        };
        let r = measure(&["diff", "before.nk", "after.nk", "--all"]);
        let ps = arr(&r["details"]["producers"]);
        assert_eq!(r["sharing"], json!([]));
        assert_eq!(r["inputs"], json!({}));
        assert_eq!(r["exports"]["base"]["status"], "directly_changed");
        let causes = ps
            .iter()
            .flat_map(|p| arr(&p["changes"]))
            .filter_map(|e| e.get("cause"))
            .collect::<Vec<_>>();
        if shape == "diamonds" {
            assert_eq!(ps.len(), 3 * n + 1);
            assert_eq!(causes.len(), 4 * n);
            assert_eq!(
                r["details"]["exports"]["alias"],
                r["details"]["exports"]["default"]
            );
            let why = measure(&["why", "after.nk", "default", "base"]);
            assert_eq!(why["status"], "transitive");
            assert_eq!(arr(&why["paths"]).len(), 1);
            assert_eq!(arr(&why["paths"][0]).len(), 2 * n)
        } else {
            assert_eq!(ps.len(), n + 1);
            assert_eq!(causes.len(), 2 * n);
            assert!(causes.iter().all(|v| *v == causes[0]));
            let why = measure(&["why", "after.nk", "--dependents", "base"]);
            assert_eq!(why["unresolved"], false);
            assert_eq!(obj(&why["exports"]).len(), n);
            assert!(obj(&why["exports"]).values().all(|v| v == "direct"))
        }
    }
}

const JOB: &str = r#"job = (name : Text) => (args : List Text) => B.allocate evidence { name, system = "x", builder = "cmd", args }
base = job "base" ["before"]
"#;
const DIAMONDS: &str = r#"!{ Object = "Std/Object.nk", B = "Std/Build.nk" }
JOBstep = (i : Nat) => (previous : Object.ProducerRef) => {
  a = job "a" [previous.out];
  b = job "b" [previous.out];
  job "join" [a.out, b.out]
}
main = {
  root = foldNat base step SIZE;
  pure { base, default = root, alias = root }
}
"#;
const WIDE: &str = r#"!{ L = "Std/List.nk", B = "Std/Build.nk" }
JOBstep = (i : Nat) => (xs : List Text) =>
  L.append (L.map (s => "a${s}") xs) (L.map (s => "b${s}") xs)
main = {
  consumer = name => ExportDrv name (job name [base.out, base.out]);
  names = foldNat ["x"] step SIZE;
  pure (Exports (listCons (ExportDrv "base" base) (L.map consumer names)))
}
"#;
