use super::*;

pub const OUT: &str = "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9";
pub fn client() -> PathBuf {
    env::var_os("NAKTAM_RPC_CLIENT")
        .map(PathBuf::from)
        .unwrap_or_else(|| which("nix"))
}

pub fn probe(rpc: bool, single: bool, system: bool) {
    let tmp = tempdir().unwrap();
    let dir = tmp.path();
    let bin = dir.join("generator");
    let store = dir.join("store");
    let client = client();
    let nix = |args: &[&str], private: bool| {
        let mut c = Command::new("nix");
        if !system {
            c.args([
                "--extra-experimental-features",
                "nix-command ca-derivations dynamic-derivations",
            ]);
            if rpc {
                c.args(["--extra-system-features", "builder-rpc-v0"]);
            }
            if private {
                c.arg("--store").arg(&store);
            }
        }
        c.args(args);
        c
    };
    let ver = nix(&["--version"], false).text();
    println!("{ver}");
    if rpc {
        let mut numbers = ver
            .split(|c: char| !c.is_ascii_digit())
            .filter_map(|n| n.parse::<usize>().ok());
        assert!(
            (numbers.next(), numbers.next()) >= (Some(2), Some(36)),
            "builder-rpc-v0 requires Nix 2.36+"
        )
    }
    cmd!(
        "rustc",
        "--edition=2024",
        "-O",
        "tests/dynamic.rs",
        "-o",
        &bin
    )
    .pass();
    let libs = cmd!("ldd", &bin).text();
    let mut inputs = libs
        .split_whitespace()
        .filter_map(|p| p.strip_prefix("/nix/store/"))
        .map(|p| format!("/nix/store/{}", p.split('/').next().unwrap()))
        .collect::<BTreeSet<_>>();
    if rpc {
        inputs.insert(client.ancestors().nth(2).unwrap().display().to_string());
    }
    if !system {
        nix(&["copy", "--to"], false)
            .arg(&store)
            .args(&inputs)
            .pass()
    }
    let add = |p: &Path| nix(&["store", "add"], true).arg(p).text();
    let builder = add(&bin);
    inputs.insert(builder.clone());
    let (name, action, suffix) = if rpc {
        ("aggregate.drv", "rpc", "^out^out")
    } else if single {
        ("leaf.drv", "nested", "^out^dev,out")
    } else {
        ("nested.drv.drv", "generate", "^out^out^dev,out")
    };
    for modules in if rpc {
        &["A\nB\nC", "A\nC"][..]
    } else {
        &[""][..]
    } {
        let mut sources = inputs.iter().cloned().collect::<Vec<_>>();
        let mut env = json!({
            "name": name, "system": "x86_64-linux", "builder": builder,
            "sources": sources.iter().map(|p| json!(p).to_string()).collect::<Vec<_>>().join(","),
        });
        if rpc {
            let path = dir.join("modules");
            write(&path, modules);
            let pin = add(&path);
            env["requiredSystemFeatures"] = json!("builder-rpc-v0");
            env["client"] = json!(client);
            env["modules"] = json!(pin);
            sources.push(pin)
        } else {
            env["out"] = json!(OUT)
        }
        let spec = json!({
            "version": 4, "name": name, "system": "x86_64-linux", "builder": builder,
            "args": [action], "env": env,
            "outputs": {"out": {"method": "text", "hashAlgo": "sha256"}},
            "inputs": {"drvs": {}, "srcs": sources.iter().map(|p| base(p)).collect::<Vec<_>>()},
        });
        let target = nix(&["derivation", "add"], true).input(spec.to_string().as_bytes()) + suffix;
        let paths = nix(
            &["build", "-L", "--no-link", "--print-out-paths", &target],
            true,
        )
        .text();
        let actual = paths
            .lines()
            .map(|p| {
                if system {
                    read(p)
                } else {
                    read(store.join(p.trim_start_matches('/')))
                }
            })
            .collect::<BTreeSet<_>>();
        let expected = if rpc {
            BTreeSet::from([modules.replace('\n', "")])
        } else {
            BTreeSet::from(["header".to_string(), "object".to_string()])
        };
        assert_eq!(actual, expected);
        println!("{target}: {actual:?}");
    }
}
