//! Opt-in, provisioned catalog and cross-project interchange gates.
use super::*;
use catalog::{build_cmd, records};

const EXTERNAL: &str = "/nix/store/4hdxddf52ip3mzb49bn8isqysda26vy3-zlib-1.4.drv";
fn realize(d: &str, output: &str) -> String {
    cmd!(
        "nix",
        "build",
        "--no-link",
        "--print-out-paths",
        format!("{d}^{output}")
    )
    .text()
}

fn files(root: &str, paths: &str) {
    for file in paths.split_whitespace() {
        assert!(
            Path::new(root).join(file).is_file(),
            "missing {root}/{file}"
        )
    }
}

fn keys(v: &Value) -> BTreeSet<&str> {
    obj(v).keys().map(String::as_str).collect()
}

fn check(app: &Value, producer: &str, dev: &str, lib: &str, outputs: &[&str]) {
    let data = records([s(&app["png"]), s(&app["default"])]);
    for key in ["png", "default"] {
        let inputs = &data[base(s(&app[key]))]["inputs"];
        let drvs = &inputs["drvs"];
        if outputs.is_empty() {
            assert!(drvs.get(base(producer)).is_none())
        } else {
            assert_eq!(drvs[base(producer)]["outputs"], json!(outputs))
        }
        for p in [dev, lib] {
            assert_eq!(
                strings(&inputs["srcs"]).contains(&base(p)),
                outputs.is_empty()
            )
        }
    }
    let png = realize(s(&app["png"]), "out");
    let exe = realize(s(&app["default"]), "out");
    assert_eq!(Command::new(&exe).text(), "png and zlib match");
    let info = cmd!("nix", "path-info", "--json", "--json-format", "1", &exe).json();
    let refs = strings(&info[&exe]["references"]);
    assert!(refs.contains(&lib) && refs.contains(&png.as_str()));
    if dev != lib {
        assert!(!refs.contains(&dev))
    }
}

fn projects(cli: &Path, root: &Path) {
    let catalog = root.join("pkgs");
    let project = root.join("examples/projects");
    let pins = catalog.join("naktam.lock");
    let add = |entry: &str, inputs: &Path, manifest: &str, libs: &[(&str, &str)]| {
        let mut flags = vec![
            project.join(entry).display().to_string(),
            "--inputs".into(),
            inputs.display().to_string(),
            "--library".into(),
            format!("Packages={}", catalog.display()),
        ];
        for (name, dir) in libs {
            flags.extend([
                "--library".into(),
                format!("{name}={}", project.join(dir).display()),
            ])
        }
        let snapshot = format!("{manifest}.sources");
        cmd!(cli, "freeze")
            .args(&flags)
            .arg("--output")
            .arg(&snapshot)
            .checked();
        cmd!(cli, "add")
            .args(flags)
            .arg(format!("--frozen={snapshot}"))
            .args(["--manifest", manifest])
            .json()
    };
    let downstream = |entry: &str, inputs: &str| {
        let graphics = add(
            &format!("graphics/{entry}.nk"),
            Path::new(inputs),
            "graphics.lock",
            &[],
        );
        let app = add(
            "application/main.nk",
            Path::new("graphics.lock"),
            "app.lock",
            &[],
        );
        assert_eq!(
            keys(&graphics),
            ["compiler", "png", "zHeaders", "zShared"].into()
        );
        assert_eq!(keys(&app), ["default", "png", "zHeaders", "zShared"].into());
        for k in ["png", "zHeaders", "zShared"] {
            assert_eq!(graphics[k], app[k])
        }
        app
    };
    let source = add(
        "application/source.nk",
        &pins,
        "source.lock",
        &[("Compression", "compression"), ("Graphics", "graphics")],
    );
    let native = add("compression/main.nk", &pins, "producer.lock", &[]);
    let d = s(&native["zlib"]);
    assert_eq!(source["zHeaders"], source["zShared"]);
    assert_eq!(source["zHeaders"], format!("drv:{d}^out"));
    assert_eq!(downstream("main", "producer.lock"), source);
    add(
        "compression/select.nk",
        Path::new("producer.lock"),
        "selected.lock",
        &[],
    );
    assert_eq!(downstream("stores", "selected.lock"), source);
    let out = realize(d, "out");
    check(&source, d, &out, &out, &["out"]);
    let external = |entry, extra: String| {
        write("external.lock", read(&pins) + &extra);
        downstream(entry, "external.lock")
    };
    let split = external("split", format!("zlib=drv:{EXTERNAL}\n"));
    assert_eq!(split["zHeaders"], format!("drv:{EXTERNAL}^dev"));
    assert_eq!(split["zShared"], format!("drv:{EXTERNAL}^out"));
    assert_eq!(
        external(
            "stores",
            format!("zHeaders=drv:{EXTERNAL}^dev\nzShared=drv:{EXTERNAL}^out\n")
        ),
        split
    );
    let dev = realize(EXTERNAL, "dev");
    let lib = realize(EXTERNAL, "out");
    check(&split, EXTERNAL, &dev, &lib, &["dev", "out"]);
    let direct = external(
        "stores",
        format!("zHeaders=store:{dev}\nzShared=store:{lib}\n"),
    );
    assert_eq!(direct["zHeaders"], format!("store:{dev}"));
    assert_eq!(direct["zShared"], format!("store:{lib}"));
    for k in ["png", "default"] {
        assert_ne!(direct[k], split[k])
    }
    check(&direct, EXTERNAL, &dev, &lib, &[])
}

fn libraries(cli: &Path, pkgs: &Path) {
    let pins = read(pkgs.join("naktam.lock"));
    let add = |entry: &str| {
        let mut c = cmd!(cli, "add", pkgs.join(entry));
        c.args(pins.lines().skip(1));
        c
    };
    let png = |v: &Value| {
        files(
            &realize(s(&v["default"]), "out"),
            "lib/libpng.so include/png.h",
        )
    };
    let split = add("png-split.nk").arg(format!("zlib={EXTERNAL}")).json();
    let d = s(&split["default"]);
    assert_eq!(
        records([d])[base(d)]["inputs"]["drvs"][base(EXTERNAL)]["outputs"],
        json!(["dev", "out"])
    );
    png(&split);
    let dev = realize(EXTERNAL, "dev");
    let lib = realize(EXTERNAL, "out");
    files(&dev, "include/zlib.h include/zconf.h");
    files(&lib, "lib/libz.so");
    let direct = add("png-stores.nk")
        .args([
            format!("headers=store:{dev}"),
            format!("library=store:{lib}"),
        ])
        .json();
    let d = s(&direct["default"]);
    let r = &records([d])[base(d)];
    assert_eq!(
        strings(&r["inputs"]["srcs"])
            .into_iter()
            .collect::<BTreeSet<_>>(),
        [base(&dev), base(&lib), base(s(&r["builder"]))].into()
    );
    assert!(r["inputs"]["drvs"].get(base(EXTERNAL)).is_none());
    png(&direct);
    cmd!(
        cli,
        "add",
        pkgs.join("zlib.nk"),
        "--manifest",
        "native.lock"
    )
    .checked();
    write(
        "forward.nk",
        r#"!{ Object = "Std/Object.nk", z : Object.ProducerRef = "default" } main = pure { headers = output z "out", library = output z "out" }"#,
    );
    cmd!(
        cli,
        "add",
        "forward.nk",
        "--inputs",
        "native.lock",
        "--manifest",
        "roots.lock"
    )
    .checked();
    let native = add("png-stores.nk")
        .args(read("roots.lock").lines().skip(1))
        .json();
    assert_eq!(
        native["default"],
        cmd!(cli, "add", pkgs.join("main.nk")).json()["libpng"]
    );
    png(&native)
}

fn preservation(cli: &Path, root: &Path, standard: &Value) {
    let pkgs = root.join("pkgs");
    let register = |action: &str, entry: &str| {
        cmd!(
            cli,
            action,
            root.join("tests/composition").join(entry),
            "--inputs",
            pkgs.join("naktam.lock")
        )
    };
    let mut extra = register("add", "extra.nk")
        .arg("--library")
        .arg(format!("Packages={}", pkgs.display()))
        .json();
    let about = extra.as_object_mut().unwrap().remove("about").unwrap();
    assert_eq!(&extra, standard);
    assert!(!obj(standard).values().any(|d| *d == about));
    assert_eq!(read(realize(s(&about), "out")), "independent\n");
    let dev = register("add", "dev.nk").json();
    let out = register("add", "out.nk").json();
    assert_eq!(register("add", "reordered.nk").json(), dev);
    assert_eq!(keys(&dev), ["pair", "first", "default", "other"].into());
    assert_eq!(keys(&dev), keys(&out));
    for k in keys(&dev) {
        assert_eq!(dev[k] != out[k], matches!(k, "first" | "default"))
    }
    for (entry, v, selected, expected) in [
        ("dev.nk", dev, "dev", "header\n"),
        ("out.nk", out, "out", "body\n"),
    ] {
        let path = |k: &str| s(&v[k]).trim_start_matches("drv:").trim_end_matches("^out");
        let first = path("first");
        let copy = path("default");
        let data = records([first, copy]);
        for (d, p, key) in [(first, s(&v["pair"]), selected), (copy, first, "out")] {
            assert_eq!(
                interchange::edges(&data[base(d)]["inputs"]),
                BTreeMap::from([(base(p), BTreeSet::from([key]))])
            )
        }
        assert_eq!(read(register("build", entry).text()), expected)
    }
}

fn substitutions(cli: &Path, root: &Path, standard: &Value) {
    let pkgs = root.join("pkgs");
    let [local, shared, variants] = ["local", "shared", "variants"].map(|k| {
        cmd!(
            cli,
            "add",
            pkgs.join(format!("{k}.nk")),
            "--manifest",
            format!("{k}.lock")
        )
        .json()
    });
    let changed = ["zlib", "libpng", "libdeflate"];
    assert_eq!(keys(standard), keys(&shared));
    for k in keys(standard) {
        assert_eq!(standard[k] != shared[k], changed.contains(&k))
    }
    let mut expected = standard.clone();
    expected["libpng"] = shared["libpng"].clone();
    expected["zlib-custom"] = shared["zlib"].clone();
    assert_eq!(local, expected);
    assert_eq!(
        variants,
        json!({"zlib":standard["zlib"],"libpng":standard["libpng"],"zlib-custom":shared["zlib"],"libpng-custom":shared["libpng"]})
    );
    assert_eq!(
        cmd!(
            cli,
            "add",
            store::forward(Path::new("."), Path::new("variants.lock")),
            "--inputs",
            "variants.lock"
        )
        .json(),
        variants
    );
    for entry in ["main.nk", "public.nk"] {
        let call = |action| {
            cmd!(
                cli,
                action,
                root.join("examples/downstream").join(entry),
                "--library",
                format!("Packages={}", pkgs.display()),
                "--inputs",
                pkgs.join("naktam.lock")
            )
        };
        call("freeze")
            .args(["--output", "client.sources"])
            .checked();
        assert_eq!(
            call("add").arg("--frozen=client.sources").json(),
            json!({"default":shared["libpng"]})
        )
    }
    for (name, actual) in [
        ("local", &local),
        ("shared", &shared),
        ("variants", &variants),
    ] {
        let report = cmd!(
            cli,
            "diff",
            pkgs.join("main.nk"),
            pkgs.join(format!("{name}.nk")),
            "--json"
        )
        .json();
        let exports = &report["exports"];
        assert_eq!(keys(exports), &keys(standard) | &keys(actual));
        for k in keys(exports) {
            let status = &exports[k]["status"];
            if standard.get(k).is_none() {
                assert_eq!(status, "added")
            } else if actual.get(k).is_none() {
                assert_eq!(status, "removed")
            } else {
                assert_eq!(status == "unchanged", standard[k] == actual[k])
            }
        }
    }
    let drvs = [standard, &shared]
        .into_iter()
        .flat_map(|v| changed.map(|k| s(&v[k])))
        .collect::<Vec<_>>();
    let data = records(&drvs);
    let built = build_cmd()
        .arg("--json")
        .args(drvs.iter().map(|d| format!("{d}^out")))
        .json();
    let outputs = arr(&built)
        .iter()
        .map(|v| (s(&v["drvPath"]), s(&v["outputs"]["out"])))
        .collect::<BTreeMap<_, _>>();
    let info = cmd!("nix", "path-info", "--json", "--json-format", "1")
        .args(outputs.values())
        .json();
    for (entry, cat) in [("main", standard), ("shared", &shared), ("local", &local)] {
        for name in ["libpng", "libdeflate"] {
            let provider = if entry == "local" && name == "libpng" {
                "zlib-custom"
            } else {
                "zlib"
            };
            let z = s(&cat[provider]);
            let why = cmd!(
                cli,
                "why",
                pkgs.join(format!("{entry}.nk")),
                name,
                provider,
                "--json"
            )
            .json();
            assert_eq!(why["status"], "direct");
            let [step] = arr(&why["paths"][0]) else {
                panic!("not direct")
            };
            assert_eq!(step["dependency"], provider);
            assert!(
                !arr(&step["uses"]).is_empty()
                    && arr(&step["uses"])
                        .iter()
                        .all(|u| u["reference"] == "Drv^out")
            );
            let d = s(&cat[name]);
            let deps = &data[base(d)]["inputs"]["drvs"];
            assert_eq!(deps[base(z)]["outputs"], json!(["out"]));
            let refs = strings(&info[outputs[d]]["references"]);
            for alternative in [standard, &shared] {
                let path = s(&alternative["zlib"]);
                assert_eq!(deps.get(base(path)).is_some(), path == z);
                assert_eq!(refs.contains(&outputs[path]), name == "libpng" && path == z)
            }
        }
    }
}

fn unified(cli: &Path, root: &Path) {
    let project = root.join("pkgs/main.nk");
    let cache = env::current_dir().unwrap().join("selected-cache");
    let selected = cmd!(cli, "add", &project, "--output", "tree")
        .env("XDG_CACHE_HOME", &cache)
        .env("NAKTAM_IMAGE_CACHE", "1")
        .json();
    assert_eq!(
        fs::read_dir(cache.join("naktam/images")).unwrap().count(),
        4
    );
    let exports = cmd!(cli, "add", &project, "--manifest", "software.lock").json();
    assert_eq!(exports["default"], exports["hello"]);
    assert_eq!(selected, json!({"tree":exports["tree"]}));
    assert_eq!(
        cmd!(cli, "add", project.with_file_name("tree.nk")).json(),
        json!({"default":exports["tree"]})
    );
    let mut direct = exports.clone();
    direct.as_object_mut().unwrap().remove("default");
    assert_eq!(obj(&direct).len(), 15);
    catalog::verify(&direct, root);
    let forward = |action| {
        cmd!(
            cli,
            action,
            store::forward(Path::new("."), Path::new("software.lock")),
            "--inputs",
            "software.lock"
        )
    };
    assert_eq!(forward("add").json(), exports);
    let output = |k| forward("build").args(["--output", k]).text();
    let tree = output("tree");
    assert!(
        cmd!(format!("{tree}/bin/tree"), "--version")
            .text()
            .to_lowercase()
            .contains("tree")
    );
    files(&tree, "share/man/man1/tree.1.gz");
    let products = build_cmd()
        .arg("--json")
        .args(obj(&direct).values().map(|d| format!("{}^out", s(d))))
        .json();
    for (k, paths) in [
        (
            "zlib",
            "include/zlib.h include/zconf.h lib/libz.a lib/libz.so",
        ),
        (
            "libpng",
            "include/png.h include/pnglibconf.h lib/libpng.so bin/pngfix",
        ),
        (
            "libdeflate",
            "lib/libdeflate.a lib/libdeflate.so bin/libdeflate-gunzip",
        ),
        ("libogg", "include/ogg/ogg.h lib/libogg.so"),
        (
            "libvorbis",
            "include/vorbis/codec.h lib/libvorbis.so lib/libvorbisenc.so lib/libvorbisfile.so",
        ),
        (
            "xxhash",
            "include/xxh3.h include/xxhash.h lib/libxxhash.so share/man/man1/xxhsum.1.gz",
        ),
    ] {
        files(&output(k), paths)
    }
    for (k, dep) in [("libpng", "zlib"), ("libvorbis", "libogg")] {
        assert_eq!(
            read(format!("{}/nix-support/propagated-build-inputs", output(k))).trim(),
            output(dep)
        )
    }
    preservation(cli, root, &exports);
    substitutions(cli, root, &exports);
    catalog::smoke(cli, &direct, &products, None, root)
}

pub fn run(task: &str, mut args: Args) {
    let cli = args.cli(false);
    args.done();
    let root = env::current_dir().unwrap();
    let tmp = tempdir().unwrap();
    env::set_current_dir(tmp.path()).unwrap();
    match task {
        "projects" => projects(&cli, &root),
        "libraries" => libraries(&cli, &root.join("pkgs")),
        "unified" => unified(&cli, &root),
        _ => unreachable!(),
    }
    env::set_current_dir(root).unwrap()
}
