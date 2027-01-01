//! Audit bootstrap identities before any realization, then benchmark the pinned catalogs.
use super::*;
mod smoke;

pub fn bootstrap_shell() -> PathBuf {
    let pins = interchange::pins("pkgs/naktam.lock");
    let drv = pins["bash"].strip_prefix("drv:").unwrap();
    build_cmd()
        .arg("--print-out-paths")
        .arg(format!("{drv}^out"))
        .text()
        .into()
}

pub fn build_cmd() -> Command {
    cmd!(
        "nix",
        "build",
        "--no-link",
        "--max-jobs",
        "4",
        "--cores",
        "3"
    )
}

pub fn records<I, T>(drvs: I) -> Value
where
    I: IntoIterator<Item = T>,
    T: AsRef<std::ffi::OsStr>,
{
    cmd!("nix", "derivation", "show").args(drvs).json()["derivations"].take()
}

fn values(v: &Value) -> impl Iterator<Item = &str> {
    obj(v).values().map(s)
}

fn names(v: &Value) -> BTreeSet<&str> {
    obj(v).keys().map(String::as_str).collect()
}

fn runtime(rt: &Value, pins: &Value) {
    let providers = records(values(pins));
    let edges = &rt["inputs"]["drvs"];
    assert_eq!(names(edges), values(pins).map(base).collect());
    assert!(rt["env"].get("stdenv").is_none());
    assert!(s(&rt["builder"]).ends_with("-naktam-builder"));
    assert_eq!(rt["env"]["PATH"], "");
    let mut roots = BTreeMap::new();
    for (k, pin) in obj(pins) {
        let key = base(s(pin));
        let output = if k == "xz" { "bin" } else { "out" };
        assert_eq!(edges[key]["outputs"], json!([output]));
        roots.insert(k.as_str(), s(&providers[key]["env"][output]));
    }
    let args = strings(&rt["args"]);
    let cc = roots["compiler"];
    let ld = roots["linker"];
    let libc = roots["libc"];
    assert_eq!(
        &args[..6],
        [
            format!("{cc}/bin/ld"),
            format!("{ld}/bin/ld"),
            format!("{cc}/nix-support/orig-libc"),
            libc.to_owned(),
            format!("{ld}/nix-support/orig-libc"),
            libc.to_owned()
        ]
    );
    let mut tools = vec![];
    let mut helpers = vec![];
    for pair in args[6..].chunks(2) {
        let [dest, src] = pair else {
            panic!("missing source")
        };
        assert_eq!(base(dest), base(src));
        match base(dest.rsplit_once('/').unwrap().0) {
            "tools" => tools.push(*src),
            "checks" => helpers.push(*src),
            _ => panic!("unexpected destination: {dest}"),
        }
    }
    let manifest = |groups: &[(&str, &str)]| {
        let mut result = vec![];
        for &(key, group) in groups {
            for name in group.split_whitespace() {
                result.push(format!("{}/bin/{name}", roots[key]))
            }
        }
        result.sort();
        result
    };
    tools.sort();
    helpers.sort();
    assert_eq!(
        helpers,
        manifest(&[
            ("bash", "bash"),
            ("filesystem", "cat cp date dd mkdir mv rm sort touch tr wc"),
            ("diffutils", "cmp diff"),
            ("checkGrep", "grep")
        ])
    );
    assert_eq!(
        tools,
        manifest(&[
            ("compiler", "cc gcc c++"),
            ("linker", "ar strip ld"),
            ("filesystem", "mkdir"),
            ("diffutils", "cmp"),
            ("archive", "tar"),
            ("gzip", "gzip"),
            ("xz", "xz"),
            ("gawk", "gawk")
        ])
    );
}

struct Tree {
    drv: String,
    path: String,
    hash: String,
}

fn audit(direct: &Value, upstream: Option<&Value>, pins: &Value) -> Vec<Tree> {
    let data = records(values(direct));
    let deps = obj(&data)
        .values()
        .flat_map(|d| names(&d["inputs"]["drvs"]))
        .collect::<BTreeSet<_>>();
    let inputs = records(deps.iter().map(|d| format!("/nix/store/{d}")));
    let runtimes = names(&inputs)
        .into_iter()
        .filter(|p| p.ends_with("-naktam-runtime.drv"))
        .collect::<Vec<_>>();
    let [runtime_key] = runtimes[..] else {
        panic!("expected one runtime")
    };
    let rt = &inputs[runtime_key];
    runtime(rt, pins);
    let mut external = deps;
    external.remove(runtime_key);
    external.retain(|key| data.get(key).is_none());
    let mut trees = vec![];
    let key = |k: &str| base(s(&direct[k]));
    let seeds = ["bzip2", "patchelf"];
    for name in names(direct) {
        let d = &data[key(name)];
        let edges = names(&d["inputs"]["drvs"]);
        let fetches = edges
            .iter()
            .copied()
            .filter(|k| inputs[*k]["builder"] == "builtin:fetchurl")
            .collect::<Vec<_>>();
        let [fetch] = fetches[..] else {
            panic!("{name}: expected one native fetcher")
        };
        external.remove(fetch);
        let src = s(&inputs[fetch]["env"]["out"]);
        let args = strings(&d["args"]);
        assert!(args.contains(&src));
        if let Some(up) = upstream {
            let pin = &up[name];
            if pin["outputHashMode"] == "recursive" {
                trees.push(Tree {
                    drv: format!("/nix/store/{fetch}"),
                    path: src.into(),
                    hash: s(&pin["outputHash"]).into(),
                })
            } else {
                assert_eq!(src, pin["path"], "{name}")
            }
        }
        let builder = s(&d["builder"]);
        assert!(builder.ends_with("-naktam-builder"));
        assert_eq!(d["inputs"]["srcs"], json!([base(builder)]));
        let stage = seeds.iter().position(|k| *k == name).unwrap_or(2);
        let mut path = vec![];
        for (i, k) in seeds.iter().enumerate().rev() {
            assert_eq!(edges.contains(key(k)), i < stage);
            if i < stage {
                path.push(format!("{}/bin", s(&data[key(k)]["env"]["out"])))
            }
        }
        path.push(format!("{}/tools", s(&rt["env"]["out"])));
        assert_eq!(d["env"]["PATH"], path.join(":"));
        assert!(args.contains(&"SOURCE_DATE_EPOCH=315532800"));
        for wrapper in ["CC", "BINTOOLS"] {
            assert!(args.contains(
                &format!("NIX_{wrapper}_WRAPPER_TARGET_HOST_x86_64_unknown_linux_gnu=1").as_str()
            ))
        }
        for (k, pin) in obj(pins) {
            assert_eq!(edges.contains(base(s(pin))), name == "gnum4" && k == "bash")
        }
    }
    for (name, dep) in [
        ("ed", "lzip"),
        ("ed", "gnused"),
        ("libpng", "zlib"),
        ("libvorbis", "libogg"),
    ] {
        assert!(data[key(name)]["inputs"]["drvs"].get(key(dep)).is_some())
    }
    assert!(
        strings(&data[key("ed")]["args"]).contains(
            &format!(
                "--use-compress-program={}/bin/lzip",
                s(&data[key("lzip")]["env"]["out"])
            )
            .as_str()
        )
    );
    assert_eq!(external, BTreeSet::from([base(s(&pins["bash"]))]));
    trees
}

pub fn verify(direct: &Value, root: &Path) {
    let mut pins = json!({});
    for (k, v) in interchange::pins(root.join("pkgs/naktam.lock")) {
        pins[k] = json!(v.strip_prefix("drv:").unwrap())
    }
    audit(direct, None, &pins);
}

fn measure(label: &str, c: &mut Command, runs: usize) {
    let mut times = vec![];
    for _ in 0..runs {
        let t = Instant::now();
        c.checked();
        times.push(t.elapsed().as_secs_f64())
    }
    println!("{label:34} {:8.3} s (n={runs})", median(times))
}

fn eval(expr: &str) -> Command {
    let mut c = cmd!(
        "nix",
        "eval",
        "--offline",
        "--impure",
        "--json",
        "--expr",
        expr
    );
    c.current_dir("pkgs");
    c
}

pub fn run(mut a: Args) {
    let lock = a.flag("--lock");
    let verify = a.flag("--verify");
    let rebuild = a.flag("--rebuild");
    assert!(
        [lock, verify, rebuild].into_iter().filter(|x| *x).count() <= 1,
        "select only one catalog mode"
    );
    let cli = a.cli(true);
    a.done();
    let archive = cmd!(
        "nix",
        "flake",
        "archive",
        "--json",
        "--no-write-lock-file",
        "."
    )
    .json();
    let source = s(&archive["inputs"]["nixpkgs"]["path"]);
    let set =
        format!("import {source} {{ system = \"x86_64-linux\"; config = {{}}; overlays = []; }}");
    let prelude = format!("let pkgs = {set}; inputs = import ./inputs.nix pkgs; in ");
    let prefix = format!("{prelude}builtins.mapAttrs (_: p: p.drvPath) ");
    let pins = eval(&format!("{prefix}inputs")).json();
    let bindings = obj(&pins)
        .iter()
        .map(|(k, v)| format!("{k}={}", s(v)))
        .collect::<Vec<_>>();
    if lock {
        cmd!(&cli, "lock")
            .args(&bindings)
            .current_dir("pkgs")
            .pass();
        return;
    }
    let expected = std::iter::once("# naktam.lock v2".into())
        .chain(bindings.iter().map(|p| p.replacen('=', "=drv:", 1)))
        .collect::<Vec<_>>();
    assert_eq!(
        read("pkgs/naktam.lock").lines().collect::<Vec<_>>(),
        expected,
        "stale lock; review recipes before using --lock"
    );
    let mut direct = cmd!(&cli, "add").current_dir("pkgs").json();
    assert_eq!(
        cmd!(&cli, "add", "main.nk")
            .current_dir("pkgs")
            .args(&bindings)
            .env("NAKTAM_IMAGE_CACHE", "0")
            .json(),
        direct
    );
    for name in ["tree", "zlib"] {
        assert_eq!(
            cmd!(&cli, "add", format!("{name}.nk"))
                .current_dir("pkgs")
                .args(&bindings)
                .json(),
            json!({"default":direct[name]})
        )
    }
    assert_eq!(
        direct.as_object_mut().unwrap().remove("default").unwrap(),
        direct["hello"]
    );
    let list = names(&direct)
        .into_iter()
        .map(|name| json!(name).to_string())
        .collect::<Vec<_>>()
        .join(" ");
    let selection = format!(
        r#"(pkgs.lib.genAttrs [ {list} ] (name: if name == "libpng" then pkgs.libpng.override {{ apngSupport = false; }} else pkgs.${{name}}))"#
    );
    let sources = eval(&format!(
        "{prelude}builtins.mapAttrs (_: p: {{ path = p.src.outPath; inherit (p.src) outputHashMode outputHash; }}) {selection}"
    )).json();
    let trees = audit(&direct, Some(&sources), &pins);
    let mut upstream = eval(&format!("{prefix}{selection}"));
    let native = upstream.json();
    for (name, d) in obj(&direct) {
        assert_ne!(*d, native[name]);
        assert_eq!(
            s(d).split_once('-').unwrap().1,
            s(&native[name]).split_once('-').unwrap().1
        )
    }
    println!(
        "{} packages, {} bootstrap inputs, {} flat sources verified",
        obj(&direct).len(),
        bindings.len(),
        obj(&direct).len() - trees.len()
    );
    if verify {
        return;
    }
    let port = values(&direct)
        .map(|p| format!("{p}^out"))
        .collect::<Vec<_>>();
    let original = values(&native)
        .map(|p| format!("{p}^*"))
        .collect::<Vec<_>>();
    let results = build_cmd().arg("--json").args(&port).json();
    if !trees.is_empty() {
        build_cmd()
            .args(trees.iter().map(|t| format!("{}^out", t.drv)))
            .pass()
    }
    for t in trees {
        let tmp = tempdir().unwrap();
        cmd!("tar", "--no-same-owner", "-xf", t.path, "-C", tmp.path()).pass();
        let mut entries = fs::read_dir(tmp.path()).unwrap();
        let root = entries.next().unwrap().unwrap().path();
        assert!(entries.next().is_none());
        assert_eq!(cmd!("nix", "hash", "path", root).text(), t.hash)
    }
    let cmake = eval(&format!("{prelude}pkgs.cmake.drvPath")).json();
    smoke(
        &cli,
        &direct,
        &results,
        Some(s(&cmake)),
        &env::current_dir().unwrap(),
    );
    build_cmd().args(&original).checked();
    if rebuild {
        let data = records(values(&direct).chain(values(&native)));
        let mut deps = BTreeSet::new();
        for d in obj(&data).values() {
            for (drv, edge) in obj(&d["inputs"]["drvs"]) {
                deps.insert(format!(
                    "/nix/store/{drv}^{}",
                    strings(&edge["outputs"]).join(",")
                ));
            }
        }
        build_cmd().args(deps).checked();
    }
    println!(
        "{} | median, 4 jobs × 3 cores",
        cmd!("nix", "--version").text()
    );
    let cache = tempdir().unwrap();
    let fresh = |action, enabled| {
        let mut c = cmd!(&cli, action);
        c.current_dir("pkgs")
            .env("XDG_CACHE_HOME", cache.path())
            .env("NAKTAM_IMAGE_CACHE", enabled);
        c
    };
    measure("Naktam check", cmd!(&cli, "check").current_dir("pkgs"), 5);
    measure("Naktam graph, no image cache", &mut fresh("graph", "0"), 5);
    measure("Naktam add, cold images", &mut fresh("add", "1"), 1);
    assert!(cache.path().join("naktam/images").is_dir());
    measure("Naktam add, warm images", &mut fresh("add", "1"), 5);
    measure(
        "Naktam add, warm index",
        cmd!(&cli, "add").current_dir("pkgs"),
        5,
    );
    measure("Nix eval upstream drvPaths", &mut upstream, 5);
    let tmp = tempdir().unwrap();
    measure(
        "Naktam warm build ed",
        cmd!(
            &cli,
            "build",
            Path::new("pkgs/main.nk").canonicalize().unwrap(),
            "--output",
            "ed"
        )
        .current_dir(tmp.path()),
        5,
    );
    measure(
        "upstream warm build ed",
        cmd!(
            "nix",
            "build",
            "--offline",
            "--impure",
            "--expr",
            format!("({set}).ed")
        )
        .current_dir(tmp.path()),
        5,
    );
    for (label, targets) in [("Naktam", port), ("upstream", original)] {
        measure(
            &format!("{label} warm store, by drv"),
            build_cmd().arg("--offline").args(&targets),
            5,
        );
        if rebuild {
            measure(
                &format!("{label} source rebuild, by drv"),
                build_cmd().args(["--offline", "--rebuild"]).args(&targets),
                1,
            )
        }
    }
}

pub fn smoke(cli: &Path, direct: &Value, results: &Value, cmake: Option<&str>, root: &Path) {
    let tmp = tempdir().unwrap();
    let mut packages = BTreeMap::new();
    let paths = arr(results)
        .iter()
        .map(|v| (s(&v["drvPath"]), s(&v["outputs"]["out"])))
        .collect::<BTreeMap<_, _>>();
    for name in std::iter::once("default").chain(names(direct)) {
        let key = if name == "default" { "hello" } else { name };
        let path = paths[s(&direct[key])];
        let mut c = cmd!(cli, "build", root.join("pkgs/main.nk"));
        if name != "default" {
            c.args(["--output", name]);
            packages.insert(name, path);
        }
        assert_eq!(c.current_dir(tmp.path()).text(), path);
        assert_eq!(
            tmp.path().join("result").canonicalize().unwrap(),
            Path::new(path)
        );
    }
    let records = records(values(direct));
    assert_eq!(obj(&records).len(), obj(direct).len());
    for record in obj(&records).values() {
        let builder = s(&record["builder"]);
        assert!(builder.ends_with("-builder"));
        let elf = cmd!("readelf", "-W", "-h", "-l", "-d", builder).text();
        assert!(
            elf.contains("DYN")
                && elf.contains("GNU_STACK")
                && !["INTERP", "NEEDED", "RWE"].iter().any(|k| elf.contains(k))
        )
    }
    let tree = Path::new(paths[s(&direct["tree"])]).join("bin");
    assert_eq!(
        cmd!(tree.join("tree"), "-J", "--noreport", &tree).json()[0]["contents"],
        json!([{"type":"file","name":"tree"}])
    );
    let cmake = cmake.map(|d| {
        let out = build_cmd()
            .args(["--print-out-paths", &format!("{d}^out")])
            .text();
        Path::new(&out).join("bin/cmake")
    });
    smoke::run(
        &packages,
        tmp.path(),
        &root.join("tests/catalog"),
        cmake.as_deref(),
    );
}
