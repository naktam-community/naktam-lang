use super::*;
use interchange::{edges, symbols};
use std::os::unix::fs::symlink;

fn fixture(name: &str) -> String {
    env::current_dir()
        .unwrap()
        .join(format!("tests/build/{name}.nk"))
        .display()
        .to_string()
}

fn snapshot(c: &Store, name: &str, data: &[u8]) -> String {
    c.put(name, data);
    let pin = format!("store:{}", c.add(name));
    c.call(&[
        "add",
        &fixture("snapshot"),
        &format!("source={pin}"),
        "--manifest",
        "targets.lock",
    ]);
    let manifest = c.artifact(&c.forward("build", "targets.lock", &["--output", "manifest"]));
    let exports = c.register(&manifest);
    assert_eq!(exports["source"], pin);
    let d = drv(&exports["default"]);
    assert!(d.ends_with(".drv"));
    let writer = c.show(d);
    assert_eq!(
        writer["inputs"],
        json!({"drvs":{},"srcs":[base(s(&writer["builder"]))]})
    );
    assert_eq!(writer["args"], json!([]));
    assert_eq!(writer["env"]["passAsFile"], "naktamData");
    let output = c.forward("build", &manifest, &[]);
    assert_eq!(fs::read(c.artifact(&output)).unwrap(), data);
    assert_eq!(
        edges(&c.show(drv(&exports["label"]))["inputs"]),
        BTreeMap::from([(base(d), BTreeSet::from(["out"]))])
    );
    assert_eq!(
        c.file(&c.forward("build", &manifest, &["--output", "label"])),
        format!("snapshot:{output}")
    );
    s(&exports["default"]).into()
}

fn members(c: &Store) {
    snapshot(c, "empty", &[]);
    snapshot(c, "small", b"\0\xff\x80\0");
    let mut data = (0..=255u8).collect::<Vec<_>>().repeat(4608);
    let saved = snapshot(c, "first", &data);
    assert_eq!(snapshot(c, "second", &data), saved);
    *data.last_mut().unwrap() = 0;
    assert_ne!(snapshot(c, "first", &data), saved);
    *data.last_mut().unwrap() = 255;
    let tree = c.dir.join("members");
    let sub = tree.join("include");
    fs::create_dir_all(&sub).unwrap();
    let file = sub.join("data.bin");
    write(&file, data);
    let member = fixture("member");
    let pin = || format!("tree=store:{}", c.add(&tree));
    c.call(&["add", &member, &pin(), "--manifest", "targets.lock"]);
    let path = c.physical(&c.forward("build", "targets.lock", &["--output", "manifest"]));
    assert!(!path.is_symlink());
    assert_eq!(c.register(path), json!({"default":saved}));
    let src = read(&member);
    c.put("other.nk", src.replace("data.bin", "absent.bin"));
    let missing = "expected regular member file";
    c.fail(&["build", "other.nk", &pin()], missing);
    c.put(
        "dynamic-member.nk",
        src.replace("!{", r#"!{ filename : Object.StoreRef = "name","#)
            .replace("bytes <-", "name <- readText (refStore filename); bytes <-")
            .replace(r#"["include", "data.bin"]"#, "[name]"),
    );
    for (name, reason) in [
        ("include/data.bin", "invalid member component"),
        ("include", missing),
    ] {
        c.fail(
            &["build", "dynamic-member.nk", &pin(), &c.pin("name", name)],
            reason,
        )
    }
    fs::rename(&file, sub.join("real")).unwrap();
    symlink("real", &file).unwrap();
    c.fail(&["build", &member, &pin()], missing);
    fs::remove_file(&file).unwrap();
    fs::rename(sub.join("real"), file).unwrap();
    fs::rename(&sub, tree.join("dir")).unwrap();
    symlink("dir", sub).unwrap();
    c.fail(&["build", &member, &pin()], "expected member directory");
}

fn pins(c: &Store, path: &str, bindings: &[String]) {
    c.put(path, format!("# naktam.lock v2\n{}\n", bindings.join("\n")))
}

fn register(c: &Store, entry: &str, inputs: &str) -> Value {
    c.json(&[
        "add",
        entry,
        "--inputs",
        inputs,
        "--manifest",
        "projection.lock",
    ])["manifest"]
        .take()
}

fn selected(c: &Store) -> Value {
    c.register(c.artifact(&c.forward("build", "projection.lock", &["--output", "manifest"])))
}

fn projection(c: &Store, original: &[String], before: &Value, after: &Value) {
    c.put("direct.nk", DIRECT);
    c.put("bound.nk", BOUND);
    let generator = register(c, "direct.nk", "original.lock");
    assert_eq!(register(c, "bound.nk", "original.lock"), generator);
    assert_eq!(register(c, "direct.nk", "modified.lock"), generator);
    assert_eq!(selected(c), json!({"default":&original[3][2..]}));
    let mut changed = original.to_vec();
    changed[3] = original[2].replacen("b=", "c=", 1);
    pins(c, "redirect.lock", &changed);
    assert_ne!(register(c, "direct.nk", "redirect.lock"), generator);
    c.put("selector.nk", SELECTOR);
    let selector = c.json(&["add", "selector.nk"]);
    for (name, objects) in [("first.lock", before), ("second.lock", after)] {
        let mut values = ["A", "B", "C"]
            .map(|k| {
                format!(
                    "{}=drv:{}",
                    k.to_lowercase(),
                    s(&objects[format!("object-{k}")])
                )
            })
            .to_vec();
        values.push(format!(
            "selector={}",
            s(&selector["default"]).trim_end_matches("^out")
        ));
        pins(c, name, &values)
    }
    let lookup = |path| register(c, "lookup.nk", path);
    c.put("lookup.nk", LOOKUP);
    assert_eq!(lookup("first.lock"), lookup("second.lock"));
    let mut expected =
        json!({"default":before["object-C"],"hit":before["object-C"],"miss":before["object-A"]});
    assert_eq!(selected(c), expected);
    c.put("lookup.nk", LOOKUP.replace("default = c", REPLACE));
    assert_ne!(lookup("first.lock"), lookup("second.lock"));
    expected["default"] = after["object-B"].clone();
    expected["replaced"] = before["object-A"].clone();
    assert_eq!(selected(c), expected);
}

fn clients(c: &Store, cc: &str, bash: &str) {
    let mut inputs = vec![format!("cc=store:{cc}")];
    for k in ["A", "B", "C"] {
        inputs.push(format!(
            "{}=store:{}",
            k.to_lowercase(),
            c.add(c.project.join(format!("src/{k}.c")))
        ))
    }
    let entry = c.entry("files");
    let add = |bindings: &[String]| c.cmd(c.cli, &["add", &entry]).args(bindings).json();
    pins(c, "original.lock", &inputs);
    let before = add(&inputs);
    let mut updated = inputs.clone();
    c.put("B.c", "int module_B(void) { return 123; }");
    updated[2] = format!("b=store:{}", c.add("B.c"));
    let after = add(&updated);
    pins(c, "modified.lock", &updated);
    let report = c.json(&[
        "diff",
        &entry,
        &entry,
        "--left-inputs",
        "original.lock",
        "--right-inputs",
        "modified.lock",
        "--json",
    ]);
    assert!(obj(&report["inputs"]).keys().eq(["b"]));
    assert!(
        obj(&before).keys().eq(obj(&after).keys())
            && obj(&before).keys().eq(obj(&report["exports"]).keys())
    );
    for k in obj(&before).keys() {
        let changed = matches!(k.as_str(), "default" | "object-B");
        assert_eq!(before[k] != after[k], changed);
        assert_eq!(report["exports"][k]["status"] != "unchanged", changed)
    }
    assert_eq!(
        report["exports"]["default"]["path"],
        json!(["object-B", "input b"])
    );
    symbols(
        &c.artifact(&c.cmd(c.cli, &["build", &entry]).args(&updated).text()),
        &[("module_B", Some(123))],
    );
    projection(c, &inputs, &before, &after);
    let client = c.add(c.project.join("client.c"));
    for name in ["Library.nk", "client.nk"] {
        fs::copy(c.project.join(name), c.dir.join(name)).unwrap();
    }
    for policy in ["split", "independent"] {
        let split = policy == "split";
        let mut previous: Option<(Value, Value)> = None;
        for (bindings, objects, expected) in [(&inputs, &before, 198), (&updated, &after, 255)] {
            let mut provider = c.cmd(c.cli, &["add", &c.entry(policy)]);
            provider
                .args(bindings)
                .arg(format!("client=store:{client}"));
            if split {
                provider.arg(format!("shell=store:{bash}"));
            }
            let api = provider.args(["--manifest", "library.lock"]).json();
            assert_eq!(api["cc"], format!("store:{cc}"));
            assert_eq!(api["client"], format!("store:{client}"));
            let (header, key) = s(&api["headers"])
                .trim_start_matches("drv:")
                .split_once('^')
                .unwrap();
            let runtime = drv(&api["runtime"]);
            assert_eq!(key, if split { "dev" } else { "out" });
            assert_eq!(header == runtime, split);
            let keys = ["object-A", "object-B", "object-C"];
            assert_eq!(
                edges(&c.show(runtime)["inputs"]),
                keys.map(|k| (base(s(&objects[k])), BTreeSet::from(["out"])))
                    .into()
            );
            if !split {
                assert_eq!(runtime, objects["default"])
            }
            let app = c.json(&["add", "client.nk", "--inputs", "library.lock"]);
            let object = s(&app["object"]);
            assert_eq!(
                edges(&c.show(object)["inputs"]),
                BTreeMap::from([(base(header), BTreeSet::from([key]))])
            );
            assert_eq!(
                edges(&c.show(s(&app["default"]))["inputs"]),
                BTreeMap::from([
                    (base(runtime), BTreeSet::from(["out"])),
                    (base(object), BTreeSet::from(["out"]))
                ])
            );
            c.built.borrow_mut().clear();
            let path = c.call(&[
                "build",
                "client.nk",
                "--inputs",
                "library.lock",
                "--output",
                "run",
            ]);
            assert_eq!(c.file(&path), format!("{expected}\n"));
            let built = c.built.take();
            let select = |name| c.forward("build", "library.lock", &["--output", name]);
            let dev = select("headers");
            assert_eq!(
                c.file(&dev),
                "int module_A(void);\nint module_B(void);\nint module_C(void);\n"
            );
            let exe = c.call(&["build", "client.nk", "--inputs", "library.lock"]);
            let closure = c.nix(&["path-info", "--recursive", &exe]);
            let lib = select("runtime");
            assert!(closure.lines().any(|p| p == lib) && !closure.lines().any(|p| p == dev));
            if let Some((old_api, old_app)) = previous {
                assert_ne!(api["runtime"], old_api["runtime"]);
                assert_ne!(app["default"], old_app["default"]);
                assert_eq!(api["headers"] == old_api["headers"], !split);
                assert_eq!(app["object"] == old_app["object"], !split);
                if c.fresh {
                    assert!(built.iter().any(|p| p == &app["default"]));
                    assert_eq!(built.iter().any(|p| p == object), split)
                }
            }
            previous = Some((api, app));
        }
    }
}

fn discovery(c: &Store, cc: &str, sources: &str, known: &Value) {
    let bin = c.dir.join("bin");
    fs::create_dir(&bin).unwrap();
    symlink(&c.client, bin.join("nix")).unwrap();
    let entry = c.entry("main");
    let mut old: Option<Value> = None;
    for names in ["ABC", "AC"] {
        let text = names.chars().map(|k| format!("{k}\n")).collect::<String>();
        let bindings = [
            format!("cc=store:{cc}"),
            format!("sources=store:{sources}"),
            c.pin("modules", text),
        ];
        let project = |action| {
            let mut cmd = c.cmd(c.cli, &[action, &entry]);
            cmd.args(&bindings);
            cmd
        };
        let graph = project("graph").json();
        assert_eq!(
            graph["deferred"]["ReadBytes"]["Selected"]["drv"],
            json!({"Node":0})
        );
        assert_eq!(graph["outputs"], json!({}));
        assert_eq!(arr(&graph["nodes"]).len(), 1);
        pins(c, &format!("{names}.lock"), &bindings);
        if old.is_some() {
            let r = c.json(&[
                "diff",
                &entry,
                &entry,
                "--left-inputs",
                "ABC.lock",
                "--right-inputs",
                "AC.lock",
                "--json",
            ]);
            assert!(obj(&r["inputs"]).keys().eq(["modules"]));
            assert_eq!(r["deferred"]["exports"], "unresolved");
            assert_eq!(r["exports"], json!({}));
            assert_eq!(r["deferred"]["frontier"]["status"], "transitively_affected")
        }
        let linked = c.artifact(&project("build").text());
        symbols(
            &linked,
            &[
                ("module_A", Some(65)),
                ("module_B", names.contains('B').then_some(66)),
                ("module_C", Some(67)),
            ],
        );
        let targets = project("add")
            .args(["--manifest", "targets.lock"])
            .env("PATH", &bin)
            .env("NAKTAM_IMAGE_CACHE", "0")
            .json();
        let target = drv(&targets["manifest"]);
        assert!(target.ends_with(".drv^out"));
        let g = c.show(target.split('^').next().unwrap());
        assert_eq!(g["env"]["naktamClient"], json!(c.client));
        assert!(g["env"].get("naktamLibraries").is_none());
        assert!(
            fs::read(c.artifact(s(&g["builder"])))
                .unwrap()
                .starts_with(b"\x7fELF")
        );
        assert_eq!(c.register("targets.lock"), targets);
        let manifest = c.artifact(&c.call(&["build", "copy.nk", "--inputs", "targets.lock"]));
        let exports = c.register(&manifest);
        assert_eq!(obj(&exports).len(), names.len() + 2);
        assert!(drv(&exports["index"]).ends_with(".drv"));
        assert_eq!(c.artifact(&c.forward("build", manifest, &[])), linked);
        let deps = &c.show(s(&exports["default"]))["inputs"]["drvs"];
        assert_eq!(obj(deps).len(), names.len());
        if names == "ABC" {
            assert_eq!(*deps, c.show(s(&known["default"]))["inputs"]["drvs"])
        }
        for k in names.chars() {
            let key = format!("object-{k}");
            let path = s(&exports[&key]);
            assert_eq!(c.show(path)["name"], format!("compile-{k}"));
            assert_eq!(deps[base(path)]["outputs"], json!(["out"]));
            assert_eq!(path, old.as_ref().unwrap_or(known)[key])
        }
        if let Some(prev) = old {
            for key in ["index", "default"] {
                assert_ne!(prev[key], exports[key])
            }
        }
        old = Some(exports)
    }
}

const COPY: &str = r#"!{ Object = "Std/Object.nk", manifest : Object.StoreRef = "manifest" } main = bind (store (readText (refStore manifest))) (r => pure { default = refStore r })
"#;
const DIRECT: &str = r#"!{ Object = "Std/Object.nk", a : Object.StoreRef = "a", c : Object.StoreRef = "c" } main = { _ <- readText (refStore a); pure { default = c } }
"#;
const BOUND: &str = r#"!{ Object = "Std/Object.nk", a : Object.StoreRef = "a", c : Object.StoreRef = "c" } main = { alias = c; _ <- readText (refStore a); pure { default = alias } }
"#;
const SELECTOR: &str = r#"main = { r <- store (pure "b"); pure { default = refStore r } }
"#;
const LOOKUP: &str = r#"!{ Object = "Std/Object.nk", a : Object.ProducerRef = "a", b : Object.ProducerRef = "b", c : Object.ProducerRef = "c", selector : Object.ProducerRef = "selector" }
main = {
  key <- readText (output selector "out");
  lookup = (name : Text) => (\{ True => Just c; False => Nothing; }) (name == "c");
  pure { default = c, hit = foldMaybe a (d => d) (lookup "c"), miss = foldMaybe a (d => d) (lookup "missing") }
}"#;
const REPLACE: &str = r#"default = (\{ True => b; False => a; }) (key == "b"),
         replaced = (override { a, b, c } { c = a }).c"#;
const INLINE: &str = r#"!{ Object = "Std/Object.nk", pair : Object.ProducerRef = "pair" }
main = {
  key <- readText (output pair "dev");
  pure { default = output pair "dev" }
}"#;
const ALIAS: &str = r#"!{ Object = "Std/Object.nk", pair : Object.ProducerRef = "pair" } main = { dev = output pair "dev"; _ <- readText dev; pure { default = dev } }"#;
const VIEWS: &str = r#"!{ Object = "Std/Object.nk" }
select : Text -> Object.ProducerRef -> Object.Store
select = name => d => output d name
headers : Object.ProducerRef -> Object.Store
headers = select "dev"
{ headers, select }
"#;
const TRANSPORT: &str = r#"!{ Object = "Std/Object.nk", pair : Object.ProducerRef = "pair" }
same : (d : Object.ProducerRef) -> d === d
same = d => Refl
sibling : @{d : Object.ProducerRef} -> Object.Store -> Object.Store
sibling = ignored => output d "out"
main = {
  d = pair;
  dev = output d "dev";
  _ <- readText dev;
  move = transport (d => Object.Store) (sym (same pair));
  both <- independent (pure (move dev)) (pure (sibling @{d} dev));
  pure { default = both.first, sibling = both.second }
}"#;
const SIBLING: &str = r#"
    default = (\{ True => V.headers pair; False => V.select "absent" pair; }) (key == "B"),
    sibling = V.select ((\{ True => "out"; False => "dev"; }) (key == "B")) pair"#;
fn sole(v: &Value) -> &str {
    assert_eq!(obj(v).len(), 1);
    obj(v).keys().next().unwrap()
}

fn resume(
    c: &Store,
    src: &str,
    entry: &str,
    count: usize,
    expected: &str,
    extra: &[&str],
) -> Value {
    let batch = c
        .cmd(
            c.cli,
            &["add", &fixture(entry), &format!("input=store:{src}")],
        )
        .args(extra)
        .args(["--manifest", "batch.lock"])
        .json();
    let mut path = c.physical(&c.forward("build", "batch.lock", &["--output", "manifest"]));
    for _ in 0..count {
        path = c.physical(fs::read_link(path).unwrap().to_str().unwrap())
    }
    assert!(!path.is_symlink(), "independent reads resumed separately");
    assert_eq!(c.file(&c.forward("build", path, &[])), expected);
    let selector = c.nix(&[
        "build",
        "--no-link",
        "--print-out-paths",
        drv(&batch["manifest"]),
    ]);
    let d = c.show(&selector);
    c.show(&format!("/nix/store/{}", sole(&d["inputs"]["drvs"])))
}

fn waits(v: &Value) -> Vec<&str> {
    let mut names = obj(&v["env"])
        .iter()
        .filter(|(k, _)| k.starts_with("naktamWait"))
        .map(|(_, v)| s(v).split_whitespace().next().unwrap())
        .collect::<Vec<_>>();
    names.sort();
    names
}

fn continuations(c: &Store, bash: &str) {
    c.call(&["native", &fixture("dual"), "--output", "dual"]);
    let builder = format!("builder=store:{}", c.add("dual"));
    c.put("modules.txt", "pair");
    let src = c.add("modules.txt");
    let input = format!("input=store:{src}");
    let shell = format!("shell=store:{bash}");
    let r = resume(c, &src, "member-tree", 1, "secondfirst", &[]);
    let d = sole(&r["inputs"]["drvs"]);
    assert!(d.ends_with("-pair.drv"));
    assert_eq!(waits(&r), [format!("drv:/nix/store/{d}^out")]);
    let r = resume(c, &src, "batch", 2, "combined:BAB", &[&builder]);
    let d = sole(&r["inputs"]["drvs"]);
    assert_eq!(r["inputs"]["drvs"][d]["outputs"], json!(["dev", "out"]));
    let pair = format!("drv:/nix/store/{d}");
    let dev = format!("{pair}^dev");
    let out = format!("{pair}^out");
    assert_eq!(waits(&r), [&dev, &out]);
    let snapshot = c.json(&[
        "add",
        &fixture("snapshot"),
        &format!("source=store:{src}"),
        "--output",
        "default",
    ]);
    let recursive = s(&snapshot["default"]);
    assert!(recursive.ends_with(".drv^out^out"));
    for (selection, text) in [(dev.as_str(), "B"), (recursive, "pair")] {
        let file = format!("file={selection}");
        let expected = format!("pair:{text}");
        let r = resume(c, &src, "late-import", 1, &expected, &[&shell, &file]);
        let root = base(selection.split('^').next().unwrap());
        assert!(strings(&r["inputs"]["srcs"]).contains(&root));
        assert_eq!(
            s(&r["env"]["naktamWait0"]).split_whitespace().next(),
            Some(selection)
        );
        let edge = &r["inputs"]["drvs"][root];
        if selection == recursive {
            assert_eq!(edge["outputs"], json!([]));
            assert_eq!(edge["dynamicOutputs"]["out"]["outputs"], json!(["out"]))
        } else {
            assert_eq!(edge["outputs"], json!(["dev"]));
            let refs = obj(&r["env"])
                .iter()
                .filter(|(k, _)| k.starts_with("naktamRef"))
                .collect::<Vec<_>>();
            assert_eq!(refs.len(), 1);
            let fields = s(refs[0].1).split(' ').collect::<Vec<_>>();
            assert_eq!(fields.len(), 4);
            assert_eq!(fields[1..3], ["", "dev"])
        }
        let g = c.json(&[
            "add",
            &fixture("late-workspace"),
            &input,
            &shell,
            &file,
            "--manifest",
            "projection.lock",
        ]);
        assert!(
            edges(&c.show(drv(&g["manifest"]).split('^').next().unwrap())["inputs"]).is_empty()
        );
        let jobs = selected(c);
        for (key, n) in [("direct", 1), ("twice", 2)] {
            let path = drv(&jobs[key]);
            let inputs = &c.show(path)["inputs"];
            assert_eq!(inputs["drvs"], json!({(root):edge}));
            assert_eq!(
                strings(&inputs["srcs"]).contains(&base(&src)),
                key == "twice"
            );
            assert_eq!(
                c.file(&c.nix(&[
                    "build",
                    "--no-link",
                    "--print-out-paths",
                    &format!("{path}^out")
                ])),
                expected.repeat(n)
            )
        }
    }
    pins(c, "pair.lock", &[format!("pair={pair}")]);
    let reg = |entry| register(c, entry, "pair.lock");
    c.put("direct.nk", INLINE);
    c.put("bound.nk", ALIAS);
    c.put("Views.nk", VIEWS);
    let views = INLINE.replace("!{", r#"!{ V = "Views.nk","#);
    c.put(
        "viewed.nk",
        views.replace("output pair \"dev\"", "V.headers pair"),
    );
    let generator = reg("direct.nk");
    assert_eq!(generator, reg("bound.nk"));
    assert_eq!(generator, reg("viewed.nk"));
    c.put(
        "Views.nk",
        VIEWS.replace(
            "headers : Object.ProducerRef -> Object.Store",
            "Artifact : Type\nArtifact = Object.Store\nheaders : Object.ProducerRef -> Artifact",
        ),
    );
    assert_eq!(generator, reg("viewed.nk"));
    assert_eq!(selected(c), json!({"default":dev}));
    c.put("bound.nk", TRANSPORT);
    c.put(
        "viewed.nk",
        views.replace("default = output pair \"dev\"", SIBLING),
    );
    for entry in ["bound.nk", "viewed.nk"] {
        reg(entry);
        assert_eq!(selected(c), json!({"default":dev,"sibling":out}))
    }
    assert_eq!(
        c.file(&c.call(&["build", &fixture("named"), &input, &builder])),
        "header:B"
    );
    assert_eq!(
        c.file(&c.call(&["build", &fixture("nested"), &input])),
        "pairpair"
    );
    let name = c.dir.file_name().unwrap().to_str().unwrap();
    c.put("modules.txt", name);
    c.built.borrow_mut().clear();
    let path = c.call(&[
        "build",
        &fixture("effects"),
        &format!("input=store:{}", c.add("modules.txt")),
        &shell,
    ]);
    assert_eq!(c.file(&path), format!("!!{name}!{name}"));
    for effect in ["first-effect", "second-effect", "sibling-effect"] {
        assert_eq!(
            c.built
                .borrow()
                .iter()
                .filter(|p| p.ends_with(&format!("-{effect}.drv")))
                .count(),
            1
        )
    }
}

pub fn run(c: &Store, cc: &str, bash: &str) {
    let sources = c.add(c.project.join("src"));
    members(c);
    c.put("copy.nk", COPY);
    let entry = c.entry("static");
    let compiler = format!("cc=store:{cc}");
    let tree = format!("sources=store:{sources}");
    let graph = c.json(&["graph", &entry, &compiler, &tree]);
    assert!(graph.get("deferred").is_none());
    assert_eq!(arr(&graph["nodes"]).len(), 5);
    let known = c.json(&["add", &entry, &compiler, &tree]);
    symbols(
        &c.artifact(&c.call(&["build", &entry, &compiler, &tree])),
        &[
            ("module_A", Some(65)),
            ("module_B", Some(66)),
            ("module_C", Some(67)),
        ],
    );
    clients(c, cc, bash);
    discovery(c, cc, &sources, &known);
    continuations(c, bash);
    for malformed in ["", "A\nA", "A\n\nB", "../invalid\n", "-flag", "é"] {
        c.fail(
            &[
                "build",
                &c.entry("main"),
                &compiler,
                &tree,
                &c.pin("modules", malformed),
            ],
            "invalid module list",
        )
    }
}
