//! Store interchange without flake evaluation or a Nix expression evaluator.
use super::*;
use interchange::{edges, pins, symbols};

impl Project<'_> {
    fn example(&self, name: &str, dest: &str) {
        self.fixture(&format!("objects/{name}.nk"), dest)
    }
    fn manifest(&self, name: &str) -> BTreeMap<String, String> {
        pins(self.path(name))
    }
    fn same(&self, left: &str, right: &str) {
        assert_eq!(self.read(left), self.read(right), "{left} != {right}")
    }
    fn build_output(&self, file: &str, inputs: &str, key: &str) -> String {
        self.call(&["build", file, "--inputs", inputs, "--output", key])
    }
    fn show(&self, drv: &str) -> Value {
        self.nix(&["derivation", "show", drv]).json()["derivations"][base(drv)].take()
    }
}
fn contents(file: impl AsRef<Path>) -> String {
    read(file).trim_end_matches('\n').to_owned()
}

fn native(p: &Project) {
    let main = absolute("examples/main.nk");
    p.call(&["check", &main]);
    p.call(&["graph", &main]);
    assert_eq!(contents(p.call(&["build", &main])), "Hello, world!");
    let workspace = p.call(&["build", &absolute("examples/workspace.nk")]);
    assert_eq!(
        contents(Path::new(&workspace).join("greeting.txt")),
        "Captured: Hello, world!"
    );
    // Forwarding the producer must yield the exact executable extracted offline.
    let native = absolute("examples/native.nk");
    p.call(&["native", &native, "--output", "hello-native"]);
    let original = p.call(&["add", &native, "--manifest", "native.lock"]);
    p.example("forward", "forward.nk");
    assert_eq!(
        p.call(&["add", "forward.nk", "--inputs", "native.lock"]),
        original
    );
    let exe = p.call(&["build", "forward.nk", "--inputs", "native.lock"]);
    assert_eq!(
        fs::read(&exe).unwrap(),
        fs::read(p.path("hello-native")).unwrap()
    );
    assert_eq!(Command::new(exe).text(), "Hello, Naktam!");
    p.example("consumer", "consumer.nk");
    assert_eq!(contents(p.call(&["build", "consumer.nk"])), "ok");
}

fn pair(p: &Project, src: &str) {
    for dir in ["provider", "consumer"] {
        p.mkdir(dir);
        fs::copy("tests/build/Pair.nk", p.path(dir).join("Pair.nk")).unwrap();
        fs::copy(
            format!("tests/build/pair-{dir}.nk"),
            p.path(dir).join("main.nk"),
        )
        .unwrap();
    }
    p.call(&[
        "add",
        "provider/main.nk",
        &format!("source=store:{src}"),
        "--manifest",
        "pair.lock",
    ]);
    fs::remove_dir_all(p.path("provider")).unwrap();
    let graph = p
        .cli(&["graph", "consumer/main.nk", "--inputs", "pair.lock"])
        .json();
    p.call(&[
        "add",
        "consumer/main.nk",
        "--inputs",
        "pair.lock",
        "--manifest",
        "forwarded.lock",
    ]);
    p.same("pair.lock", "forwarded.lock");
    let pins = p.manifest("pair.lock");
    let whole = &pins["whole"];
    assert!(whole.starts_with("drv:") && whole.ends_with(".drv"));
    assert_eq!(
        json!(pins),
        json!({
            "source":format!("store:{src}"),"whole":whole,
            "runtime":format!("{whole}^out"),"headers":format!("{whole}^dev"),
            "aliasOut":format!("{whole}^out"),"aliasDev":format!("{whole}^dev"),
        })
    );
    assert_eq!(graph["nodes"], json!([]));
    assert_eq!(obj(&graph["inputs"]).len(), 4);
    p.put(
        "wrong-kind.lock",
        p.read("pair.lock")
            .replace(&format!("whole={whole}\n"), &format!("whole={whole}^out\n")),
    );
    p.reject(
        &["check", "consumer/main.nk", "--inputs", "wrong-kind.lock"],
        "expected Std.Object.ProducerRef, found Ref",
    );
}

fn mixed(p: &Project, sh: &str, src: &str) -> String {
    p.mkdir("a");
    p.example("mixed", "a/main.nk");
    let first = p.call(&[
        "add",
        "a/main.nk",
        &format!("shell={sh}"),
        &format!("source=store:{src}"),
        &format!("data=store:{sh}"),
        "--manifest",
        "objects.lock",
    ]);
    fs::remove_dir_all(p.path("a")).unwrap();
    p.example("forward-mixed", "b/main.nk");
    let second = p.call(&[
        "add",
        "b/main.nk",
        "--inputs",
        "objects.lock",
        "--manifest",
        "again.lock",
    ]);
    assert_eq!(first, second);
    p.same("objects.lock", "again.lock");
    let output = |key| p.build_output("b/main.nk", "objects.lock", key);
    assert_eq!(output("source"), src);
    assert_eq!(p.path("result").read_link().unwrap(), Path::new(src));
    assert_eq!(output("data"), sh);
    assert_eq!(contents(output("header")), "header");
    assert!(p.path("result-dev").is_symlink());
    p.example("mixed-app", "b/main.nk");
    p.call(&[
        "add",
        "b/main.nk",
        "--inputs",
        "objects.lock",
        "--manifest",
        "final.lock",
    ]);
    let exports = p.manifest("objects.lock");
    let split = exports["split"].strip_prefix("drv:").unwrap();
    let record = p.show(
        p.manifest("final.lock")["default"]
            .strip_prefix("drv:")
            .unwrap(),
    );
    let inputs = &record["inputs"];
    assert_eq!(
        strings(&inputs["srcs"])
            .into_iter()
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([base(sh), base(src)])
    );
    assert_eq!(
        edges(inputs),
        BTreeMap::from([
            (base(sh), BTreeSet::from(["out"])),
            (base(split), BTreeSet::from(["dev"]))
        ])
    );
    assert_eq!(
        contents(p.call(&["build", "b/main.nk", "--inputs", "objects.lock"])),
        "header payload"
    );
    p.put("naktam.lock", p.read("objects.lock"));
    p.reject(
        &["lock", &format!("missing=drv:{split}^foo")],
        "missing output `foo`",
    );
    p.reject(
        &[
            "lock",
            "missing=store:/nix/store/00000000000000000000000000000000-missing",
        ],
        "cannot access store inputs",
    );
    p.same("objects.lock", "naktam.lock");
    split.to_owned()
}

fn dependencies(p: &Project, sh: &str, src: &str, lib: &str) {
    // Hold the literal and contextual source paths equal. Only the latter is an edge.
    p.put(
        "dependencies.nk",
        read("tests/build/recipe-dependencies.nk").replace("/nix/store/source", src),
    );
    p.call(&[
        "add",
        "dependencies.nk",
        &format!("shell={sh}"),
        &format!("lib={lib}"),
        &format!("source=store:{src}"),
        "--manifest",
        "dependencies.lock",
    ]);
    let mut exports = p.manifest("dependencies.lock");
    assert_eq!(exports.remove("forwarded").unwrap(), format!("drv:{lib}"));
    assert_eq!(
        exports.remove("selected").unwrap(),
        format!("drv:{lib}^out")
    );
    assert_eq!(exports.len(), 7);
    for k in [
        "full", "renamed", "noDev", "fewer", "noSource", "noTool", "edited",
    ] {
        let d = p.show(exports[k].strip_prefix("drv:").unwrap());
        let inputs = &d["inputs"];
        let mut outputs = BTreeSet::from(["out"]);
        if !matches!(k, "noDev" | "edited") {
            outputs.insert("dev");
        }
        let mut expected = BTreeMap::from([(base(lib), outputs)]);
        if k != "noTool" {
            expected.insert(base(sh), BTreeSet::from(["out"]));
        }
        assert_eq!(edges(inputs), expected, "{k}");
        let sources = if matches!(k, "noSource" | "edited") {
            vec![]
        } else {
            vec![base(src)]
        };
        assert_eq!(strings(&inputs["srcs"]), sources);
        if k != "edited" {
            let a = strings(&d["args"]);
            assert_eq!(a[0], a[1]);
            assert_eq!(*a.last().unwrap(), src)
        }
    }
}

fn representations(p: &Project) {
    let message = "Naktam λ\n";
    p.put("message.txt", message);
    let source = format!(
        "source=store:{}",
        p.nix(&["store", "add", "message.txt"]).text()
    );
    p.call(&[
        "add",
        &absolute("examples/representations/write.nk"),
        &source,
        "--manifest",
        "formats.lock",
    ]);
    for name in ["Fields.nk", "read.nk"] {
        fs::copy(
            Path::new("examples/representations").join(name),
            p.path("b").join(name),
        )
        .unwrap();
    }
    p.example("formats", "b/forward.nk");
    p.call(&[
        "add",
        "b/forward.nk",
        "--inputs",
        "formats.lock",
        "--manifest",
        "returned.lock",
    ]);
    p.same("formats.lock", "returned.lock");
    assert_eq!(
        read(p.call(&["build", "b/read.nk", "--inputs", "returned.lock"])),
        message
    );
    let raw = p.build_output("b/forward.nk", "formats.lock", "raw");
    let framed = p.build_output("b/forward.nk", "formats.lock", "framed");
    assert_eq!(read(&raw), message);
    let frame = |bytes: &[u8]| {
        bytes
            .iter()
            .flat_map(|&b| [b, 1])
            .chain([0])
            .collect::<Vec<_>>()
    };
    let bytes = fs::read(framed).unwrap();
    assert_eq!(
        bytes,
        [frame(b"NK\x01\x01"), frame(message.as_bytes())].concat()
    );
    p.reject(
        &[
            "build",
            "b/read.nk",
            &format!("raw=store:{raw}"),
            &format!("framed=store:{raw}"),
        ],
        "invalid persisted data",
    );
    // Unused imports cannot affect the emitted image or the registered derivation.
    p.example("stable", "b/stable.nk");
    p.put(
        "b/stable-import.nk",
        p.read("b/stable.nk")
            .replacen("!{", "!{ Unused = \"Std/Interface.nk\",", 1),
    );
    for name in ["stable", "stable-import"] {
        p.call(&[
            "add",
            &format!("b/{name}.nk"),
            &source,
            "--manifest",
            &format!("{name}.lock"),
        ]);
    }
    p.same("stable.lock", "stable-import.lock");
    assert_eq!(
        fs::read(p.call(&["build", "b/stable-import.nk", &source, "--output", "framed"])).unwrap(),
        bytes
    );
    p.example("bytes", "b/bytes.nk");
    p.put("binary", [0, 255, 1]);
    let blob = p.nix(&["store", "add", "binary"]).text();
    assert_eq!(
        fs::read(p.call(&[
            "build",
            "b/bytes.nk",
            &format!("raw=store:{blob}"),
            "--output",
            "raw"
        ]))
        .unwrap(),
        [0, 255, 1]
    );
}

fn persistence(p: &Project, src: &str) {
    let source = format!("source=store:{src}");
    p.call(&[
        "add",
        &absolute("examples/persist.nk"),
        &source,
        "--manifest",
        "text.lock",
    ]);
    p.example("text", "b/main.nk");
    p.call(&[
        "add",
        "b/main.nk",
        "--inputs",
        "text.lock",
        "--manifest",
        "forwarded.lock",
    ]);
    p.same("text.lock", "forwarded.lock");
    assert_eq!(
        contents(p.call(&["build", "b/main.nk", "--inputs", "forwarded.lock"])),
        "copy: source: payload"
    );
    representations(p);
    p.call(&[
        "add",
        &absolute("tests/build/typed.nk"),
        &source,
        "--manifest",
        "typed.lock",
    ]);
    p.example("typed", "b/main.nk");
    for key in ["default", "decoded"] {
        assert_eq!(
            contents(p.build_output("b/main.nk", "typed.lock", key)),
            "loaded: payload"
        )
    }
    let index = p.build_output("b/main.nk", "typed.lock", "index");
    fs::copy("tests/build/Index.nk", p.path("b/Index.nk")).unwrap();
    p.example("index", "b/main.nk");
    p.call(&[
        "add",
        "b/main.nk",
        "--inputs",
        "typed.lock",
        "--manifest",
        "imported.lock",
    ]);
    assert_eq!(
        p.manifest("typed.lock")["index"],
        p.manifest("imported.lock")["index"]
    );
    assert_eq!(
        contents(p.call(&["build", "b/main.nk", "--inputs", "typed.lock"])),
        "loaded: payload"
    );
    assert_eq!(
        contents(p.call(&["build", "b/main.nk", &format!("index=store:{index}")])),
        "loaded: payload"
    );
    p.reject(
        &["build", "b/main.nk", &format!("index=store:{src}")],
        "invalid persisted data",
    );
}

fn products(p: &Project, shell: &str) {
    let products = p
        .cli(&[
            "add",
            &absolute("tests/build/products.nk"),
            shell,
            "--manifest",
            "products.lock",
        ])
        .json();
    p.example("products", "b/main.nk");
    p.call(&[
        "add",
        "b/main.nk",
        "--inputs",
        "products.lock",
        "--manifest",
        "returned.lock",
    ]);
    p.same("returned.lock", "products.lock");
    let product = |key| p.build_output("b/main.nk", "products.lock", key);
    let header = product("header");
    assert_eq!(contents(&header), "header");
    assert_eq!(contents(product("runtime")), "body");
    assert_eq!(
        contents(product("default")),
        format!("ok:a b$(literal){header}")
    );
    assert_ne!(
        fs::metadata(product("tool")).unwrap().permissions().mode() & 0o111,
        0
    );
    assert_eq!(
        fs::read(Path::new(&product("data")).join("payload")).unwrap(),
        [0, 255, 1]
    );
    assert_eq!(
        s(&products["runtime"]).strip_suffix("^out").unwrap(),
        s(&products["header"]).strip_suffix("^dev").unwrap()
    );
    for bad in ["capture", "execute", "kind", "traversal"] {
        p.reject(
            &[
                "build",
                &absolute("tests/build/failed.nk"),
                shell,
                "--output",
                bad,
            ],
            "nix build failed",
        )
    }
    let tools = pins("pkgs/naktam.lock");
    let sources = p
        .nix(&["store", "add", &absolute("examples/modules/src")])
        .text();
    let combined = p.call(&[
        "build",
        &absolute("tests/build/local.nk"),
        &format!("cc={}", tools["compiler"]),
        &format!("sources=store:{sources}"),
    ]);
    symbols(
        Path::new(&combined),
        &[("local", Some(17)), ("module_A", Some(65))],
    );
    p.example("large", "b/main.nk");
    let large = p.call(&[
        "build",
        "b/main.nk",
        &format!("tools={}", tools["filesystem"]),
    ]);
    assert_eq!(fs::read(large).unwrap(), vec![0u8; 150000]);
}

pub fn run(p: &Project) {
    p.mkdir("b");
    native(p);
    let sh = shell_drv();
    let shell = format!("shell={sh}");
    for name in ["record", "extended"] {
        let file = format!("{name}.nk");
        p.example(name, &file);
        p.call(&["add", &file, &shell, "--manifest", &format!("{name}.lock")]);
    }
    p.same("record.lock", "extended.lock");
    assert_eq!(
        contents(p.call(&["build", "record.nk", &shell, "--output", "header"])),
        "header"
    );
    p.put("source.txt", "payload\n");
    let src = p.nix(&["store", "add", "source.txt"]).text();
    pair(p, &src);
    let split = mixed(p, &sh, &src);
    dependencies(p, &sh, &src, &split);
    persistence(p, &src);
    products(p, &shell);
    println!("Native execution, store interchange and persistence passed");
}
