// Builder RPC is only used inside the generating derivation. Paths in Text
// are never scanned for identities: each edge comes from a typed Artifact.
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn var(key: &str) -> String {
    env::var(key).unwrap_or_else(|_| panic!("missing {key}"))
}
#[derive(Clone)]
struct Artifact {
    drv: String,
    selected: String,
    path: String,
    outputs: BTreeMap<String, String>,
    ready: bool,
}
fn artifact(x: &V) -> Artifact {
    let Object(a) = force(x) else {
        panic!("expected object")
    };
    a
}
impl Artifact {
    fn select(mut self, k: String) -> Self {
        assert!(self.selected.is_empty() && !self.drv.is_empty());
        self.path = self
            .outputs
            .get(&k)
            .unwrap_or_else(|| panic!("{} missing output {k}", self.drv))
            .clone();
        self.selected = k;
        self
    }
    fn file(&self) -> String {
        assert!(!self.path.is_empty());
        self.path.clone()
    }
    fn identity(&self) -> String {
        if self.drv.is_empty() {
            format!("store:{}", self.path)
        } else if self.selected.is_empty() {
            format!("drv:{}", self.drv)
        } else {
            format!("drv:{}^{}", self.drv, self.selected)
        }
    }
}
fn capture(i: usize) -> V {
    let path = env::args().nth(i + 1).expect("missing input");
    let mut a = Artifact {
        drv: String::new(),
        selected: String::new(),
        path,
        ready: true,
        outputs: BTreeMap::new(),
    };
    if let Ok(info) = env::var(format!("naktamRef{i}")) {
        let mut pieces = info.split(' ');
        a.drv = pieces.next().unwrap().into();
        a.selected = pieces.next().unwrap().into();
        if a.selected.is_empty() {
            a.path.clear();
            a.ready = false;
        }
        while let Some(k) = pieces.next() {
            a.outputs.insert(k.into(), pieces.next().unwrap().into());
        }
    }
    Object(a)
}
fn render(v: V) -> V {
    let a = artifact(&v);
    Text(a.file(), vec![a])
}
fn rpc(args: &[&str], data: &str) -> String {
    let mut child = Command::new(var("naktamClient"))
        .args([
            "--extra-experimental-features",
            "nix-command ca-derivations dynamic-derivations",
        ])
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("Nix builder RPC");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(data.as_bytes())
        .unwrap();
    let res = child.wait_with_output().unwrap();
    assert!(res.status.success(), "RPC failed: {args:?}");
    String::from_utf8(res.stdout).unwrap().trim().to_string()
}
fn placeholder(s: &str) -> String {
    format!(
        "/{}",
        rpc(
            &["hash", "file", "--type", "sha256", "--base32", "/dev/stdin"],
            s
        )
    )
}
fn quote(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\0' => panic!("NUL in argument"),
            c if c < ' ' => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
fn array<'a>(xs: impl Iterator<Item = &'a String>) -> String {
    format!("[{}]", xs.map(|x| quote(x)).collect::<Vec<_>>().join(","))
}
fn object(xs: BTreeMap<String, String>) -> String {
    format!(
        "{{{}}}",
        xs.into_iter()
            .map(|(k, v)| format!("{}:{v}", quote(&k)))
            .collect::<Vec<_>>()
            .join(",")
    )
}
fn base(p: &str) -> String {
    objects::store_name(p)
        .expect("invalid store reference")
        .to_string()
}
fn result_name() -> String {
    var("name").strip_suffix(".drv").unwrap().to_string()
}
fn submit(result: Artifact) {
    rpc(&["store", "submit-output", &result.drv, "out"], "");
}
fn downstream(drv: &str, output: &str) -> String {
    objects::placeholder(drv, output, |s| {
        let hex = rpc(
            &["hash", "file", "--type", "sha256", "--base16", "/dev/stdin"],
            &s,
        );
        std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
    })
}
#[derive(Default)]
struct Dependency {
    outputs: BTreeSet<String>,
    children: BTreeMap<String, Dependency>,
}
impl Dependency {
    fn json(self) -> String {
        let children = object(
            self.children
                .into_iter()
                .map(|(k, d)| (k, d.json()))
                .collect(),
        );
        format!(
            r#"{{"outputs":{},"dynamicOutputs":{children}}}"#,
            array(self.outputs.iter())
        )
    }
}
#[derive(Default)]
struct Inputs {
    srcs: BTreeSet<String>,
    drvs: BTreeMap<String, Dependency>,
}
impl Inputs {
    fn string(&mut self, x: &V) -> String {
        let Text(s, refs) = force(x) else {
            panic!("expected text")
        };
        for a in refs {
            if a.drv.is_empty() {
                self.srcs.insert(base(&a.path));
            } else {
                let mut path = a.drv.split('^');
                let mut dep = self.drvs.entry(base(path.next().unwrap())).or_default();
                for segment in path {
                    dep = dep.children.entry(segment.into()).or_default();
                }
                dep.outputs.insert(a.selected);
            }
        }
        s
    }
    fn add(
        self,
        name: String,
        system: String,
        builder: String,
        args: Vec<String>,
        mut vars: BTreeMap<String, String>,
        names: Vec<String>,
        hash: Option<String>,
        recipe: bool,
    ) -> Artifact {
        if let Some(a) = replayed() {
            return a;
        }
        let generator = name.ends_with(".drv");
        assert!(
            objects::derivation_name(name.strip_suffix(".drv").unwrap_or(&name)),
            "invalid derivation name {name:?}"
        );
        assert!(!system.is_empty() && !builder.is_empty() && !names.is_empty());
        let mut outputs = BTreeMap::new();
        vars.insert("name".into(), name.clone());
        vars.insert("builder".into(), builder.clone());
        vars.insert("system".into(), system.clone());
        if names != ["out"] {
            vars.insert("outputs".into(), names.join(" "));
        }
        if let Some(h) = &hash {
            assert!(names == ["out"] && objects::valid_sha256(h));
            vars.insert("outputHash".into(), h.clone());
            vars.insert("outputHashAlgo".into(), "sha256".into());
            vars.insert("outputHashMode".into(), "flat".into());
        }
        for k in &names {
            assert!(
                objects::derivation_output(k) && !vars.contains_key(k),
                "invalid or duplicate output {k}"
            );
            if generator {
                outputs.insert(k.clone(), r#"{"method":"text","hashAlgo":"sha256"}"#.into());
                continue;
            }
            // For a recipe with only direct inputs the RPC store can compute
            // the same input-addressed identity as static registration. A
            // child referring to newly submitted drvs cannot inspect those
            // drvs here; keep floating outputs for it and RPC payloads.
            if recipe && self.drvs.is_empty() && hash.is_none() {
                vars.insert(k.clone(), String::new());
                outputs.insert(k.clone(), "{}".into());
                continue;
            }
            vars.insert(k.clone(), placeholder(&format!("nix-output:{k}")));
            outputs.insert(
                k.clone(),
                match &hash {
                    Some(h) => format!(r#"{{"method":"flat","hash":{}}}"#, quote(h)),
                    None => r#"{"method":"nar","hashAlgo":"sha256"}"#.into(),
                },
            );
        }
        let drvs = object(self.drvs.into_iter().map(|(k, d)| (k, d.json())).collect());
        let env = object(vars.into_iter().map(|(k, v)| (k, quote(&v))).collect());
        let spec = format!(
            r#"{{"version":4,"name":{},"system":{},"builder":{},"args":{},"env":{env},"inputs":{{"drvs":{drvs},"srcs":{}}},"outputs":{}}}"#,
            quote(&name),
            quote(&system),
            quote(&builder),
            array(args.iter()),
            array(self.srcs.iter()),
            object(outputs)
        );
        let drv = rpc(&["derivation", "add"], &spec);
        let d = base(&drv);
        let outputs = names
            .into_iter()
            .map(|k| {
                let output_name = if k == "out" {
                    name.clone()
                } else {
                    format!("{name}-{k}")
                };
                let p = placeholder(&format!("nix-upstream-output:{}:{output_name}", &d[..32]));
                (k, p)
            })
            .collect();
        remember(Artifact {
            drv,
            ready: false,
            outputs,
            selected: String::new(),
            path: String::new(),
        })
    }
}
fn node(a: &[V]) -> V {
    let mut inputs = Inputs::default();
    let builder = inputs.string(&a[2]);
    let args = items(&a[3]).iter().map(|x| inputs.string(x)).collect();
    let vars = fields(&a[4])
        .iter()
        .map(|(k, x)| (k.clone(), inputs.string(x)))
        .collect();
    let hash = if let Tag("Just", fs) = &a[5] {
        Some(plain(&fs[1]))
    } else {
        None
    };
    let names = items(&a[6]).iter().map(plain).collect();
    assert!(
        objects::derivation_name(&plain(&a[0])),
        "invalid derivation name"
    );
    Object(inputs.add(
        plain(&a[0]),
        plain(&a[1]),
        builder,
        args,
        vars,
        names,
        hash,
        true,
    ))
}
fn payload(name: &str, args: Vec<String>, mode: &str, mut inputs: Inputs) -> Artifact {
    let builder = var("builder");
    inputs.srcs.insert(base(&builder));
    inputs.add(
        name.into(),
        "x86_64-linux".into(),
        builder,
        args,
        BTreeMap::from([("naktamWrite".into(), mode.into())]),
        vec!["out".into()],
        None,
        false,
    )
}
fn writer(name: &str, bytes: Vec<u8>, inputs: Inputs) -> Artifact {
    let args = bytes
        .chunks(32768)
        .map(|chunk| chunk.iter().map(|b| format!("{b:02x}")).collect())
        .collect();
    payload(name, args, "write", inputs)
}
// Keep contextual arguments visible to Nix so it can substitute paths
// even for a child whose output cannot yet be named. Never hex-encode a
// placeholder. Plain data uses bounded binary-safe chunks instead.
fn store_value(name: &str, value: &V, binary: bool) -> Artifact {
    let mut inputs = Inputs::default();
    if !binary && matches!(value,Text(_,refs) if !refs.is_empty()) {
        let s = inputs.string(value);
        return payload(
            name,
            s.split('\0').map(String::from).collect(),
            "context",
            inputs,
        );
    }
    writer(name, data(value, binary), inputs)
}
fn write_payload() {
    if var("naktamWrite") == "context" {
        fs::write(
            var("out"),
            env::args().skip(1).collect::<Vec<_>>().join("\0"),
        )
        .unwrap();
        return;
    }
    if var("naktamWrite") == "select" {
        std::os::unix::fs::symlink(env::args().nth(1).unwrap(), var("out")).unwrap();
        return;
    }
    let mut file = fs::File::create(var("out")).unwrap();
    for arg in env::args().skip(1) {
        let chunk: Vec<_> = (0..arg.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&arg[i..i + 2], 16).unwrap())
            .collect();
        file.write_all(&chunk).unwrap();
    }
}
fn persist(m: V, binary: bool) -> V {
    Job(Rc::new(move || {
        let value = run(&m);
        let name = if binary {
            "naktam-bytes-v1"
        } else {
            "naktam-text-v1"
        };
        Object(store_value(name, &value, binary).select("out".into()))
    }))
}
fn publish(v: V) {
    let exports = match v {
        Fields(r) => (*r).clone(),
        Tag("#product.Wrap", xs) => {
            let mut fields = BTreeMap::new();
            let mut pending = vec![&xs[2]];
            while let Some(cell) = pending.pop() {
                match cell {
                    Tag("#product.Nil", _) => (),
                    Tag("#product.Join", args) => pending.extend([&args[2], &args[3]]),
                    Tag("#product.Cons" | "#product.Prove", args) => {
                        let Hidden(key) = &args[0] else {
                            panic!("missing cell label")
                        };
                        assert!(fields.insert(plain(key), args[3].clone()).is_none());
                        pending.push(&args[4]);
                    }
                    _ => panic!("invalid row product"),
                }
            }
            fields
        }
        Tag("Exports", xs) => {
            let mut r = BTreeMap::new();
            for entry in items(&xs[0]).iter() {
                let Tag("ExportDrv" | "ExportStore", args) = force(entry) else {
                    panic!("invalid export")
                };
                let k = plain(&args[0]);
                assert!(objects::valid_key(&k), "invalid export name {k:?}");
                assert!(
                    r.insert(k.clone(), args[1].clone()).is_none(),
                    "duplicate export {k}"
                );
            }
            r
        }
        _ => panic!("expected object collection"),
    };
    let key = var("naktamSelect");
    let result = if key.is_empty() {
        let mut manifest = String::new();
        let mut version = 2;
        let mut inputs = Inputs::default();
        for (k, x) in exports {
            assert!(objects::valid_key(&k));
            let a = artifact(&x);
            if a.drv.contains('^') {
                version = 3;
            }
            inputs.srcs.insert(base(if a.drv.is_empty() {
                &a.path
            } else {
                a.drv.split('^').next().unwrap()
            }));
            manifest += &format!("{k}={}\n", a.identity());
        }
        writer(
            "naktam-exports",
            format!("# naktam.lock v{version}\n{manifest}").into_bytes(),
            inputs,
        )
    } else {
        let a = artifact(
            exports
                .get(&key)
                .unwrap_or_else(|| panic!("unknown export {key}")),
        );
        // A text-addressed .drv must have its statically declared name.
        // Keep the real producer intact (even for a non-default output).
        let selected = if a.path.is_empty() {
            a.select("out".into())
        } else {
            a
        };
        let mut inputs = Inputs::default();
        let path = inputs.string(&render(Object(selected)));
        payload("naktam-exports", vec![path], "select", inputs)
    };
    submit(result);
}

// A new value edge cannot be opened in this sandbox. Submit another native
// generator with the additional edge and make the selector depend on its
// derived result. The deterministic native prefix is replayed with memoized
// input identities. Nothing on the client resumes or polls the computation.
fn readable(a: Artifact) -> String {
    if a.ready {
        return a.file();
    }
    assert!(
        !LIVE.get(),
        "cannot discover a dependency in a workspace; publish local state first"
    );
    let key = a.identity();
    let mut n = 0;
    while let Ok(previous) = env::var(format!("naktamWait{n}")) {
        let (id, path) = previous.split_once(' ').unwrap();
        if key == id {
            USED_WAITS.set(USED_WAITS.get().max(n + 1));
            return path.into();
        }
        n += 1;
    }
    let mut inputs = Inputs::default();
    let mut vars: BTreeMap<_, _> = env::vars()
        .filter(|(k, _)| k.starts_with("naktam"))
        .collect();
    vars.insert("requiredSystemFeatures".into(), "builder-rpc-v0".into());
    let args: Vec<_> = env::args().skip(1).collect();
    for p in args.iter().map(String::as_str) {
        inputs.srcs.insert(base(p));
    }
    for i in 0..n {
        let old = var(&format!("naktamWait{i}"));
        inputs.srcs.insert(base(old.split_once(' ').unwrap().1));
    }
    inputs.srcs.insert(base(&var("builder")));
    inputs
        .srcs
        .insert(base(var("naktamClient").strip_suffix("/bin/nix").unwrap()));
    let path = inputs.string(&render(Object(a)));
    vars.insert(format!("naktamWait{n}"), format!("{key} {path}"));
    let next = inputs.add(
        var("name"),
        "x86_64-linux".into(),
        var("builder"),
        args,
        vars,
        vec!["out".into()],
        None,
        false,
    );
    let mut inputs = Inputs::default();
    inputs
        .drvs
        .entry(base(&next.drv))
        .or_default()
        .children
        .entry("out".into())
        .or_default()
        .outputs
        .insert("out".into());
    let output = downstream(&format!("{}^out", base(&next.drv)), "out");
    submit(payload(&result_name(), vec![output], "select", inputs));
    std::process::exit(0)
}
