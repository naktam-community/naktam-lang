use super::*;

const DEFERRED: [&str; 8] = [
    "dynamic",
    "inferred",
    "closures",
    "projected",
    "interface",
    "wrapped",
    "discovered",
    "indexed",
];
// Std.Codec.frame: payload octets are followed by 1; each frame ends with 0.
fn frames(mut bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut parts = vec![];
    while !bytes.is_empty() {
        let end = bytes.len() - 1;
        assert_eq!(bytes[end], 0);
        let mut start = end;
        while start > 0 && bytes[start - 1] == 1 {
            assert!(start >= 2);
            start -= 2
        }
        parts.push(bytes[start..end].iter().step_by(2).copied().collect());
        bytes = &bytes[..start]
    }
    parts.reverse();
    parts
}

fn decode(file: PathBuf, index: bool) -> Value {
    let parts = frames(&fs::read(file).unwrap());
    let [header, payload] = parts.as_slice() else {
        panic!("expected header and payload")
    };
    if index {
        assert_eq!(header, b"NK\x01\x02\x01");
        json!(
            frames(payload)
                .into_iter()
                .map(|p| String::from_utf8(p).unwrap())
                .collect::<Vec<_>>()
        )
    } else {
        assert_eq!(header, b"NK\x01\x01");
        json!(std::str::from_utf8(payload).unwrap())
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn verify_workers(
    c: &Store,
    strategy: &str,
    names: &str,
    pins: &[String],
    drvs: &Value,
    selected: &Value,
    paths: &Value,
) {
    let book = c.show(s(&drvs["default"]));
    if matches!(
        strategy,
        "closures" | "projected" | "discovered" | "indexed"
    ) {
        assert_eq!(book["env"]["naktamCaptureShape"], hex(b"lslt"));
        let size = names.len() as u32;
        let mut bytes = size.to_le_bytes().to_vec();
        for i in 0..size {
            bytes.extend(i.to_le_bytes())
        }
        bytes.extend(size.to_le_bytes());
        for k in names.bytes() {
            bytes.extend([0, 0, 0, 0, 1, 0, 0, 0, k])
        }
        assert_eq!(book["args"][0], hex(&bytes))
    }
    let deps = obj(&book["inputs"]["drvs"]);
    assert_eq!(deps.len(), names.len());
    let mut pages = vec![];
    for k in names.bytes() {
        let key = format!("document-{}", k as char);
        let d = s(&drvs[&key]);
        assert!(deps.contains_key(base(d)));
        pages.push(s(&selected[&key]));
        let page = c.show(d);
        let source = pins[(k - b'A') as usize].split_once("store:").unwrap().1;
        if strategy == "closures" {
            assert_eq!(page["env"]["naktamCaptureShape"], hex(b"st"))
        }
        match strategy {
            "indexed" | "discovered" => assert_eq!(page["args"], json!([source])),
            "dynamic" => assert_eq!(page["args"], json!([hex(&[k]), source])),
            _ => {
                assert_eq!(strings(&page["args"])[1..], [source]);
                assert!(s(&page["args"][0]).ends_with(&hex(&[k])))
            }
        }
        assert_eq!(page["inputs"]["drvs"], json!({}));
        assert!(page["env"].get("naktamWrite").is_none())
    }
    // Floating book derivations resolve to new paths. Match the builder and ordered arguments.
    for d in c.built.borrow_mut().iter_mut() {
        if paths.get(d.as_str()).is_none() && d.contains("-naktam-bytes-v1.drv") {
            let actual = c.show(d);
            assert_eq!(actual["builder"], book["builder"]);
            let args = strings(&actual["args"]);
            let start = if strategy == "dynamic" {
                for (i, k) in names.bytes().enumerate() {
                    assert_eq!(args[i], hex(&[k]))
                }
                names.len()
            } else {
                1
            };
            assert_eq!(args[start..], pages);
            *d = s(&drvs["default"]).into()
        }
    }
}

#[derive(Default)]
struct History {
    baseline: BTreeMap<String, [Value; 3]>,
    realized: BTreeMap<String, String>,
}

struct Case<'a> {
    name: &'a str,
    names: &'a str,
    pins: &'a [String],
    expected: Value,
    changed: BTreeSet<String>,
}

impl Case<'_> {
    fn exercise(&self, c: &Store, h: &mut History, strategy: &str) -> Value {
        let case = self.name;
        let names = self.names;
        let cached = matches!(case, "unchanged" | "restore B");
        c.built.borrow_mut().clear();
        let dynamic = DEFERRED.contains(&strategy);
        let entry = format!("{strategy}.nk");
        let collection =
            dynamic.then(|| c.pin("collection", if names == "ABC" { "ABC\n" } else { names }));
        let mut project = vec![entry.as_str()];
        project.extend(self.pins.iter().map(String::as_str));
        project.extend(collection.as_deref());
        let targets = c.json(&[&["add"][..], &project, &["--manifest", "exports.lock"]].concat());
        assert_eq!(c.register("exports.lock"), targets);
        let mut exports = targets.clone();
        if dynamic {
            let target = s(&targets["manifest"]).trim_start_matches("drv:");
            assert!(target.ends_with(".drv^out^out"));
            let path = c.nix(&["build", "--no-link", "--print-out-paths", target]);
            exports = serde_json::from_str(&c.forward(
                "add",
                c.artifact(&path),
                &["--manifest", "exports.lock"],
            ))
            .unwrap();
            let index = exports.get("index").map(drv);
            assert!(
                c.built
                    .borrow()
                    .iter()
                    .all(|d| d.contains("-naktam-exports.drv") || Some(d.as_str()) == index)
            );
            assert_eq!(c.register("exports.lock"), exports);
            if case == "remove B" {
                assert_eq!(
                    decode(
                        c.artifact(&c.call(&[&["build"][..], &project].concat())),
                        false
                    ),
                    self.expected["default"]
                )
            }
        }
        assert!(obj(&exports).keys().eq(obj(&self.expected).keys()));
        let mut drvs = json!({});
        let mut args = vec!["build", "--no-link", "--json"];
        for (key, v) in obj(&exports) {
            assert!(drv(v).ends_with(".drv"));
            drvs[key] = json!(drv(v));
            args.push(&s(v)[4..])
        }
        let mut paths = json!({});
        for row in arr(&serde_json::from_str(&c.nix(&args)).unwrap()) {
            paths[s(&row["drvPath"])] = row["outputs"]["out"].clone()
        }
        assert_eq!(obj(&paths).len(), obj(&exports).len());
        let mut selected = json!({});
        for (key, d) in obj(&drvs) {
            let path = s(&paths[s(d)]);
            selected[key] = json!(path);
            assert_eq!(
                decode(c.artifact(path), key == "index"),
                self.expected[key],
                "{strategy} {case} {key}"
            )
        }
        if matches!(strategy, "interface" | "wrapped") {
            let before = c.built.borrow().len();
            let manifest = read(c.dir.join("exports.lock"));
            c.put("consumer/inputs.lock", &manifest);
            c.put(
                "consumer/extra.lock",
                format!("{manifest}unrelated=store:{}\n", s(&selected["document-A"])),
            );
            let consumer =
                |action, path| c.call(&[action, "consumer/consume.nk", "--inputs", path]);
            let raw = consumer("add", "consumer/inputs.lock");
            assert_eq!(raw, consumer("add", "consumer/extra.lock"));
            let result: Value = serde_json::from_str(&raw).unwrap();
            let spec = c.show(drv(&result["default"]));
            assert!(
                obj(&spec["inputs"]["drvs"])
                    .keys()
                    .map(String::as_str)
                    .eq([base(s(&drvs["default"]))])
            );
            assert_eq!(
                decode(
                    c.artifact(&consumer("build", "consumer/inputs.lock")),
                    false
                ),
                self.expected["default"]
            );
            if cached {
                assert_eq!(c.built.borrow().len(), before)
            }
            c.built.borrow_mut().truncate(before)
        }
        if dynamic {
            verify_workers(c, strategy, names, self.pins, &drvs, &selected, &paths)
        }
        let state = [drvs.clone(), exports.clone(), selected.clone()];
        if case == "initial" {
            h.baseline.insert(strategy.into(), state);
        } else {
            for (old, new) in h.baseline[strategy].iter().zip(&state) {
                let delta = obj(old)
                    .keys()
                    .chain(obj(new).keys())
                    .filter(|k| old[*k] != new[*k])
                    .cloned()
                    .collect::<BTreeSet<_>>();
                assert_eq!(delta, self.changed, "{strategy} {case}")
            }
        }
        let built = c.built.borrow();
        let mut reused = vec![];
        for (key, v) in obj(&drvs) {
            let d = s(v);
            let count = built.iter().filter(|p| *p == d).count();
            if let Some(old) = h
                .realized
                .insert(d.to_owned(), s(&selected[key]).to_owned())
            {
                assert_eq!(old, selected[key]);
                assert_eq!(count, 0);
                reused.push(key)
            } else if c.fresh {
                assert_eq!(count, 1, "{case} {d} {built:?}")
            }
        }
        let staging = built
            .iter()
            .filter(|d| paths.get(d.as_str()).is_none())
            .collect::<Vec<_>>();
        assert!(staging.iter().all(|d| d.contains("-naktam-exports.drv")));
        if cached {
            assert!(built.is_empty())
        }
        println!(
            "{case} {strategy} {}",
            json!({"targets":targets,"exports":exports,"selected":selected,"reused":reused,"staging":staging})
        );
        exports
    }
}

pub fn run(c: &Store) {
    let mut history = History::default();
    assert_eq!(read(c.project.join("collection.txt")), "ABC\n");
    let a = c.pin("a", "cold A");
    c.put("invalid.txt", [255]);
    let b = format!("b=store:{}", c.add("invalid.txt"));
    let z = c.pin("c", "cold C");
    for strategy in DEFERRED {
        let path = c.entry(strategy);
        let book = c.call(&["build", &path, &a, &b, &z, &c.pin("collection", "AC\n")]);
        assert_eq!(
            decode(c.artifact(&book), false),
            "Contents\n- A\n- C\n\n## A\ncold A\n## C\ncold C\n"
        );
        c.fail(
            &["build", &path, &a, &b, &z, &c.pin("collection", "B")],
            "invalid UTF-8",
        )
    }
    let consumer = c.dir.join("consumer");
    fs::create_dir(&consumer).unwrap();
    for name in ["Interface.nk", "consume.nk"] {
        fs::copy(c.project.join(name), consumer.join(name)).unwrap();
    }
    let mut pins = vec![];
    for (name, names) in [
        ("initial", "ABC"),
        ("unchanged", "ABC"),
        ("edit B", "ABC"),
        ("edit A", "ABC"),
        ("reorder", "CAB"),
        ("remove B", "AC"),
        ("restore B", "ABC"),
        ("format", "ABC"),
        ("render", "ABC"),
    ] {
        let heading = if name == "format" {
            "Reading list"
        } else {
            "Contents"
        };
        let prefix = if name == "render" { "Section" } else { "##" };
        let mut pages = BTreeMap::new();
        pins.clear();
        for k in ['A', 'B', 'C'] {
            let lower = k.to_ascii_lowercase().to_string();
            let mut body = read(c.project.join(format!("{lower}.txt")));
            if name == format!("edit {k}") {
                body.push_str("Revised: café.\n")
            }
            pins.push(c.pin(&lower, &body));
            pages.insert(k, format!("{prefix} {k}\n{body}\n"));
        }
        let order = names.chars().collect::<Vec<_>>();
        for file in fs::read_dir(&c.project).unwrap() {
            let f = file.unwrap();
            if f.path().extension().is_some_and(|e| e == "nk") {
                write(
                    c.dir.join(f.file_name()),
                    read(f.path())
                        .replace(
                            r#"["A", "B", "C"]"#,
                            &json!(order).to_string().replace(',', ", "),
                        )
                        .replace("Contents", heading)
                        .replace("##", prefix),
                )
            }
        }
        let mut book = format!("{heading}\n");
        for k in &order {
            book += &format!("- {k}\n")
        }
        book.push('\n');
        for k in &order {
            book += &pages[k]
        }
        let mut case = Case {
            name,
            names,
            pins: &pins,
            expected: json!({"default":book}),
            changed: BTreeSet::new(),
        };
        if !matches!(name, "initial" | "unchanged" | "restore B") {
            case.changed.insert("default".into());
        }
        case.exercise(c, &mut history, "whole");
        for k in &order {
            let key = format!("document-{k}");
            case.expected[&key] = json!(pages[k]);
            if name == "render" {
                case.changed.insert(key);
            }
        }
        if name.starts_with("edit") || name == "remove B" {
            case.changed
                .insert(format!("document-{}", name.chars().last().unwrap()));
        }
        case.exercise(c, &mut history, "separate");
        let mut interface = Value::Null;
        for strategy in &DEFERRED[..6] {
            let result = case.exercise(c, &mut history, strategy);
            match *strategy {
                "interface" => interface = result,
                "wrapped" => assert_eq!(result, interface),
                _ => {}
            }
        }
        let direct = case.exercise(c, &mut history, "discovered");
        case.expected["index"] = json!(order);
        if names != "ABC" {
            case.changed.insert("index".into());
        }
        let mut indexed = case.exercise(c, &mut history, "indexed");
        indexed.as_object_mut().unwrap().remove("index");
        assert_eq!(direct, indexed);
    }
    let bad = c.pin("default", "not a framed value");
    let file = read(consumer.join("inputs.lock"));
    let lines = file
        .lines()
        .map(|l| {
            if l.starts_with("default=") {
                bad.as_str()
            } else {
                l
            }
        })
        .collect::<Vec<_>>();
    c.put("consumer/malformed.lock", lines.join("\n") + "\n");
    c.call(&[
        "add",
        "consumer/consume.nk",
        "--inputs",
        "consumer/malformed.lock",
    ]);
    c.fail(
        &[
            "build",
            "consumer/consume.nk",
            "--inputs",
            "consumer/malformed.lock",
        ],
        "invalid persisted data",
    );
    for strategy in DEFERRED {
        for (text, reason) in [
            ("", "empty collection"),
            ("ABA", "duplicate document"),
            ("AD", "unknown document"),
            ("A\nB", "unknown document"),
            ("ABC\n\n", "unknown document"),
            ("é", "invalid collection"),
        ] {
            c.fail(
                &[
                    "build",
                    &c.entry(strategy),
                    &pins[0],
                    &pins[1],
                    &pins[2],
                    &c.pin("collection", text),
                ],
                reason,
            )
        }
    }
}

#[test]
fn frames_preserve_empty_and_binary_payloads() {
    assert_eq!(
        frames(&[0, 0, 1, 1, 1, 255, 1, 0, 0]),
        [vec![], vec![0, 1, 255], vec![]]
    );
}
