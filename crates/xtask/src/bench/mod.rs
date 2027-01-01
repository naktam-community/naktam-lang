//! Performance probes compare outputs; wall time is never a pass threshold.
use super::*;
use sha2::{Digest, Sha256};
mod editor;
mod parallel;
fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn absolute(path: &str) -> PathBuf {
    Path::new(path)
        .canonicalize()
        .unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn order(i: usize) -> [&'static str; 2] {
    if i.is_multiple_of(2) {
        ["before", "after"]
    } else {
        ["after", "before"]
    }
}

fn save(path: &str, report: &Value) {
    write(path, serde_json::to_string_pretty(report).unwrap() + "\n")
}

fn cpu(r: &libc::rusage) -> f64 {
    (r.ru_utime.tv_sec + r.ru_stime.tv_sec) as f64
        + (r.ru_utime.tv_usec + r.ru_stime.tv_usec) as f64 / 1e6
}

fn usage() -> libc::rusage {
    let mut r = std::mem::MaybeUninit::uninit();
    // getrusage initializes the complete structure on success.
    unsafe {
        assert_eq!(libc::getrusage(libc::RUSAGE_CHILDREN, r.as_mut_ptr()), 0);
        r.assume_init()
    }
}

fn speed(mut a: Args) {
    let runs = a.runs(3);
    let reduced = a.flag("--reduced");
    let libs = a.many("--library");
    let files = a.many("--source");
    assert!(!files.is_empty(), "expected --source");
    let output = a.take("--output");
    let mut report = json!({
        "executables": {}, "mode": if reduced { "reduced" } else { "default" },
        "libraries": libs, "runs": runs, "sources": [],
    });
    for label in order(0) {
        let path = absolute(&a.required(&format!("--{label}")));
        report["executables"][label] =
            json!({"path":path,"sha256":digest(&fs::read(&path).unwrap())})
    }
    a.done();
    for (i, file) in files.iter().enumerate() {
        let path = absolute(file);
        report["sources"].as_array_mut().unwrap().push(json!({
            "path": path, "sha256": digest(&fs::read(&path).unwrap()),
            "samples": {"before": [], "after": []},
        }));
        let mut expected = None;
        for trial in 0..runs {
            for label in order(trial) {
                let mut command = vec![s(&report["executables"][label]["path"]), "check"];
                if reduced {
                    command.push("--reduced")
                }
                for lib in &libs {
                    command.extend(["--library", lib.as_str()])
                }
                command.push(path.to_str().unwrap());
                let start = cpu(&usage());
                let t = Instant::now();
                let result = Command::new(command[0]).args(&command[1..]).checked();
                let wall = t.elapsed().as_secs_f64();
                let elapsed = cpu(&usage()) - start;
                let hashes = (digest(&result.stdout), digest(&result.stderr));
                if let Some(old) = &expected {
                    assert_eq!(old, &hashes, "output changed: {file}")
                }
                let sample = json!({
                    "command": command, "wall_seconds": wall, "cpu_seconds": elapsed,
                    "stdout_sha256": hashes.0, "stderr_sha256": hashes.1,
                });
                expected = Some(hashes);
                report["sources"][i]["samples"][label]
                    .as_array_mut()
                    .unwrap()
                    .push(sample);
                if let Some(p) = &output {
                    save(p, &report)
                }
                println!(
                    "{file} {label} trial {} {wall:.3}s wall {elapsed:.3}s CPU",
                    trial + 1
                )
            }
        }
        let entry = &mut report["sources"][i];
        let [before, after] = order(0).map(|label| {
            median(
                arr(&entry["samples"][label])
                    .iter()
                    .map(|row| row["wall_seconds"].as_f64().unwrap())
                    .collect(),
            )
        });
        entry["median_wall_seconds"] = json!({"before":before,"after":after});
        entry["speedup"] = json!(before / after);
        if let Some(p) = &output {
            save(p, &report)
        }
        println!(
            "{file} median {before:.3}s -> {after:.3}s, {:.2}x speedup",
            before / after
        )
    }
}

fn conversion(mut a: Args) {
    let depth = a.number("--depth", 12);
    let runs = a.runs(3);
    let cli = a.take("--cli");
    let [case] = &a.0[..] else {
        panic!("expected one case")
    };
    assert!(depth <= 14 && matches!(case.as_str(), "linear" | "type" | "discard" | "demand"));
    // RUSAGE_CHILDREN retains the largest child RSS. Never include a Cargo
    // build in that measurement, even if the user didn't supply a binary.
    let Some(cli) = cli else {
        cmd!(
            env::current_exe().unwrap(),
            "conversion-demand",
            case,
            "--depth",
            depth.to_string(),
            "--runs",
            runs.to_string(),
            "--cli",
            build(true)
        )
        .pass();
        return;
    };
    let cli = absolute(&cli);
    let step = if case == "linear" { "once" } else { "twice" };
    let operand = format!("(foldNat ((x : Nat) => x) (i => {step}) {depth}) 4");
    let f = if case == "discard" { "skip" } else { "take" };
    let body = if case == "type" {
        format!("main = {operand}\n")
    } else {
        format!("p : {f} ({operand}) === 4\np = Refl\nmain = 4\n")
    };
    let tmp = tempdir().unwrap();
    let file = tmp.path().join("main.nk");
    write(&file, format!("{PRELUDE}{body}"));
    // Bound the exponential case even if reduction fails to stop. Limits apply
    // to this task and its children, not to the invoking Cargo process.
    for (resource, limit) in [(libc::RLIMIT_AS, 256 << 20), (libc::RLIMIT_CORE, 0)] {
        let mut r = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        unsafe {
            assert_eq!(libc::getrlimit(resource, &mut r), 0);
            r.rlim_cur = r.rlim_cur.min(limit);
            r.rlim_max = r.rlim_cur;
            assert_eq!(libc::setrlimit(resource, &r), 0)
        }
    }
    use std::os::unix::process::CommandExt;
    let mut times = vec![];
    let mut answers = BTreeSet::new();
    for _ in 0..runs {
        let start = cpu(&usage());
        let out = cmd!(which("timeout"), "8", &cli, "check", "--reduced", &file)
            .arg0("timeout")
            .current_dir(tmp.path())
            .env("PATH", "")
            .output()
            .unwrap();
        times.push(cpu(&usage()) - start);
        let error = String::from_utf8_lossy(&out.stderr);
        let decision =
            if out.status.code() == Some(1) && error.contains("cannot establish evidence") {
                "unproved"
            } else {
                assert!(out.status.success(), "{out:?}");
                "checked"
            };
        answers.insert(decision);
    }
    assert_eq!(answers.len(), 1);
    println!(
        "{case} {depth} {} {:.3} CPU s {} KiB peak",
        answers.first().unwrap(),
        median(times),
        usage().ru_maxrss
    )
}

fn imports(mut a: Args) {
    let runs = a.runs(3);
    let cli = a.cli(true);
    let sizes = if a.flag("--sizes") {
        assert!(!a.0.is_empty());
        a.0.into_iter()
            .map(|s| s.parse::<usize>().unwrap())
            .collect()
    } else {
        a.done();
        vec![512, 1024, 2048]
    };
    let tmp = tempdir().unwrap();
    let dir = tmp.path();
    println!("exports imports seconds");
    for n in sizes {
        assert!(n > 0);
        let pins = (0..n)
            .map(|i| format!("copy-{i}=drv:/nix/store/tool.drv^part{i}\n"))
            .collect::<String>();
        write(dir.join("naktam.lock"), format!("# naktam.lock v2\n{pins}"));
        for width in [1, n] {
            let imports = (0..width)
                .map(|i| format!(r#", x{i} : O.StoreRef = "copy-{i}""#))
                .collect::<String>();
            let exports = (0..n)
                .map(|i| format!(r#"ExportRef "item-{i}" x{}"#, i % width))
                .collect::<Vec<_>>()
                .join(", ");
            write(
                dir.join("main.nk"),
                format!(
                    "!{{ O = \"Std/Object.nk\"{imports} }}\nmain = pure (Exports [{exports}])\n"
                ),
            );
            let mut times = vec![];
            for _ in 0..runs {
                let start = Instant::now();
                let data = cmd!(&cli, "graph", "main.nk")
                    .current_dir(dir)
                    .env("PATH", "")
                    .checked()
                    .stdout;
                times.push(start.elapsed().as_secs_f64());
                let graph: Value = serde_json::from_slice(&data).unwrap();
                assert!(arr(&graph["nodes"]).is_empty());
                assert_eq!(obj(&graph["inputs"]).len(), width);
                assert_eq!(obj(&graph["outputs"]).len(), n);
                for i in 0..n {
                    let j = i % width;
                    let v = &graph["outputs"][format!("item-{i}")];
                    assert_eq!(*v, graph["inputs"][format!("x{j}")]);
                    assert_eq!(v["Selected"]["name"], format!("part{j}"))
                }
            }
            println!("{n:7} {width:7} {:8.3}", median(times))
        }
    }
}

fn baseline(mut a: Args) {
    let cli = a.cli(false);
    a.done();
    let time = |entry: &Path, pins: &[&str]| {
        median(
            (0..3)
                .map(|_| {
                    let t = Instant::now();
                    cmd!(&cli, "check", "--reduced", entry).args(pins).checked();
                    t.elapsed().as_secs_f64()
                })
                .collect(),
        )
    };
    for (file, pins, counts) in [
        ("examples/compat/main.nk", vec![], (2, 2)),
        (
            "tests/build/recipe-dependencies.nk",
            vec![
                "shell=drv:/nix/store/shell.drv",
                "source=store:/nix/store/source",
                "lib=drv:/nix/store/library.drv",
            ],
            (7, 9),
        ),
    ] {
        let secs = time(Path::new(file), &pins);
        let g = cmd!(&cli, "graph", file).args(pins).json();
        assert_eq!((arr(&g["nodes"]).len(), obj(&g["outputs"]).len()), counts);
        println!(
            "{file} median check including replay {secs:.3}s nodes {} exports {}",
            counts.0, counts.1
        )
    }
    let tmp = tempdir().unwrap();
    let file = tmp.path().join("control.nk");
    for extra in ["", r#", B = "Std/Build.nk""#] {
        write(
            &file,
            format!(
                "!{{ O = \"Std/Object.nk\", source : O.StoreRef = \"source\"{extra} }}\nmain = pure (Exports [])\n"
            ),
        );
        println!(
            "empty export{extra}: {:.3}s",
            time(&file, &["source=store:/nix/store/source"])
        )
    }
    let image = tmp.path().join("native");
    cmd!(cli, "native", "examples/native.nk", "--output", &image).checked();
    println!(
        "examples/native.nk image bytes {}",
        fs::metadata(image).unwrap().len()
    )
}

fn graphs(mut a: Args) {
    let cli = a
        .take("--naktam")
        .map(|p| absolute(&p))
        .unwrap_or_else(|| a.cli(false));
    a.done();
    let tmp = tempdir().unwrap();
    let dir = tmp.path();
    let check = || {
        let mut c = cmd!(&cli, "check");
        c.current_dir(dir)
            .env("XDG_CACHE_HOME", dir.join("cache"))
            .env("XDG_STATE_HOME", dir.join("state"));
        c
    };
    let mut results = vec![];
    let mut seed = 787411u64;
    for i in 0..36 {
        let folder = dir.join(i.to_string());
        fs::create_dir(&folder).unwrap();
        let value = i / 3 % 3;
        let bump = i % 5 == 0;
        let expr = if bump { "n + 1" } else { "n" };
        let invalid = i % 4 == 1;
        let claim = 2 * value + i32::from(bump) + i32::from(invalid);
        let mut deps = vec!['B', 'C', 'E', 'F'];
        if i % 2 != 0 {
            deps.push('A')
        }
        if i % 3 != 0 {
            deps.push('D')
        }
        for n in (1..deps.len()).rev() {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            deps.swap(n, (seed >> 32) as usize % (n + 1))
        }
        let imports = deps
            .iter()
            .map(|k| format!("{k} = \"{k}.nk\""))
            .collect::<Vec<_>>()
            .join(", ");
        write(
            folder.join("A.nk"),
            format!("x : Nat\nx = {value}\n{{ x }}\n"),
        );
        write(
            folder.join("B.nk"),
            "!{ A = \"A.nk\" }\ny : Nat\ny = A.x + A.x\n{ y }\n",
        );
        write(
            folder.join("C.nk"),
            format!("id = (n : Nat) => {expr}\n{{ id }}\n"),
        );
        write(folder.join("D.nk"), "w = 1\n{ w }\n");
        write(
            folder.join("E.nk"),
            "Box ::= { Pack : Nat -> Box; }\nwrap : Nat -> Box\nwrap = n => Pack n\n{ Box, Pack, wrap }\n",
        );
        write(
            folder.join("F.nk"),
            "!{ E = \"E.nk\" }\nread : E.Box -> Nat\nread = \\{ E.Pack n => n; }\n{ read }\n",
        );
        let path = format!("{i}/Main.nk");
        write(
            dir.join(&path),
            format!(
                "!{{ {imports} }}\nr = F.read (E.wrap (C.id B.y))\nvalid : r === {claim}\nvalid = Refl\nmain = r\n"
            ),
        );
        let result = check().arg(&path).output().unwrap();
        assert_eq!(result.status.code(), Some(i32::from(invalid)));
        assert_eq!(result.stderr.is_empty(), !invalid);
        results.push((
            path,
            invalid.then(|| String::from_utf8(result.stderr).unwrap()),
        ))
    }
    let rows = results
        .iter()
        .chain(results.iter().rev())
        .collect::<Vec<_>>();
    for flags in [&[][..], &["--reduced", "--cache"]] {
        let batch = check()
            .arg("--batch")
            .args(flags)
            .args(rows.iter().map(|(path, _)| path))
            .output()
            .unwrap();
        assert_eq!(batch.status.code(), Some(1));
        let text = String::from_utf8(batch.stdout).unwrap();
        assert_eq!(text.lines().count(), rows.len());
        let mut hits = [0; 2];
        for (line, (path, error)) in text.lines().zip(&rows) {
            let v: Value = serde_json::from_str(line).unwrap();
            assert_eq!(v["file"], *path);
            assert_eq!(v["error"], json!(error));
            for (i, key) in ["reused", "kernel_reused"].iter().enumerate() {
                hits[i] += v[key].as_u64().unwrap_or(0)
            }
        }
        assert!(hits.iter().all(|n| *n > 0));
        println!(
            "{flags:?}: {} results matched, {} proposal and {} kernel hits",
            rows.len(),
            hits[0],
            hits[1]
        )
    }
}

pub fn run(task: &str, a: Args) {
    match task {
        "check-speed" => speed(a),
        "check-graphs" => graphs(a),
        "editor-speed" => editor::run(a),
        "parallel" => parallel::run(a),
        "import-scale" => imports(a),
        "derivation-baseline" => baseline(a),
        "conversion-demand" => conversion(a),
        _ => unreachable!(),
    }
}

const PRELUDE: &str = r#"once : (Nat -> Nat) -> Nat -> Nat
once = f => x => f x
twice : (Nat -> Nat) -> Nat -> Nat
twice = f => x => f (f x)
skip : Nat -> Nat
skip = x => 4
take : Nat -> Nat
take = x => x
"#;
