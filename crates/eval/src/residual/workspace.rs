// Runtime for checked workspace continuations. Local actions are jobs, not
// memoized values: memoizing the Job does not memoize its invocation.
use std::{
    os::unix::fs::{PermissionsExt, symlink},
    path::{Component, Path, PathBuf},
};
fn series(prefix: Vec<V>, tail: V) -> V {
    Job(Rc::new(move |pending| {
        for op in &prefix {
            force(&step_job(op, pending)?);
        }
        Some(force(&step_job(&tail, pending)?))
    }))
}
fn local(args: Vec<V>) -> V {
    if args.len() < 4 {
        return function(move |x| {
            let mut xs = args.clone();
            xs.push(x);
            local(xs)
        });
    }
    LocalStep(Rc::new(args))
}
fn resolve_output(s: String) -> String {
    const OUT: &str = "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9";
    if s.contains(OUT) {
        s.replace(OUT, &var("out"))
    } else {
        s
    }
}
fn perform_local(args: &[V]) -> V {
    assert!(LIVE.get(), "workspace effects require a live handler");
    let resolve = |x: &V| {
        let Text(s, refs) = force(x) else {
            panic!("expected workspace text")
        };
        assert!(
            refs.iter().all(|r| r.ready),
            "workspace dependency not available; publish and load it before entering the workspace"
        );
        resolve_output(s)
    };
    let xs = items(&args[1]).iter().map(resolve).collect::<Vec<_>>();
    let vars = items(&args[2]).iter().map(resolve).collect::<Vec<_>>();
    let data = octets(&args[3]).expect("invalid workspace octet");
    bytes(&perform(&plain(&args[0]), &xs, &vars, &data))
}
// Resolve writable paths lexically, rejecting parent traversal and symlink
// components (including a destination planted by an earlier command).
fn checked_path(name: &str) -> PathBuf {
    let path = Path::new(name);
    let mut base = PathBuf::new();
    let relative = if path.is_absolute() {
        base = PathBuf::from(var("out"));
        assert!(!base.is_symlink(), "symlink output");
        path.strip_prefix(&base).expect("outside workspace")
    } else {
        path
    };
    for component in relative.components() {
        assert!(
            matches!(component, Component::CurDir | Component::Normal(_)),
            "path escapes workspace"
        );
        base.push(component);
        assert!(!base.is_symlink(), "symlink in workspace path: {name}");
    }
    assert!(!base.as_os_str().is_empty());
    base
}
fn destination(name: &str) -> PathBuf {
    let p = checked_path(name);
    if (!p.is_absolute() || p != Path::new(&var("out")))
        && let Some(parent) = p.parent()
    {
        fs::create_dir_all(parent).unwrap();
    }
    p
}
fn immutable(path: &str) -> &Path {
    let p = Path::new(path);
    assert!(
        p.starts_with("/nix/store") && !p.components().any(|c| c == Component::ParentDir),
        "expected immutable input"
    );
    p
}
// The root comes from a declared immutable input. Check each component
// before descending: even a symlink to another store object is not a member.
fn read_member(root: &Path, parts: &[String]) -> Vec<u8> {
    assert!(!parts.is_empty(), "empty member path");
    let mut file = root.to_owned();
    for part in parts {
        assert!(
            !matches!(part.as_str(), "" | "." | "..") && !part.contains(['/', '\0']),
            "invalid member component"
        );
        assert!(
            fs::symlink_metadata(&file).is_ok_and(|m| m.is_dir()),
            "expected member directory: {}",
            file.display()
        );
        file.push(part);
    }
    assert!(
        fs::symlink_metadata(&file).is_ok_and(|m| m.is_file()),
        "expected regular member file: {}",
        file.display()
    );
    fs::read(&file).unwrap_or_else(|e| panic!("cannot read {}: {e}", file.display()))
}
fn perform(op: &str, xs: &[String], vars: &[String], data: &[u8]) -> Vec<u8> {
    match (op, xs) {
        ("run" | "capture", [exe, args @ ..]) => {
            let mut cmd = Command::new(exe);
            cmd.args(args);
            for binding in vars {
                let (k, v) = binding.split_once('=').expect("invalid process binding");
                assert!(!k.is_empty());
                cmd.env(k, v);
            }
            // A failed tool is a build failure, not a runtime invariant
            // violation. Keep its stderr and never publish partial stdout.
            let result = if op == "capture" {
                cmd.stderr(Stdio::inherit())
                    .output()
                    .map(|out| (out.status, out.stdout))
            } else {
                cmd.status().map(|status| (status, Vec::new()))
            };
            let error = match result {
                Ok((status, stdout)) if status.success() => return stdout,
                Ok((status, _)) => status.to_string(),
                Err(error) => error.to_string(),
            };
            eprintln!("naktam builder: workspace {op} failed: {exe}: {error}");
            std::process::exit(1);
        }
        ("platform", [host]) => assert_eq!(host, "x86_64-linux", "incompatible workspace platform"),
        ("tool", [dest, src]) => {
            let meta = fs::metadata(immutable(src)).unwrap();
            assert!(
                meta.is_file() && meta.permissions().mode() & 0o111 != 0,
                "not an executable: {src}"
            );
            symlink(src, destination(dest)).unwrap();
        }
        ("same", [x, y]) => {
            use std::os::unix::fs::MetadataExt;
            let id = |p: &str| {
                let m = fs::metadata(immutable(p)).unwrap();
                (m.dev(), m.ino())
            };
            assert_eq!(id(x), id(y), "provider mismatch: {x}, {y}");
        }
        ("line", [file, line]) => assert_eq!(
            fs::read_to_string(immutable(file))
                .unwrap()
                .trim_end_matches('\n'),
            line,
            "provider mismatch: {file}"
        ),
        ("read", [path]) => return fs::read(checked_path(path)).unwrap(),
        ("member", [root, parts @ ..]) => return read_member(immutable(root), parts),
        ("write", [path, text]) => fs::write(destination(path), text).unwrap(),
        ("binary", [path]) => fs::write(destination(path), data).unwrap(),
        ("mkdir", [path]) => fs::create_dir_all(checked_path(path)).unwrap(),
        ("copy" | "exe" | "import", [dest, src]) => {
            let from = if op == "import" {
                immutable(src).to_owned()
            } else {
                checked_path(src)
            };
            let to = destination(dest);
            fs::copy(&from, &to).unwrap_or_else(|e| panic!("{src} -> {dest}: {e}"));
            if op == "exe" {
                fs::set_permissions(to, fs::Permissions::from_mode(0o755)).unwrap();
            }
        }
        ("rewrite", [dest, src, changes @ ..]) => {
            let mut text = fs::read_to_string(checked_path(src)).unwrap();
            assert!(!text.contains('\0') && changes.len() % 2 == 0);
            for change in changes.chunks_exact(2) {
                assert!(!change[0].is_empty());
                text = text.replace(&change[0], &change[1]);
            }
            fs::write(destination(dest), text).unwrap();
        }
        ("link", [dest, src]) => {
            let target = checked_path(src);
            let link = destination(dest);
            let mut parent = link.parent().unwrap();
            let mut relative = PathBuf::new();
            while !target.starts_with(parent) {
                relative.push("..");
                parent = parent.parent().expect("unrelated paths");
            }
            relative.push(target.strip_prefix(parent).unwrap());
            symlink(relative, link).unwrap();
        }
        ("files", [dest, src, exclude]) => {
            let dir = checked_path(dest);
            fs::create_dir_all(&dir).unwrap();
            for entry in fs::read_dir(checked_path(src)).unwrap() {
                let entry = entry.unwrap();
                if entry.file_type().unwrap().is_file() && entry.file_name() != exclude.as_str() {
                    let to = dir.join(entry.file_name());
                    assert!(!to.is_symlink());
                    fs::copy(entry.path(), to).unwrap();
                }
            }
        }
        _ => panic!("invalid workspace operation {op}"),
    }
    vec![]
}
fn finish_workspace(v: V) {
    let kind = var("naktamProduct");
    if kind == "outputs" {
        return;
    }
    let out = var("out");
    if kind == "bytes" {
        fs::write(checked_path(&out), octets(&v).unwrap()).unwrap();
    }
    let meta = fs::symlink_metadata(&out).expect("missing workspace product");
    assert!(
        match kind.as_str() {
            "directory" => meta.is_dir(),
            "file" | "bytes" => meta.is_file(),
            "executable" => meta.is_file() && meta.permissions().mode() & 0o111 != 0,
            _ => false,
        },
        "expected {kind} output"
    );
}

// A generator schedules a child *before* entering its effectful callback.
// The child replays just the pure prefix, with earlier producer identities
// supplied as data instead of making RPC calls. It exits at publication.
thread_local! {
    static PRODUCERS: RefCell<Vec<Artifact>> = RefCell::new(vec![]);
    static USED_WAITS: Cell<usize> = Cell::new(0);
    static LIVE: Cell<bool> = Cell::new(false);
}
use std::cell::{Cell, RefCell};
fn replayed() -> Option<Artifact> {
    assert!(
        !LIVE.get(),
        "cannot expand dependencies inside a workspace; publish local state first"
    );
    let i = PRODUCERS.with_borrow(Vec::len);
    let raw = env::var(format!("naktamPast{i}")).ok()?;
    let mut it = raw.split_whitespace();
    let drv = it.next().unwrap().to_owned();
    let mut outputs = BTreeMap::new();
    while let Some(k) = it.next() {
        outputs.insert(k.into(), it.next().unwrap().into());
    }
    Some(remember(Artifact {
        drv,
        selected: String::new(),
        path: String::new(),
        ready: false,
        outputs,
    }))
}
fn remember(a: Artifact) -> Artifact {
    PRODUCERS.with_borrow_mut(|xs| xs.push(a.clone()));
    a
}
fn dynamic_workspace(mut worker: Vec<V>) -> V {
    // The optional prefix contains the worker key and checked adapters.
    // The last six arguments are always the original workspace operands.
    let args = worker.split_off(worker.len() - 6);
    Job(Rc::new(move |pending| {
        // A workspace replays a positional prefix of producer identities.
        // A blocked sibling may still add producers to that prefix. Do not
        // schedule effects under an incomplete (and hence unstable) key.
        if !pending.is_empty() {
            return None;
        }
        if let Some(a) = replayed() {
            return Some(Object(a));
        }
        assert_eq!(plain(&args[1]), "x86_64-linux");
        if env::var_os("naktamProduct").is_some() {
            LIVE.set(true);
            let v = run(&apply(args[5].clone(), local(vec![])));
            finish_workspace(v);
            std::process::exit(0)
        }
        let names: Vec<_> = items(&args[2]).iter().map(plain).collect();
        assert!(
            names.iter().all(|key| !key.starts_with("naktam")),
            "reserved workspace output name"
        );
        if let [slot, received, finish] = worker.as_slice()
            && names == ["out"]
            && plain(&args[4]) == "bytes"
        {
            // Describe commands, never run them. Only the worker executes IO.
            LIVE.set(true);
            let script = command_plan(&args[5], [finish, received]);
            LIVE.set(false);
            if let Some(argv) = script {
                let builder = var(&plain(slot));
                let mut inputs = Inputs::default();
                inputs.srcs.insert(base(&builder));
                let argv = argv.iter().map(|x| inputs.string(x)).collect();
                let vars = BTreeMap::from([
                    ("PATH".into(), inputs.string(&args[3])),
                    ("naktamProduct".into(), plain(&args[4])),
                ]);
                return Some(Object(inputs.add(
                    plain(&args[0]),
                    plain(&args[1]),
                    builder,
                    argv,
                    vars,
                    names,
                    None,
                    true,
                )));
            }
        }
        let mut inputs = Inputs::default();
        let argv: Vec<_> = env::args().skip(1).collect();
        inputs.srcs.insert(base(&var("builder")));
        let mut vars: BTreeMap<_, _> = env::vars()
            .filter(|(k, _)| k.starts_with("naktamRef"))
            .collect();
        // A selected artifact has a producer even when its path is known.
        // A bare producer is itself an input source, not a request for out.
        for (i, p) in argv.iter().enumerate() {
            let input = artifact(&capture(i));
            if input.selected.is_empty() {
                inputs.srcs.insert(base(p));
                // Only imports marked deferred (not arbitrary bare producers)
                // must have their checked selection ready in the replay child.
                let key = format!("naktamDeferred{i}");
                if let Ok(name) = env::var(&key) {
                    vars.insert(key, inputs.string(&render(Object(input.select(name)))));
                }
            } else {
                inputs.string(&render(Object(input)));
            }
        }
        for n in 0..USED_WAITS.get() {
            let key = format!("naktamWait{n}");
            let old = var(&key);
            inputs.srcs.insert(base(old.split_once(' ').unwrap().1));
            vars.insert(key, old);
        }
        PRODUCERS.with_borrow(|xs| {
            for (i, a) in xs.iter().enumerate() {
                let mut raw = a.drv.clone();
                for (k, v) in &a.outputs {
                    raw += &format!(" {k} {v}");
                }
                vars.insert(format!("naktamPast{i}"), raw);
            }
        });
        vars.insert("PATH".into(), inputs.string(&args[3]));
        vars.insert("naktamProduct".into(), plain(&args[4]));
        Some(Object(inputs.add(
            plain(&args[0]),
            plain(&args[1]),
            var("builder"),
            argv,
            vars,
            names,
            None,
            true,
        )))
    }))
}

// Inspect only inert local operations. Do not step a Job:
// a read, both, failBuild or any other opaque action requires normal replay.
fn command_plan(body: &V, adapters: [&V; 2]) -> Option<Vec<V>> {
    let mut job = apply(body.clone(), local(vec![]));
    let mut stack = vec![];
    let mut argv = vec![];
    loop {
        let value = match force(&job) {
            BindJob(pair) => {
                stack.push(pair.1.clone());
                job = pair.0.clone();
                continue;
            }
            Return(x) => (*x).clone(),
            LocalStep(args) => {
                let [op, xs, vars, data] = args.as_slice() else {
                    return None;
                };
                let op = plain(op);
                if !matches!(op.as_str(), "run" | "capture") || !items(data).is_empty() {
                    return None;
                }
                let (xs, vars) = (items(xs), items(vars));
                argv.push(text(&format!("{}:{}", xs.len(), vars.len())));
                argv.extend(xs.iter().chain(vars.iter()).cloned());
                if op == "capture" {
                    if stack.len() != adapters.len() {
                        return None;
                    }
                    for (actual, expected) in stack.iter().zip(adapters) {
                        let (Function(_, a), Function(_, b)) = (force(actual), force(expected))
                        else {
                            return None;
                        };
                        if !Rc::ptr_eq(&a, &b) {
                            return None;
                        }
                    }
                    return Some(argv);
                }
                // Successful run has no result data. Failure still stops the
                // worker before executing any subsequent command.
                list(vec![])
            }
            _ => return None,
        };
        job = apply(stack.pop()?, value);
    }
}

// Each command is framed by its argv and environment lengths. The last
// command is the only capture. Do not split strings or scan for store paths.
fn run_commands() {
    let argv = env::args().skip(1).map(resolve_output).collect::<Vec<_>>();
    let mut rest = argv.as_slice();
    loop {
        let (header, args) = rest.split_first().expect("missing command");
        let (argc, envc) = header.split_once(':').expect("invalid command frame");
        let (xs, args) = args.split_at(argc.parse().unwrap());
        let (vars, tail) = args.split_at(envc.parse().unwrap());
        if tail.is_empty() {
            let data = perform("capture", xs, vars, &[]);
            let receive = invoke(0, &Env::new());
            let finish = invoke(1, &Env::new());
            finish_workspace(run(&bind(apply(receive, bytes(&data)), finish)));
            return;
        }
        perform("run", xs, vars, &[]);
        rest = tail;
    }
}
