use super::*;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::time::Duration;

// Invoked by the compiled actions fixture; synchronize through the isolated work directory.
pub fn worker(args: &[String]) {
    let name = &args[0];
    let parent = env::var("WORKER").unwrap();
    if name == "link" {
        assert_eq!(parent, "parent");
        for child in ["first", "second", "third"] {
            assert!(Path::new(&format!("{child}.done")).exists())
        }
        return;
    }
    assert_eq!(&args[1..], ["join", "", "arg spawn", "$(literal)"]);
    assert_eq!(&parent, name);
    if env::var("NIX_BUILD_CORES").unwrap() == "1" {
        writeln!(
            fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open("order")
                .unwrap(),
            "{name}"
        )
        .unwrap()
    } else if name == "third" {
        assert!(Path::new("first.done").exists() || Path::new("second.done").exists())
    } else {
        write(format!("{name}.ready"), []);
        while !Path::new("first.ready").exists() || !Path::new("second.ready").exists() {
            std::thread::sleep(Duration::from_millis(10))
        }
        if env::var("FAIL").unwrap() == "yes" {
            if name == "first" {
                std::process::exit(17)
            }
            std::thread::sleep(Duration::from_millis(100))
        }
    }
    write(format!("{name}.done"), []);
}

fn compile(cli: &Path, file: impl AsRef<Path>, out: &Path) -> Vec<String> {
    serde_json::from_value(
        cmd!(cli, "native", file.as_ref(), "--output", out)
            .env("PATH", "")
            .env("NAKTAM_IMAGE_CACHE", "0")
            .json(),
    )
    .unwrap()
}

fn timed(exe: &Path) -> Command {
    use std::os::unix::process::CommandExt;
    let mut cmd = cmd!(which("timeout"), "10", exe);
    cmd.arg0("timeout");
    cmd
}

fn contains(bytes: &[u8], v: &[u8]) -> bool {
    bytes.windows(v.len()).any(|w| w == v)
}

pub fn io(cli: &Path) {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let builder = root.join("builder");
    let args = compile(cli, "tests/machine/actions.nk", &builder);
    let image = fs::read(&builder).unwrap();
    assert!(
        image.starts_with(b"\x7fELF")
            && !contains(&image, b"$(literal)")
            && !contains(&image, b"@key@")
    );
    for (cores, fail) in [("2", "no"), ("1", "no"), ("2", "yes")] {
        let work = root.join(format!("{cores}-{fail}"));
        fs::create_dir(&work).unwrap();
        let out = work.join("output");
        write(work.join("source"), "@key@:@key@");
        symlink(env::current_exe().unwrap(), work.join("xtask")).unwrap();
        let status = timed(&builder)
            .args(&args)
            .current_dir(&work)
            .env("WORKER", "parent")
            .env("PATH", &work)
            .env("NIX_BUILD_CORES", cores)
            .env("FAIL", fail)
            .env("out", &out)
            .status()
            .unwrap();
        assert_eq!(status.code(), Some(if fail == "yes" { 17 } else { 0 }));
        assert!(work.join("second.done").exists());
        assert_eq!(out.join("done").exists(), fail == "no");
        assert_eq!(read(out.join("empty")), "");
        assert_eq!(
            fs::read_link(out.join("link")).unwrap(),
            Path::new("a b/result")
        );
        assert_eq!(read(out.join("link")), "line\nvalue:line\nvalue");
        assert_eq!(read(work.join("source")), "@key@:@key@");
        if cores == "1" {
            assert_eq!(read(work.join("order")), "first\nsecond\nthird\n")
        }
    }
    let work = root.join("reject");
    fs::create_dir(&work).unwrap();
    symlink(root, work.join("escape")).unwrap();
    write(work.join("source"), "@key@");
    for i in 0..6 {
        let mut bad = args.clone();
        match i {
            0 => {
                bad.pop();
            }
            1 => bad.push("extra".into()),
            2 => bad[5] = "../escaped".into(),
            3 => bad[5] = "escape/escaped".into(),
            _ => {
                bad[1] = if i == 4 { "absent" } else { "" }.into();
                bad[5] = args[0].clone()
            }
        }
        let o = timed(&builder)
            .args(bad)
            .current_dir(&work)
            .env("out", &work)
            .output()
            .unwrap();
        assert!(!o.status.success() && contains(&o.stderr, b"naktam-io:"));
        assert!(!root.join("escaped").exists() && !work.join("generated").exists());
        assert_eq!(read(work.join("source")), "@key@")
    }
    files(cli, root);
    standalone(cli, root);
}

fn files(cli: &Path, root: &Path) {
    let work = root.join("files");
    let docs = work.join("docs");
    fs::create_dir_all(docs.join("nested")).unwrap();
    let mut data = (0..=255u8).collect::<Vec<_>>().repeat(257);
    let mut shorter = data.clone();
    shorter.extend(b"\0z");
    data.extend(b"\0xxxxzxx");
    write(work.join("input"), &data);
    write(docs.join("keep me"), &data);
    write(docs.join("empty"), []);
    write(docs.join("discard9a.tmp"), []);
    symlink(work.join("input"), docs.join("escape")).unwrap();
    let builder = root.join("copy");
    let build = || compile(cli, "tests/machine/native-files.nk", &builder);
    let args = build();
    let image = fs::read(&builder).unwrap();
    assert_eq!(args, build());
    assert_eq!(image, fs::read(&builder).unwrap());
    for cores in ["2", "0", "invalid"] {
        let out = work.join(cores);
        if cores == "0" {
            fs::create_dir_all(out.join("docs")).unwrap()
        }
        timed(&builder)
            .args(&args)
            .current_dir(&work)
            .env_clear()
            .env("out", &out)
            .env("NIX_BUILD_CORES", cores)
            .pass();
        for p in [
            "first",
            "second",
            "original",
            "bin/tool",
            "docs/keep me",
            "links/relative",
        ] {
            assert_eq!(fs::read(out.join(p)).unwrap(), data)
        }
        assert_eq!(fs::read(out.join("shorter")).unwrap(), shorter);
        assert_eq!(read(out.join("third")), "");
        assert_eq!(
            fs::read_link(out.join("links/relative")).unwrap(),
            Path::new("../original")
        );
        let meta = |p| fs::metadata(out.join(p)).unwrap();
        assert_eq!(meta("bin/tool").ino(), meta("bin/alias").ino());
        assert_eq!(meta("bin/tool").mode() & 0o777, 0o755);
        assert_eq!(meta("original").mode() & 0o111, 0);
        assert_eq!(fs::read_dir(out.join("docs")).unwrap().count(), 2);
        assert!(out.join("docs/empty").is_file())
    }
    let out = work.join("collision");
    fs::create_dir(&out).unwrap();
    write(out.join("docs"), "keep");
    let o = timed(&builder)
        .args(&args)
        .current_dir(work)
        .env_clear()
        .env("out", &out)
        .output()
        .unwrap();
    assert!(!o.status.success() && contains(&o.stderr, b"not a directory"));
    assert_eq!(read(out.join("docs")), "keep")
}

fn standalone(cli: &Path, root: &Path) {
    let program = root.join("standalone");
    assert!(compile(cli, "examples/native.nk", &program).is_empty());
    let hello = || {
        assert_eq!(
            timed(&program).env_clear().checked().stdout,
            b"Hello, Naktam!\n"
        )
    };
    hello();
    let graph = cmd!(cli, "graph", "examples/native.nk")
        .env("PATH", "")
        .json();
    assert_eq!(graph["outputs"], json!({"default":{"Node":0}}));
    assert_eq!(graph["nodes"][0]["published"], json!({"args":[]}));
    let bin = root.join("args");
    let path = root.join("selected.nk");
    for entry in [
        r#"ExportStore "default" (refStore exe)"#,
        r#"ExportRef "default" exe"#,
    ] {
        write(&path, SELECTED.replace("ENTRY", entry));
        let args = compile(cli, &path, &bin);
        assert_eq!(args, ["two words"]);
        assert_eq!(
            timed(&bin).args(args).env_clear().status().unwrap().code(),
            Some(116)
        )
    }
    for (src, error) in [
        ("main = True", "expected"),
        ("main = pure (Exports [])", "`default`"),
        (
            r#"main = bind (store (pure "text")) (r => pure (Exports [ExportStore "default" (refStore r)]))"#,
            "M.publish",
        ),
        (
            r#"!{ Object = "Std/Object.nk", other : Object.ProducerRef = "other" } main = pure (Exports [ExportDrv "default" other])"#,
            "use build",
        ),
    ] {
        write(&path, src);
        let result = cmd!(cli, "native", &path, "other", "--output", &program)
            .env("PATH", "")
            .output()
            .unwrap();
        assert!(!result.status.success() && contains(&result.stderr, error.as_bytes()))
    }
    hello();
    let args = compile(cli, "tests/native-machine.nk", &bin);
    assert_eq!(args, ["skip", "use"]);
    assert_eq!(
        timed(&bin)
            .args(args)
            .env_clear()
            .env("KEY", "value")
            .status()
            .unwrap()
            .code(),
        Some(44)
    );
    write(root.join("Backend.nk"), "{ lower = linuxX86_64 }");
    let image = |name: &str, src: &str| {
        let file = root.join(format!("{name}.nk"));
        write(&file, src);
        assert!(compile(cli, file, &bin).is_empty());
        assert_eq!(timed(&bin).env_clear().status().unwrap().code(), Some(42));
        fs::read(&bin).unwrap()
    };
    assert_eq!(image("literal", LITERAL), image("product", PRODUCT));
}

const LITERAL: &str = r#"main : { image : NativeImage, args : List Text }
main = { args = [], image = linuxX86_64 0 [
  { name = "main", params = [], body = [
    { name = "", value = 42, op = "const" },
    { op = "return", name = "", value = 0 }
  ] }
] }"#;
const PRODUCT: &str = r#"!{ M = "Backend.nk", R = "Std/Record.nk" }
lower = M.lower 0
empty : List Text
empty = []
token = (op : Text) => (n : Nat) =>
  R.insert "name" "" (R.insert "op" op (R.insert "value" n R.empty))
entry = R.insert "body" [token "const" 42, token "return" 0]
  (R.insert "name" "main" (R.insert "params" empty R.empty))
main = { image = lower [entry], args = empty }"#;
const SELECTED: &str = r#"!{ M = "Std/Machine.nk" }
main = bind (M.publish "args" (M.compile [] ["two words"] [M.ret (M.byte M.arg)])) (exe =>
  pure (Exports [ENTRY]))
"#;
const INDEPENDENT: &str = r#"!{ Object = "Std/Object.nk", source : Object.StoreRef = "source", X = "Std/Bytes.nk", B = "Std/Build.nk", L = "Std/List.nk",
    P = "Std/Path.nk", F = "Std/File.nk", T = "Std/Platform.nk", Perm = "Std/Permission.nk" }
main = {
  repeat = n => x => foldNat X.empty (i => acc => X.append x acc) n;
  twice = repeat 2;
  job = X.persist (B.map twice (X.read source));
  env = B.environment Perm.build (T.Linux T.X86_64) "";
  direct = B.workspace env "minimal" P.File (w => F.outputText w P.outputFile "hello");
  bind job (r => bind direct (file => pure (Exports [B.exportRef "default" r, B.exportRef "file" file])))
}
"#;
// Require a standalone x86-64 PIE without interpreter, writable code or DT_NEEDED.
fn validate(image: &[u8]) {
    assert!(image.starts_with(b"\x7fELF\x02\x01"));
    assert_eq!(&image[16..20], b"\x03\0\x3e\0");
    let word = |p: usize| u16::from_le_bytes(image[p..p + 2].try_into().unwrap()) as usize;
    let long = |p: usize| u64::from_le_bytes(image[p..p + 8].try_into().unwrap()) as usize;
    let mut flags = BTreeSet::new();
    for i in 0..word(56) {
        let p = long(32) + i * word(54);
        let kind = long(p) as u32;
        let perms = long(p) >> 32;
        let start = long(p + 8);
        let size = long(p + 32);
        match kind {
            3 => panic!("PT_INTERP"),
            1 => {
                assert!(start + size <= image.len() && size <= long(p + 40));
                assert_ne!(perms & 3, 3);
                flags.insert(perms);
            }
            2 => {
                for i in (start..start + size).step_by(16) {
                    assert_ne!(long(i), 1, "DT_NEEDED")
                }
            }
            _ => {}
        }
    }
    assert!(BTreeSet::from([4, 5, 6]).is_subset(&flags));
}

pub fn independent(cli: &Path) {
    let tmp = tempdir().unwrap();
    let dir = tmp.path();
    symlink(which("nix"), dir.join("nix")).unwrap();
    let mut artifacts = vec![];
    for project in ["a", "different project"] {
        let root = dir.join(project);
        fs::create_dir(&root).unwrap();
        write(root.join("main.nk"), INDEPENDENT);
        write(root.join("input"), project);
        let source = cmd!("nix", "store", "add", root.join("input")).text();
        let result = cmd!(
            cli,
            "add",
            root.join("main.nk"),
            format!("source=store:{source}")
        )
        .current_dir(&root)
        .env("PATH", dir)
        .env(
            "NIX_CONFIG",
            "allow-import-from-derivation = false\nextra-experimental-features = nix-command",
        )
        .env("NAKTAM_IMAGE_CACHE", "0")
        .env("XDG_CACHE_HOME", root.join("cache"))
        .env("TMPDIR", &root)
        .json();
        for key in ["default", "file"] {
            let path = s(&result[key])
                .trim_start_matches("drv:")
                .split('^')
                .next()
                .unwrap();
            let spec = &cmd!("nix", "derivation", "show", path).json()["derivations"][base(path)];
            let builder = s(&spec["builder"]);
            assert_eq!(spec["inputs"]["drvs"], json!({}));
            assert!(spec["env"].get("naktamClient").is_none());
            let args = strings(&spec["args"]);
            let mut expected = BTreeSet::from([base(builder)]);
            if args.contains(&source.as_str()) {
                expected.insert(base(&source));
            }
            assert_eq!(
                strings(&spec["inputs"]["srcs"])
                    .into_iter()
                    .collect::<BTreeSet<_>>(),
                expected
            );
            let image = fs::read(builder).unwrap();
            validate(&image);
            for text in [root.to_str().unwrap(), "naktam_eval::", "naktam_syntax::"] {
                assert!(!contains(&image, text.as_bytes()))
            }
            let out = dir.join(format!("out-{key}"));
            let data = dir.join("bytes");
            let args = args
                .into_iter()
                .map(|a| {
                    if a == source {
                        data.display().to_string()
                    } else {
                        a.replace(dynamic::OUT, out.to_str().unwrap())
                    }
                })
                .collect::<Vec<_>>();
            artifacts.push((image, args, out, key));
        }
        fs::remove_dir_all(root).unwrap()
    }
    write(dir.join("bytes"), b"\0\xff");
    for i in 0..2 {
        let (image, args, out, key) = &artifacts[i + 2];
        assert_eq!(image, &artifacts[i].0);
        let exe = dir.join(key);
        write(&exe, image);
        fs::set_permissions(&exe, fs::Permissions::from_mode(0o755)).unwrap();
        let mut c = Command::new(exe);
        c.args(args)
            .current_dir(dir)
            .env_clear()
            .env("PATH", "")
            .env("out", out);
        if i == 1 {
            c.env("naktamProduct", "file");
        }
        c.pass();
        assert_eq!(
            fs::read(out).unwrap(),
            if i == 1 {
                &b"hello"[..]
            } else {
                b"\0\xff\0\xff"
            }
        );
    }
}
