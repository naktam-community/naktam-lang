//! All checks run offline. Git fetches use only a local remote.
mod offline;
use offline::{read, run};
use serde_json::json;
use std::{fs, path::Path, process::Command};

fn write(dir: &Path, file: &str, text: &str) {
    let path = dir.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}
fn fails(dir: &Path, args: &[&str], expected: &str) {
    let out = run(dir, args);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && out.stdout.is_empty() && error.contains(expected),
        "{args:?}: {error}"
    );
}

#[test]
fn transitive_diamond_resolves_from_entry_and_freezes_only_linked_sources() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(
        d,
        "app/naktam.toml",
        "[package]\nname = \"App\"\nsource = \".\"\n\n[dependencies]\nLib = { path = \"../lib\" }\nBase = { path = \"../shared\" }\n",
    );
    write(
        d,
        "lib/naktam.toml",
        "[package]\nname = \"Lib\"\nsource = \"src\"\npublic = [\"Api.nk\"]\n\n[dependencies]\nBase = { path = \"../shared\" }\n",
    );
    write(d, "lib/src/Api.nk", "!{ X = \"Base/N.nk\" }\n{ n = X.n }");
    write(d, "shared/src/N.nk", "{ n = 21 }");
    write(
        d,
        "shared/naktam.toml",
        "[package]\nname = \"Base\"\nsource = \"src\"\npublic = [\"N.nk\"]\n",
    );
    let entry = "app/tests/main.nk";
    write(
        d,
        entry,
        "!{ L = \"Lib/Api.nk\", X = \"Base/N.nk\" }\nmain = L.n + X.n",
    );
    assert!(run(d, &["package", "resolve", "app"]).status.success());
    assert_eq!(read(d, &["eval", entry]), 42);
    assert!(run(d, &["freeze", entry]).status.success());
    let snapshot = fs::read_to_string(d.join("app/tests/naktam.sources")).unwrap();
    assert_eq!(
        snapshot.matches("\"name\": \"library/Base/N.nk\"").count(),
        1
    );
    assert!(!snapshot.contains(d.to_str().unwrap()));
    // A flat v1 lock exposed even transitive imports. Keep its behavior,
    // including conflicts and explicit overrides, until a new resolve.
    let digest = |path| naktam_db::packages::source_digest(&d.join(path)).unwrap();
    write(
        d,
        "app/naktam.package.lock",
        &format!(
            r#"version = 1
[packages.Base]
digest = "{}"
public = ["N.nk"]
[packages.Lib]
digest = "{}"
public = ["Api.nk"]
"#,
            digest("shared/src"),
            digest("lib/src")
        ),
    );
    write(
        d,
        "app/naktam.toml",
        "[package]\nname = \"App\"\nsource = \".\"\n\n[dependencies]\nLib = { path = \"../lib\" }\n",
    );
    // Report the declared edges, not additional aliases visible because of
    // legacy flat lookup. Inspection must not migrate this lock.
    let legacy = read(d, &["package", "graph", "--json", "app"]);
    assert_eq!(legacy["lock_version"], 1);
    assert_eq!(legacy["dependencies"], json!({"Lib": {"id": "Lib"}}));
    assert_eq!(
        legacy["packages"]["Lib"]["dependencies"]["Base"]["id"],
        "Base"
    );
    let trace = read(d, &["package", "why", "Base", "app", "--json"]);
    assert_eq!(
        trace,
        read(d, &["package", "why", "Lib:Base", "app", "--json"])
    );
    assert_eq!(
        trace["edges"],
        json!([
            {"owner":null,"alias":"Lib","id":"Lib"},
            {"owner":"Lib","alias":"Base","id":"Base"}
        ])
    );
    assert_eq!(read(d, &["eval", entry, "--frozen"]), 42);
    write(d, "other/N.nk", "{ n = 11 }");
    write(
        d,
        "other/naktam.toml",
        "[package]\nname = \"Base\"\nsource = \".\"\npublic = [\"N.nk\"]\n",
    );
    assert_eq!(read(d, &["eval", entry, "--library", "Base=other"]), 22);
    fails(
        d,
        &["check", entry, "--library", "Base=other", "--frozen"],
        "source changed: library/Base/N.nk",
    );
    write(
        d,
        "app/naktam.toml",
        "[package]\nname = \"App\"\nsource = \".\"\n\n[dependencies]\nLib = { path = \"../lib\" }\nBase = { path = \"../other\" }\n",
    );
    fails(d, &["check", entry], "conflicting package `Base`");
    // Re-resolving gives the app and Lib independent Base bindings.
    assert!(run(d, &["package", "resolve", "app"]).status.success());
    assert_eq!(read(d, &["eval", entry]), 32);
    fails(d, &["eval", entry, "--frozen"], "frozen project mismatch");
}

#[test]
fn package_graph_needs_no_lock_for_an_empty_manifest() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let app = "[package]\nname='App'\nsource='.'\n";
    write(d, "naktam.toml", app);
    let graph = &["package", "graph", "--json"];
    assert_eq!(
        read(d, graph),
        json!({"name":"App", "lock_version":null, "dependencies":{}, "packages":{}})
    );
    assert!(!d.join("naktam.package.lock").exists());
    assert!(run(d, &["package", "restore"]).status.success());
    assert!(!d.join("naktam.package.lock").exists());
    fails(d, &["package", "restore", "--json"], "usage:");
    fails(d, &["package", "restore", ".", "."], "usage:");
    fails(d, &["package", "resolve", "--json"], "usage:");
    fails(d, &["package", "graph", "--json", "--json"], "usage:");
}

#[test]
fn library_requests_use_the_consumers_providers_and_lock() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(
        d,
        "lib/naktam.toml",
        "[package]\nname='Lib'\npublic=['Api.nk']\n[inputs.tools]\ntype='manifest'\npath='absent.lock'\n",
    );
    write(
        d,
        "lib/src/Api.nk",
        "!{ X = \"Private.nk\" }\n{ editor = X.editor }",
    );
    write(
        d,
        "lib/src/Private.nk",
        "!{ p = \"input:tools^out\" }\n{ editor = p.editor }",
    );
    write(d, "lib/src/naktam.lock", "not an artifact lock\n");
    write(
        d,
        "app/naktam.toml",
        "[package]\nname='App'\n[dependencies]\nLib={path='../lib'}\n[inputs.tools]\ntype='manifest'\npath='tools.lock'\n",
    );
    write(
        d,
        "app/tools.lock",
        "# naktam.lock v2\neditor=drv:/nix/store/00000000000000000000000000000000-chosen.drv\n",
    );
    write(
        d,
        "app/src/Main.nk",
        "!{ L = \"Lib/Api.nk\" }\nmain = pure { default = L.editor }",
    );
    let app = &d.join("app");
    assert!(run(app, &["package", "resolve"]).status.success());
    let graph = read(app, &["graph", "src/Main.nk"]);
    assert_eq!(graph["outputs"]["default"]["Selected"]["name"], "out");
    fails(app, &["freeze", "src/Main.nk"], "unresolved external input");
    assert!(!app.join("src/naktam.lock").exists());
    assert_eq!(
        fs::read_to_string(d.join("lib/src/naktam.lock")).unwrap(),
        "not an artifact lock\n"
    );
}

#[test]
fn imported_output_views_share_the_callers_selected_artifact() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(
        d,
        "app/naktam.toml",
        "[package]\nname = \"App\"\nsource = \".\"\n\n[dependencies]\nViews = { path = \"../lib\" }\n",
    );
    write(
        d,
        "lib/naktam.toml",
        "[package]\nname = \"Views\"\nsource = \"src\"\npublic = [\"Api.nk\"]\n",
    );
    write(
        d,
        "app/naktam.lock",
        "# naktam.lock v3\ncc=drv:/nix/store/cc.drv\nother=drv:/nix/store/other.drv\n",
    );
    let api = r#"!{ Object = "Std/Object.nk" }
select : Text -> Object.ProducerRef -> Object.Store
select = name => drvInput => output drvInput name
headers : Object.ProducerRef -> Object.Store
headers = d => output d "dev"
alias = headers
library = select "out"
choose : Text -> Object.ProducerRef -> Object.ProducerRef -> Object.Store
choose = key => a => b => headers ((\{ True => a; False => b; }) (key == "a"))
{ headers, alias, select, library, choose }"#;
    write(d, "lib/src/Api.nk", api);
    assert!(run(d, &["package", "resolve", "app"]).status.success());
    let source = r#"!{ Object = "Std/Object.nk", cc : Object.ProducerRef = "cc", other : Object.ProducerRef = "other" }
main = {
  key <- readText (V.headers cc);
  pure { default = VIEW }
}"#;
    let direct = r#"output cc "dev""#;
    write(
        d,
        "app/direct.nk",
        &source
            .replace("VIEW", direct)
            .replace("V.headers cc", direct),
    );
    let source = source.replace("!{", r#"!{ V = "Views/Api.nk","#);
    let entry = "app/main.nk";
    let dev = json!([{"Named":{"drv":{"Input":"cc"},"name":"dev"}}]);
    let producer = |key: &str| json!([{"Producer":{"Input":key}}]);
    let graph = |program: &str| {
        write(d, entry, program);
        assert!(run(d, &["package", "resolve", "app"]).status.success());
        read(d, &["graph", entry])["generator"]["args"].clone()
    };
    for program in [
        source.replace("VIEW", "V.headers cc"),
        source.replace("VIEW", "V.alias cc"),
        source.replace("VIEW", r#"V.select "dev" cc"#),
        source
            .replace("key <-", r#"get = V.select "dev"; key <-"#)
            .replace("VIEW", "get cc"),
    ] {
        assert_eq!(graph(&program), json!([dev]), "{program}");
        let diff = read(d, &["diff", "app/direct.nk", entry, "--json"]);
        for stage in ["generator", "frontier"] {
            assert_eq!(diff["deferred"][stage]["status"], "unchanged", "{diff}");
        }
    }
    // Neither the signature nor an earlier call determines the selection.
    let args = |view: &str| graph(&source.replace("VIEW", view));
    assert_eq!(args("V.library cc"), json!([dev, producer("cc")]));
    assert_eq!(args("V.select key cc"), json!([dev, producer("cc")]));
    assert_eq!(args("V.alias other"), json!([dev, producer("other")]));
    assert_eq!(
        args("V.choose key cc other"),
        json!([dev, producer("cc"), producer("other")])
    );

    // A provider can give its result type a name. The source lock must
    // notice the edit even when the generated code has no use for it.
    assert_eq!(args("V.headers cc"), json!([dev]));
    assert!(run(d, &["freeze", entry]).status.success());
    let named = api.replace(
        "headers : Object.ProducerRef -> Object.Store",
        "Artifact : Type\nArtifact = Object.Store\nheaders : Object.ProducerRef -> Artifact",
    );
    write(d, "lib/src/Api.nk", &named);
    assert!(run(d, &["package", "resolve", "app"]).status.success());
    fails(
        d,
        &["graph", entry, "--frozen"],
        "source changed: library/Views/Api.nk",
    );
    let diff = read(d, &["diff", "app/direct.nk", entry, "--json"]);
    assert_eq!(
        diff["deferred"]["generator"]["status"], "unchanged",
        "{diff}"
    );
    write(d, "lib/src/Api.nk", &named.replace(r#""dev""#, r#""out""#));
    assert_eq!(args("V.headers cc"), json!([[{"Output":{"Input":"cc"}}]]));
}

#[test]
fn rejects_cycles_bad_prefixes_and_ambiguous_sources_before_linking() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(d, "main.nk", "main = 1");
    write(d, "lib/N.nk", "{ n = 1 }");
    write(
        d,
        "lib/naktam.toml",
        "[package]\nname = \"Lib\"\nsource = \".\"\npublic = [\"N.nk\"]\n",
    );
    for (manifest, message) in [
        (
            "[dependencies]\nStd = { path = \"lib\" }\n",
            "reserved library",
        ),
        (
            "[dependencies]\nLib = { path = \"lib\" }\nLib = { path = \"lib\" }\n",
            "duplicate key",
        ),
        (
            "[dependencies]\nLib = { path = \"lib\", git = \"bad\" }\n",
            "exactly one path",
        ),
        (
            "[dependencies]\nLib = { git = \"https://example.org/lib\", rev = \"main\" }\n",
            "full lowercase Git commit",
        ),
        ("[dependencies]\nLoop = { path = \".\" }\n", "cyclic"),
    ] {
        write(
            d,
            "naktam.toml",
            &format!("[package]\nname = \"App\"\nsource = \".\"\n{manifest}"),
        );
        fails(d, &["package", "resolve"], message);
    }
    write(
        d,
        "naktam.toml",
        "[package]\nname = \"App\"\nsource = \".\"\n\n[dependencies]\nLib = { path = \"lib\" }\n",
    );
    write(
        d,
        "lib/naktam.toml",
        "[package]\nname = \"Lib\"\nsource = \"..\"\n",
    );
    fails(
        d,
        &["package", "resolve"],
        "source must be a directory inside",
    );
}

#[test]
fn restore_checks_a_library_graph_without_a_target_or_artifacts() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    write(
        d,
        "lib/naktam.toml",
        r#"[package]
name = "Lib"
public = ["Api.nk"]
[dependencies]
Base = { path = "../base" }
[inputs.tools]
type = "manifest"
path = "unavailable.lock"
"#,
    );
    write(d, "lib/src/Api.nk", "{ value = 1 }");
    write(d, "lib/naktam.lock", "not an artifact manifest\n");
    write(d, "base/naktam.toml", "[package]\nname='Base'\n");
    write(d, "base/src/Private.nk", "{ n = 4 }");
    let restore = &["package", "restore", "lib/src"];
    fails(d, restore, "naktam package resolve");
    assert!(run(d, &["package", "resolve", "lib"]).status.success());
    let lock = d.join("lib/naktam.package.lock");
    let approved = format!("# approved\n{}", fs::read_to_string(&lock).unwrap());
    fs::write(&lock, &approved).unwrap();
    assert!(run(d, restore).status.success());
    assert_eq!(fs::read_to_string(&lock).unwrap(), approved);
    write(d, "base/src/Private.nk", "{ n = 5 }");
    fails(d, restore, "package `Base` source changed");
    assert_eq!(fs::read_to_string(&lock).unwrap(), approved);
    assert_eq!(
        fs::read_to_string(d.join("lib/naktam.lock")).unwrap(),
        "not an artifact manifest\n"
    );
    assert!(!d.join("lib/unavailable.lock").exists());
}

#[test]
fn pinned_git_is_explicit_and_cached_without_a_working_remote() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    let repo = d.join("remote");
    write(
        &repo,
        "naktam.toml",
        "[package]\nname = \"Lib\"\nsource = \"src\"\npublic = [\"Value.nk\"]\n",
    );
    write(&repo, "src/Value.nk", "{ n = 17 }");
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .current_dir(&repo)
            .args([
                "-c",
                "user.name=Test",
                "-c",
                "user.email=a@example.org",
                "-c",
                "commit.gpgSign=false",
            ])
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{:?}", out);
        String::from_utf8(out.stdout).unwrap().trim().to_owned()
    };
    git(&["init", "-q", "--object-format=sha1"]);
    git(&["add", "."]);
    git(&["commit", "-qm", "first"]);
    let rev = git(&["rev-parse", "HEAD"]);
    write(&repo, "src/Value.nk", "{ n = 99 }");
    git(&["commit", "-qam", "second"]);
    write(
        d,
        "app/naktam.toml",
        &format!(
            "[package]\nname = \"App\"\nsource = \".\"\n\n[dependencies]\nLib = {{ git = \"file://{}\", rev = \"{}\" }}\n",
            repo.display(),
            rev
        ),
    );
    write(d, "app/main.nk", "!{ V = \"Lib/Value.nk\" }\nmain = V.n");
    fails(d, &["check", "app/main.nk"], "naktam package resolve");
    fails(d, &["sync", "--locked", "app"], "naktam package resolve");
    fails(d, &["package", "restore", "app"], "naktam package resolve");
    assert!(!d.join("app/.naktam").exists());
    let out = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(d)
        .args(["sync", "app"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let lock = d.join("app/naktam.package.lock");
    let pinned = format!(
        "# keep this comment\n{}",
        fs::read_to_string(&lock).unwrap()
    );
    fs::write(&lock, &pinned).unwrap();
    fs::remove_dir_all(d.join("app/.naktam")).unwrap();
    fails(d, &["sync", "app", "--offline"], "missing `Lib`");
    fails(
        d,
        &["package", "graph", "app", "--json"],
        "naktam package restore",
    );
    let out = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(d.join("app"))
        .args(["package", "restore"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(read(d, &["eval", "app/main.nk"]), 17);
    assert_eq!(fs::read_to_string(&lock).unwrap(), pinned);
    fs::remove_dir_all(d.join("app/.naktam")).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(d)
        .args(["sync", "--locked", "app"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(fs::read_to_string(&lock).unwrap(), pinned);
    fs::remove_dir_all(&repo).unwrap();
    assert!(run(d, &["package", "restore", "app"]).status.success());
    let graph = read(d, &["package", "graph", "app", "--json"]);
    assert_eq!(
        graph["dependencies"],
        json!({"Lib":{"id":"Lib", "rev":rev}})
    );
    assert!(!graph.to_string().contains(d.to_str().unwrap()));
    assert_eq!(fs::read_to_string(&lock).unwrap(), pinned);
    assert!(run(d, &["sync", "--offline", "app"]).status.success());
    assert!(run(d, &["sync", "app"]).status.success());
    assert_eq!(read(d, &["eval", "app/main.nk"]), 17);
    // Editing an alias is also offline when the exact commit is cached.
    let app = d.join("app");
    let before = fs::read(&lock).unwrap();
    assert!(run(&app, &["package", "remove", "Lib"]).status.success());
    let url = format!("file://{}", repo.display());
    let out = run(
        &app,
        &["package", "add", "Lib", "--git", &url, "--rev", &rev],
    );
    assert!(out.status.success(), "{out:?}");
    assert_eq!(fs::read(&lock).unwrap(), before);
    assert_eq!(read(&app, &["eval"]), 17);
}

#[test]
fn manifest_matches_explicit_library_in_review() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    let source = "!{ Object = \"Std/Object.nk\", P = \"Pkg/Api.nk\", compiler : Object.ProducerRef = \"compiler\" }\nmain = pure { default = P.forward compiler }";
    write(d, "left/main.nk", source);
    write(d, "right/main.nk", source);
    write(
        d,
        "lib/Api.nk",
        "!{ Object = \"Std/Object.nk\" }\nforward = (d : Object.ProducerRef) => d\n{ forward }",
    );
    write(
        d,
        "lib/naktam.toml",
        "[package]\nname = \"Pkg\"\nsource = \".\"\npublic = [\"Api.nk\"]\n",
    );
    write(
        d,
        "left/naktam.toml",
        "[package]\nname = \"Left\"\nsource = \".\"\n\n[dependencies]\nPkg = { path = \"../lib\" }\n",
    );
    assert!(run(d, &["package", "resolve", "left"]).status.success());
    let inputs = Path::new(offline::ROOT).join("pkgs/naktam.lock");
    let diff = read(
        d,
        &[
            "diff",
            "left",
            "right",
            "--right-library",
            "Pkg=lib",
            "--inputs",
            inputs.to_str().unwrap(),
            "--json",
        ],
    );
    assert_eq!(diff["exports"]["default"]["status"], "unchanged");
}

#[test]
fn typed_output_views_preserve_reader_and_selection_across_a_read() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(
        d,
        "naktam.lock",
        "# naktam.lock v2\ncc=drv:/nix/store/cc.drv\nother=drv:/nix/store/other.drv\n",
    );
    write(
        d,
        "Views.nk",
        r#"!{ O = "Std/Object.nk" }
headers = (d : O.ProducerRef) => O.select d "dev"
select = (key : Text) => (d : O.ProducerRef) => O.select d key
{ headers, select }"#,
    );
    let source = r#"!{ O = "Std/Object.nk", V = "Views.nk", cc : O.ProducerRef = "cc", other : O.ProducerRef = "other" }
main = {
  key <- readText (refStore (O.select cc "dev"));
  pure (O.select cc "dev")
}"#;
    write(d, "direct.nk", source);
    let dev = json!([{"Named":{"drv":{"Input":"cc"},"name":"dev"}}]);
    let args = |program: &str| {
        write(d, "main.nk", program);
        read(d, &["graph"])["generator"]["args"].clone()
    };
    for program in [
        source.replace(r#"O.select cc "dev""#, "V.headers cc"),
        // A pending alias and a memoized alias have the same reader.
        source
            .replace(r#"pure (O.select cc "dev")"#, "pure v")
            .replace("key <-", "v = V.headers cc; key <-"),
        source
            .replace(r#"(O.select cc "dev")"#, "v")
            .replace("key <-", "v = V.headers cc; key <-"),
    ] {
        assert_eq!(args(&program), json!([dev]), "{program}");
        let diff = read(d, &["diff", "direct.nk", "main.nk", "--json"]);
        for stage in ["generator", "frontier"] {
            assert_eq!(diff["deferred"][stage]["status"], "unchanged", "{diff}");
        }
    }
    for (view, producer) in [
        ("V.headers other", "other"),
        ("V.select key cc", "cc"),
        (r#"V.select "bin" cc"#, "cc"),
    ] {
        let program = source.replace(r#"pure (O.select cc "dev")"#, &format!("pure ({view})"));
        assert_eq!(
            args(&program),
            json!([dev, [{"Producer":{"Input":producer}}]])
        );
    }
    // The same Ref Store type and identity do not prove an identity reader.
    let custom = source.replace(r#"(O.select cc "dev")"#, "v").replace(
        "key <-",
        r#"v = ProvidedRef (output cc "dev") (s => output other "bin"); key <-"#,
    );
    assert_eq!(
        args(&custom),
        json!([dev, [{"Producer":{"Input":"other"}}]])
    );
}

#[test]
fn missing_dictionary_explains_a_visible_split_interface() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(
        d,
        "app/naktam.toml",
        "[package]\nname='App'\nsource='.'\n[dependencies]\nClient={path='../client'}\nAdapter={path='../adapter'}\n",
    );
    for (dir, contract) in [("client", "old"), ("adapter", "new")] {
        write(
            d,
            &format!("{dir}/naktam.toml"),
            &format!(
                "[package]\nname='{dir}'\npublic=['Main.nk']\n[dependencies]\nBase={{path='../{contract}'}}\n"
            ),
        );
        write(
            d,
            &format!("{contract}/naktam.toml"),
            "[package]\nname='Base'\npublic=['Api.nk']\n",
        );
        write(
            d,
            &format!("{contract}/src/Api.nk"),
            "Provider : Nat -> Type\nProvider = abi => { answer : Nat }\n{ Provider }",
        );
    }
    write(
        d,
        "client/src/Main.nk",
        "!{ B = \"Base/Api.nk\" }\nask : ?{p : B.Provider 1} -> Nat\nask = p.answer\n{ ask }",
    );
    write(
        d,
        "app/main.nk",
        "!{ C = \"Client/Main.nk\", _ = \"Adapter/Main.nk\" }\nmain = C.ask",
    );
    let check = |abi, exports| {
        write(
            d,
            "adapter/src/Main.nk",
            &format!(
                "!{{ B = \"Base/Api.nk\" }}\ninstance : B.Provider {abi}\ninstance = {{ answer = 42 }}\n{{ {exports} }}"
            ),
        );
        assert!(run(d, &["package", "resolve", "app"]).status.success());
        let result = run(d, &["check", "app/main.nk"]);
        let err = String::from_utf8(result.stderr).unwrap();
        assert!(
            !result.status.success() && err.contains("no implementation"),
            "{err}"
        );
        err
    };
    let err = check(1, "instance");
    assert!(err.contains("Package split: `Api.Provider`"), "{err}");
    assert!(err.contains("expected via `Client:Base`"));
    assert!(err.contains("found via `Adapter:Base`"));
    assert!(err.contains("Adapter.Main.instance"));
    // The split is now two prerequisites below the request in main. Only
    // the failing leaf has an implementation under another package key.
    write(
        d,
        "client/src/Main.nk",
        r#"!{ B = "Base/Api.nk" }
Encoder = { encode : Nat }
Writer = { write : Nat }
encoder : ?{p : B.Provider 1} -> Encoder
encoder = { encode = p.answer }
writer : ?{e : Encoder} -> Writer
writer = { write = e.encode }
ask : ?{w : Writer} -> Nat
ask = w.write
{ encoder, writer, ask }"#,
    );
    let nested = check(1, "instance");
    for part in [
        "Client.Main.Writer",
        "Client.Main.writer requires Client.Main.Encoder",
        "Client.Main.encoder requires Client:Base.Api.Provider 1",
        "Package split: `Api.Provider`",
        "Adapter.Main.instance",
    ] {
        assert!(nested.contains(part), "{nested}");
    }
    assert!(!check(2, "instance").contains("Package split"));
    assert!(!check(1, "other = 0").contains("Package split"));
    write(
        d,
        "new/naktam.toml",
        "[package]\nname='Unrelated'\npublic=['Api.nk']\n",
    );
    assert!(!check(1, "instance").contains("Package split"));
}

#[test]
fn independent_dependencies_share_only_the_same_package_instance() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(
        d,
        "app/naktam.toml",
        "[package]\nname='App'\nsource='.'\n[dependencies]\nLeft={path='../left'}\nRight={path='../right'}\n",
    );
    for (dir, value) in [("old", 11), ("new", 31)] {
        write(
            d,
            &format!("{dir}/naktam.toml"),
            "[package]\nname='Base'\npublic=['Api.nk']\n",
        );
        write(
            d,
            &format!("{dir}/src/Api.nk"),
            &format!("Token ::= {{ Mk : Token; }}\nvalue = {value}\n{{ Token, Mk, value }}"),
        );
    }
    let dependency = |dir: &str, alias: &str, version: &str| {
        write(
            d,
            &format!("{dir}/naktam.toml"),
            &format!(
                "[package]\nname='{dir}'\npublic=['Wrapper.nk']\n[dependencies]\n{alias}={{path='../{version}'}}\n"
            ),
        );
        write(
            d,
            &format!("{dir}/src/Wrapper.nk"),
            &format!(
                "!{{ B = \"{alias}/Api.nk\" }}\naccept : B.Token -> Nat\naccept = x => B.value\n{{ token = B.Mk, accept, n = B.value }}"
            ),
        );
    };
    dependency("left", "Base", "old");
    dependency("right", "Base", "new");
    let entry = "app/main.nk";
    let program = |expr: &str| {
        write(
            d,
            entry,
            &format!("!{{ L = \"Left/Wrapper.nk\", R = \"Right/Wrapper.nk\" }}\nmain = {expr}"),
        )
    };
    let resolve = || {
        let result = run(d, &["package", "resolve", "app"]);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        fs::read_to_string(d.join("app/naktam.package.lock")).unwrap()
    };
    let lock = resolve();
    assert!(!lock.contains(d.to_str().unwrap()));
    assert_eq!(lock, resolve());
    program("L.n + R.n");
    assert_eq!(read(d, &["eval", entry]), 42);
    assert!(run(d, &["freeze", entry]).status.success());
    let apis = || {
        let snapshot = fs::read_to_string(d.join("app/naktam.sources")).unwrap();
        assert!(!snapshot.contains(d.to_str().unwrap()));
        let file: serde_json::Value = serde_json::from_str(&snapshot).unwrap();
        file["modules"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|m| {
                let name = m["name"].as_str()?;
                name.ends_with("/Api.nk").then(|| name.to_owned())
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        apis(),
        ["library/Left:Base/Api.nk", "library/Right:Base/Api.nk"]
    );
    program("L.accept R.token");
    let mismatch = |args: &[&str]| {
        let out = run(d, args);
        let message = String::from_utf8(out.stderr).unwrap();
        assert!(
            !out.status.success() && out.stdout.is_empty() && message.contains("Type mismatch"),
            "{message}"
        );
        message
    };
    for args in [
        &["check", entry][..],
        &["check", "--verbose", entry],
        &["package", "check", "app"],
    ] {
        let message = mismatch(args);
        assert!(
            message.contains("Package split: `Api.Token` comes from two instances of `Base`"),
            "{message}"
        );
        assert!(message.contains("expected via `Left:Base` (local path)"));
        assert!(message.contains("found via `Right:Base` (local path)"));
        assert!(message.contains("naktam package graph --json"));
    }
    // Merely having two copies in scope isn't evidence for a split error.
    program("L.accept R.n");
    assert!(!mismatch(&["check", entry]).contains("Package split"));
    program("L.accept R.token");
    write(
        d,
        "new/naktam.toml",
        "[package]\nname='Unrelated'\npublic=['Api.nk']\n",
    );
    resolve();
    assert!(!mismatch(&["check", entry]).contains("Package split"));
    write(
        d,
        "new/naktam.toml",
        "[package]\nname='Base'\npublic=['Api.nk']\n",
    );
    dependency("right", "Other", "new");
    resolve();
    assert!(mismatch(&["check", entry]).contains("found via `Right:Other` (local path)"));

    // Collapse to a diamond without changing either wrapper's source.
    dependency("right", "Base", "old");
    fails(
        d,
        &["eval", entry],
        "package dependencies changed at `Right`",
    );
    resolve();
    assert_eq!(read(d, &["eval", entry]), 11);
    // The same checkout under a different local name still has one Token.
    dependency("right", "Other", "old");
    resolve();
    let shared = read(d, &["package", "graph", "app", "--json"]);
    assert_eq!(shared["packages"].as_object().unwrap().len(), 3);
    assert_eq!(
        shared["packages"]["Right"]["dependencies"],
        json!({"Other":{"id":"Left:Base"}})
    );
    assert_eq!(read(d, &["eval", entry]), 11);
    assert!(run(d, &["freeze", entry]).status.success());
    assert_eq!(apis(), ["library/Left:Base/Api.nk"]);
    // The shortest route disappears behind a local override; the remaining
    // edge must retain the shared package's locked identity.
    write(d, "override/Wrapper.nk", "{ n = 1 }");
    program("L.n + R.n");
    assert_eq!(read(d, &["eval", entry, "--library", "Left=override"]), 12);
    write(d, entry, "!{ X = \"Base/Api.nk\" }\nmain = X.value");
    fails(d, &["check", entry], "missing module");
}

#[test]
fn root_dependencies_do_not_capture_a_librarys_relative_imports() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(
        d,
        "app/naktam.toml",
        "[package]\nname='App'\nsource='.'\n[dependencies]\nLib={path='../lib'}\nTools={path='../tools'}\n",
    );
    write(
        d,
        "app/main.nk",
        "!{ L = \"Lib/Api.nk\", T = \"Tools/Value.nk\" }\nmain = L.x + T.x",
    );
    write(
        d,
        "lib/naktam.toml",
        "[package]\nname='Lib'\npublic=['Api.nk']\n",
    );
    write(
        d,
        "lib/src/Api.nk",
        "!{ T = \"Tools/Value.nk\" }\n{ x = T.x }",
    );
    write(d, "lib/src/Tools/Value.nk", "{ x = 1 }");
    write(
        d,
        "tools/naktam.toml",
        "[package]\nname='Tools'\npublic=['Value.nk']\n",
    );
    write(d, "tools/src/Value.nk", "{ x = 41 }");
    assert!(run(d, &["package", "resolve", "app"]).status.success());
    assert_eq!(read(d, &["eval", "app/main.nk"]), 42);
}

#[test]
fn rewiring_an_edge_requires_resolution_even_with_identical_source_files() {
    let temp = tempfile::tempdir().unwrap();
    let d = temp.path();
    write(
        d,
        "app/naktam.toml",
        r#"[package]
name = "App"
source = "."
[dependencies]
A = { path = "../a" }
B = { path = "../b" }
Lib = { path = "../lib" }
"#,
    );
    for dir in ["a", "b"] {
        write(
            d,
            &format!("{dir}/naktam.toml"),
            "[package]\nname='Base'\npublic=['N.nk']\n",
        );
        write(d, &format!("{dir}/src/N.nk"), "{ value = 14 }");
    }
    let use_base = |dir: &str| {
        write(
            d,
            "lib/naktam.toml",
            &format!(
                r#"[package]
name = "Lib"
public = ["Api.nk"]
[dependencies]
Base = {{ path = "../{dir}" }}
"#
            ),
        )
    };
    write(
        d,
        "lib/src/Api.nk",
        "!{ X = \"Base/N.nk\" }\n{ value = X.value }",
    );
    write(
        d,
        "app/main.nk",
        r#"!{ X = "A/N.nk", Y = "B/N.nk", L = "Lib/Api.nk" }
main = X.value + Y.value + L.value"#,
    );
    use_base("a");
    let graph = &["package", "graph", "app", "--json"];
    fails(d, graph, "missing");
    assert!(run(d, &["package", "resolve", "app"]).status.success());
    let shared = read(d, graph);
    assert_eq!(shared["lock_version"], 2);
    assert_eq!(
        shared["dependencies"],
        json!({"A":{"id":"A"}, "B":{"id":"B"}, "Lib":{"id":"Lib"}})
    );
    let packages = &shared["packages"];
    assert_eq!(packages["A"], packages["B"]);
    assert_eq!(
        packages["A"],
        json!({
            "name":"Base", "public":["N.nk"], "dependencies":{},
            "digest": naktam_db::packages::source_digest(&d.join("a/src")).unwrap()
        })
    );
    assert_eq!(packages["Lib"]["dependencies"], json!({"Base":{"id":"A"}}));
    assert!(run(d, &["freeze", "app"]).status.success());
    let before = fs::read(d.join("app/naktam.package.lock")).unwrap();
    use_base("b");
    fails(d, &["eval", "app"], "package dependencies changed at `Lib`");
    fails(d, graph, "package dependencies changed at `Lib`");
    fails(
        d,
        &["package", "restore", "app"],
        "package dependencies changed at `Lib`",
    );
    assert_eq!(fs::read(d.join("app/naktam.package.lock")).unwrap(), before);
    assert!(run(d, &["package", "resolve", "app"]).status.success());
    assert_ne!(fs::read(d.join("app/naktam.package.lock")).unwrap(), before);
    assert_eq!(
        read(d, graph)["packages"]["Lib"]["dependencies"],
        json!({"Base":{"id":"B"}})
    );
    assert_eq!(read(d, &["eval", "app"]), 42);
    fails(
        d,
        &["eval", "app", "--frozen"],
        "resolved imports changed: library/Lib/Api.nk",
    );
    write(d, "b/src/Draft.nk", "{ value = 15 }");
    fails(d, graph, "source changed");
}

#[test]
fn dependency_edits_preserve_the_consumer_and_reroute_shared_imports() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let original = "# local project\n[package]\nname='App'  # keep\n\n[targets]\ndefault = 'Main.nk'\n\n[inputs.tools]\ntype = 'manifest'\npath = 'tools.lock'\n[inputs.view]\nfrom = 'tools'\n";
    write(d, "app/naktam.toml", original);
    write(d, "app/src/Main.nk", "!{ L = \"Utils/N.nk\" }\nmain = L.n");
    write(
        d,
        "lib/naktam.toml",
        "[package]\nname='Numbers'\npublic=['N.nk']\n",
    );
    write(d, "lib/src/N.nk", "{ n = 42 }");
    let app = d.join("app");
    let src = app.join("src");
    let graph = &["package", "graph", "--json"];
    let add = |alias| {
        let out = run(&src, &["package", "add", alias, "--path", "../../lib"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    add("Utils");
    let text = fs::read_to_string(app.join("naktam.toml")).unwrap();
    assert!(
        text.starts_with(original) && text.contains("Utils = { path = \"../lib\" }"),
        "{text}"
    );
    add("Also");
    let shared = read(&app, graph);
    assert_eq!(
        shared["dependencies"],
        json!({"Also":{"id":"Also"},"Utils":{"id":"Also"}})
    );
    assert_eq!(shared["packages"].as_object().unwrap().len(), 1);
    assert!(run(&src, &["package", "remove", "Also"]).status.success());
    assert_eq!(
        read(&app, graph)["dependencies"],
        json!({"Utils":{"id":"Utils"}})
    );
    assert_eq!(read(&app, &["eval", "App:default"]), 42);
    fs::remove_dir_all(d.join("lib")).unwrap();
    assert!(run(&app, &["package", "remove", "Utils"]).status.success());
    let empty = read(&app, graph);
    assert_eq!(empty["lock_version"], 2);
    assert_eq!(empty["packages"], json!({}));
    assert_eq!(empty["dependencies"], json!({}));
    assert!(!src.join("naktam.lock").exists() && !src.join("naktam.sources").exists());
}

#[test]
fn edits_support_existing_dependency_table_forms_and_line_endings() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    write(d, "lib/naktam.toml", "[package]\nname='Lib'\nsource='.'");
    let app = d.join("app");
    for (before, after) in [
        ("dependencies = { Base = {path='../lib'} } # inline\n", ""),
        ("", "\n[dependencies]\nBase = {path='../lib'} # inline"),
        ("", "\n[dependencies.Base]\npath='../lib' # inline"),
        ("dependencies.Base.path='../lib' # inline\n", ""),
    ] {
        let original =
            format!("{before}[package]\nname='App'\nsource='.'{after}").replace('\n', "\r\n");
        write(d, "app/naktam.toml", &original);
        for args in [
            &["package", "add", "Other", "--path", "../lib"][..],
            &["package", "remove", "Other"],
        ] {
            let out = run(&app, args);
            assert!(
                out.status.success(),
                "{original:?} {args:?}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let text = fs::read_to_string(app.join("naktam.toml")).unwrap();
            assert!(
                text.contains("# inline") && text.contains("'../lib'"),
                "{text:?}"
            );
            assert!(
                !text.ends_with('\n') && !text.replace("\r\n", "").contains(['\n', '\r']),
                "{text:?}"
            );
            assert_eq!(
                read(&app, &["package", "graph", "--json"])["dependencies"]["Base"]["id"],
                "Base"
            );
        }
    }
}

#[test]
fn rejected_dependency_edits_leave_both_files_unchanged() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    write(d, "app/naktam.toml", "[package]\nname='App'\nsource='.'\n");
    write(d, "lib/naktam.toml", "[package]\nname='Lib'\nsource='.'\n");
    write(
        d,
        "loop/naktam.toml",
        "[package]\nname='Loop'\nsource='.'\n[dependencies]\nApp={path='../app'}\n",
    );
    let app = d.join("app");
    let manifest = app.join("naktam.toml");
    let lock = app.join("naktam.package.lock");
    let reject = |args: &[&str], error| {
        let before = fs::read(&manifest).unwrap();
        let locked = fs::read(&lock).ok();
        fails(&app, args, error);
        assert_eq!(fs::read(&manifest).unwrap(), before);
        assert_eq!(fs::read(&lock).ok(), locked);
    };
    reject(&["package", "add", "Loop", "--path", "../loop"], "cyclic");
    assert!(!lock.exists());
    let add = &["package", "add", "Lib", "--path", "../lib"];
    fs::create_dir(&lock).unwrap();
    reject(add, "restored naktam.toml");
    fs::remove_dir(&lock).unwrap();
    #[cfg(unix)]
    {
        let writer = fs::File::open(&app).unwrap();
        writer.try_lock().unwrap();
        reject(add, "package write lock");
        reject(&["package", "resolve"], "package write lock");
    }
    assert!(run(&app, add).status.success());
    reject(add, "already exists");
    reject(&["package", "add", "Std", "--path", "../lib"], "reserved");
    reject(&["package", "remove", "Missing"], "no direct dependency");
    reject(&["package", "remove", "Lib", "--path", "."], "usage:");
    reject(
        &["package", "add", "Bad", "--path", "."],
        "depend on itself",
    );
    reject(
        &["package", "add", "Bad", "--path", "../absent"],
        "cannot resolve",
    );
    reject(
        &["package", "add", "Bad", "--git", "https://example.org"],
        "usage:",
    );
    reject(
        &[
            "package",
            "add",
            "Bad",
            "--rev",
            "main",
            "--git",
            "https://example.org",
        ],
        "full lowercase",
    );
    reject(
        &[
            "package",
            "add",
            "Bad",
            "--git",
            "ssh://example.org",
            "--rev",
            &"a".repeat(40),
        ],
        "unsupported Git URL",
    );
    reject(
        &[
            "package",
            "add",
            "Bad",
            "--git",
            "https://example.org/repo",
            "--rev",
            &"a".repeat(40),
        ],
        "cannot run git",
    );
    assert!(
        run(&app, &["package", "add", "Other", "--path", "../lib"])
            .status
            .success()
    );
    fs::remove_dir_all(d.join("lib")).unwrap();
    reject(&["package", "remove", "Lib"], "cannot resolve `Other`");
}

#[test]
fn pin_previews_a_split_and_merge_even_when_module_bytes_are_identical() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (old, new) = ("a".repeat(40), "b".repeat(40));
    let manifest = |rev: &str| {
        format!(
            r#"[package]
name='App'
source='.'
[dependencies]
A = {{ git='https://example.org/lib', rev='{old}' }}
C = {{ git='https://example.org/lib', rev='{new}' }}
[dependencies.B]
git = 'https://example.org/lib'
rev  =  '{rev}'  # was {old}"#
        )
        .replace('\n', "\r\n")
    };
    write(d, "naktam.toml", &manifest(&old));
    for rev in [&old, &new] {
        let lib = d.join(".naktam/deps").join(rev);
        write(
            &lib,
            "naktam.toml",
            "[package]\nname='Lib'\npublic=['N.nk']\n",
        );
        write(&lib, "src/N.nk", "{ n = 42 }");
    }
    assert!(run(d, &["package", "resolve"]).status.success());
    let file = d.join("naktam.toml");
    let lock = d.join("naktam.package.lock");
    let approved = format!("# approved\n{}", fs::read_to_string(&lock).unwrap());
    fs::write(&lock, &approved).unwrap();
    let preview = read(
        d,
        &["package", "pin", "B", "--dry-run", "--rev", &new, "--json"],
    );
    assert_eq!(
        preview,
        json!({
            "changes": [
                {"route":"B","field":"rev","before":old,"after":new},
                {"route":"B","field":"id","before":"A","after":"B"},
                {"route":"C","field":"id","before":"C","after":"B"}
            ],
            "splits":{"A":{"A":"A","B":"B"}}, "merges":{"B":{"A":"B","C":"C"}}
        })
    );
    let text = run(d, &["package", "pin", "B", "--rev", &new, "--dry-run"]);
    let text = String::from_utf8(text.stdout).unwrap();
    assert!(text.contains("split A:") && text.contains("merge B:"));
    // A same-revision pin verifies the baseline but never rewrites the lock.
    assert_eq!(
        run(d, &["package", "pin", "B", "--rev", &old]).stdout,
        b"no source dependency changes\n"
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), manifest(&old));
    assert_eq!(fs::read_to_string(&lock).unwrap(), approved);
    assert_eq!(
        read(d, &["package", "pin", "B", "--rev", &new, "--json"]),
        preview
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), manifest(&new));
    let installed = read(d, &["package", "graph", "--json"]);
    assert_eq!(installed["dependencies"]["C"]["id"], "B");
    assert_eq!(installed["dependencies"]["A"]["rev"], old);
    assert_eq!(installed["dependencies"]["B"]["rev"], new);
}

#[test]
fn pin_rejects_bad_requests_stale_baselines_and_broken_candidates_without_writes() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (old, new) = ("a".repeat(40), "b".repeat(40));
    let manifest = format!(
        "[package]\nname='App'\nsource='.'\n[dependencies]\nGit={{git='https://example.org/lib',rev='{old}'}}\nLocal={{path='../local'}}\n"
    );
    let app = d.join("app");
    write(&app, "naktam.toml", &manifest);
    let old_lib = app.join(".naktam/deps").join(&old);
    write(
        &old_lib,
        "naktam.toml",
        "[package]\nname='Lib'\nsource='.'\n",
    );
    write(
        d,
        "local/naktam.toml",
        "[package]\nname='Local'\nsource='.'\n",
    );
    let lock = app.join("naktam.package.lock");
    let reject = |args: &[&str], message| {
        let original = fs::read(&lock).ok();
        fails(&app, args, message);
        assert_eq!(
            fs::read_to_string(app.join("naktam.toml")).unwrap(),
            manifest
        );
        assert_eq!(fs::read(&lock).ok(), original);
    };
    let pin = &["package", "pin", "Git", "--rev", new.as_str()];
    reject(pin, "naktam package resolve");
    assert!(run(&app, &["package", "resolve"]).status.success());
    reject(
        &["package", "pin", "Missing", "--rev", &new],
        "no direct dependency",
    );
    reject(&["package", "pin", "Local", "--rev", &new], "not a Git pin");
    reject(
        &["package", "pin", "Git", "--rev", "main"],
        "full lowercase",
    );
    reject(&["package", "pin", "Git", "--rev", "--dry-run"], "usage:");
    // Git's requested revision is uncached. Invalid later pairs must fail
    // before attempting to fetch it, not install a valid prefix of the batch.
    for (alias, reason) in [
        ("Git", "duplicate pin `Git`"),
        ("Missing", "no direct dependency `Missing`"),
        ("Local", "not a Git pin"),
    ] {
        reject(
            &["package", "pin", "Git", "--rev", &new, alias, "--rev", &old],
            reason,
        );
    }
    reject(&["package", "pin", "Git", "--rev", &new, "Other"], "usage:");
    reject(&["package", "pin", "Git", "Other", "--rev", &new], "usage:");
    reject(
        &["package", "pin", "Git", "--rev", &new, "--rev", &old],
        "usage:",
    );
    reject(
        &[
            "package",
            "pin",
            "Git",
            "--rev",
            &new,
            "--dry-run",
            "--dry-run",
        ],
        "usage:",
    );
    reject(pin, "cannot run git");
    let candidate = app.join(".naktam/deps").join(&new);
    write(
        &candidate,
        "naktam.toml",
        "[package]\nname='Lib'\nsource='.'\n[dependencies]\nLocal={path='../local'}\n",
    );
    reject(pin, "Git package cannot depend on local path");
    write(d, "local/Changed.nk", "{ n = 42 }");
    reject(pin, "package `Local` source changed");
    reject(
        &["package", "pin", "Git", "--rev", &old, "--dry-run"],
        "package `Local` source changed",
    );
}

#[test]
fn coordinated_pins_check_only_the_final_graph_and_edit_only_selected_values() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (old, new, other) = ("a".repeat(40), "b".repeat(40), "c".repeat(40));
    for (rev, ty, n) in [
        (&old, "Nat", "42"),
        (&new, "Bool", "True"),
        (&other, "Nat", "1"),
    ] {
        let dep = d.join(".naktam/deps").join(rev);
        write(
            &dep,
            "naktam.toml",
            "[package]\nname='Lib'\npublic=['Api.nk']\n",
        );
        write(
            &dep,
            "src/Api.nk",
            &format!("accept : {ty} -> {ty}\naccept = x => x\n{{ accept, n = {n} }}"),
        );
    }
    let manifest = |a: &str, b: &str| {
        format!(
            r#"[package]
name='App'
source='.'
[dependencies]
A={{git='https://example.org/lib', rev="{a}"}} # keep {old}
C={{git='https://example.org/lib', rev='{other}'}}
[dependencies.B]
git='https://example.org/lib'
rev  =  '{b}'"#
        )
        .replace('\n', "\r\n")
    };
    // The first string shrinks when rewritten, shifting B's original offset.
    let original = manifest(&format!("\\u0061{}", &old[1..]), &old);
    write(d, "naktam.toml", &original);
    write(
        d,
        "main.nk",
        "!{ A = \"A/Api.nk\", B = \"B/Api.nk\" }\nmain = B.accept A.n",
    );
    assert!(run(d, &["package", "resolve"]).status.success());
    assert_eq!(read(d, &["eval"]), 42);
    let lock = d.join("naktam.package.lock");
    let approved = fs::read(&lock).unwrap();
    let unchanged = || {
        assert_eq!(fs::read_to_string(d.join("naktam.toml")).unwrap(), original);
        assert_eq!(fs::read(&lock).unwrap(), approved);
    };
    let pair = |a, b| {
        [
            "package", "pin", "A", "--rev", a, "B", "--rev", b, "--check", "--json",
        ]
    };
    let missing = "d".repeat(40);
    fails(d, &pair(&new, &missing), "cannot run git");
    unchanged();
    let broken = run(d, &pair(&new, &other));
    assert!(!broken.status.success());
    let error = String::from_utf8_lossy(&broken.stderr);
    assert!(
        error.contains("Nat") && error.contains("Bool") && error.contains("pin not applied"),
        "{error}"
    );
    let report: serde_json::Value = serde_json::from_slice(&broken.stdout).unwrap();
    assert!(report["splits"]["A"].is_object());
    unchanged();
    let preview = read(
        d,
        &[
            "package",
            "pin",
            "B",
            "--rev",
            &new,
            "--dry-run",
            "A",
            "--rev",
            &new,
            "C",
            "--rev",
            &other,
            "--json",
            "--check",
        ],
    );
    assert_eq!(preview["splits"], json!({}));
    assert_eq!(preview["merges"], json!({}));
    assert_eq!(preview["changes"].as_array().unwrap().len(), 3); // two revs, one digest
    unchanged();
    assert_eq!(read(d, &pair(&new, &new)), preview);
    assert_eq!(
        fs::read_to_string(d.join("naktam.toml")).unwrap(),
        manifest(&new, &new)
    );
    let result = run(d, &["eval"]);
    assert!(result.status.success(), "{result:?}");
    assert_eq!(result.stdout, b"True\n");
    assert_eq!(
        read(d, &pair(&new, &new)),
        json!({"changes":[],"splits":{},"merges":{}})
    );
}

#[test]
fn pinned_subpackages_stay_inside_their_parent_and_remain_fetched() {
    let temp = tempfile::tempdir().unwrap();
    let app = temp.path();
    let rev = "c".repeat(40);
    let repo = app.join(".naktam/deps").join(&rev);
    write(
        app,
        "naktam.toml",
        &format!(
            "[package]\nname='App'\nsource='.'\n[dependencies]\nLib={{git='https://example.invalid/lib',rev='{rev}'}}\n"
        ),
    );
    write(app, "main.nk", "!{ L = \"Lib/Api.nk\" }\nmain = L.n");
    write(
        &repo,
        "naktam.toml",
        "[package]\nname='Lib'\npublic=['Api.nk']\n[dependencies]\nPorts={path='./packages/ports'}\n",
    );
    write(
        &repo,
        "src/Api.nk",
        "!{ P = \"Ports/Value.nk\" }\n{ n = P.n }",
    );
    let ports = repo.join("packages/ports");
    let manifest = "[package]\nname='Ports'\npublic=['Value.nk']\n";
    write(&ports, "naktam.toml", manifest);
    write(&ports, "src/Value.nk", "{ n = 17 }");
    let resolve = &["package", "resolve"];
    let out = run(app, resolve);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(read(app, &["eval"]), 17);
    let graph = read(app, &["package", "graph", "--json"]);
    assert_eq!(
        graph["packages"]["Lib"]["dependencies"]["Ports"],
        json!({"id":"Lib:Ports"})
    );
    let lock = fs::read(app.join("naktam.package.lock")).unwrap();
    write(&ports, "src/Value.nk", "{ n = 18 }");
    fails(
        app,
        &["package", "restore"],
        "package `Lib:Ports` source changed",
    );
    for (dep, error) in [
        (
            "{path='../other'}".to_owned(),
            "Git package cannot depend on local path",
        ),
        (
            format!("{{git='file:///other',rev='{rev}'}}"),
            "unsupported Git URL",
        ),
    ] {
        write(
            &ports,
            "naktam.toml",
            &format!("{manifest}[dependencies]\nOther={dep}\n"),
        );
        fails(app, resolve, error);
    }
    #[cfg(unix)]
    {
        let external = app.join("external");
        fs::rename(&ports, &external).unwrap();
        std::os::unix::fs::symlink(external, &ports).unwrap();
        fails(app, resolve, "outside a bundled subdirectory");
    }
    assert_eq!(fs::read(app.join("naktam.package.lock")).unwrap(), lock);
}

#[test]
fn split_diagnostics_distinguish_bundled_types_from_direct_git_pins() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let (first, second) = ("a".repeat(40), "b".repeat(40));
    let cache = root.join(".naktam/deps");
    let pin = |rev: &str| format!("{{git='https://example.invalid/lib',rev='{rev}'}}");
    write(
        root,
        "naktam.toml",
        &format!(
            "[package]\nname='App'\nsource='.'\n[dependencies]\nLeft={}\nRight={}\n",
            pin(&first),
            pin(&second)
        ),
    );
    write(
        root,
        "main.nk",
        "!{ L = \"Left/Lib.nk\", R = \"Right/Api.nk\" }\nmain = L.take { value = R.Mk }",
    );
    write(
        &cache.join(&first),
        "naktam.toml",
        "[package]\nname='Left'\npublic=['Lib.nk']\n[dependencies]\nBase={path='sub'}\n",
    );
    write(
        &cache.join(&first),
        "src/Lib.nk",
        "!{ B = \"Base/Api.nk\" }\ntake : { value : B.Token } -> Nat\ntake = x => 0\n{ take }",
    );
    for package in [cache.join(&first).join("sub"), cache.join(&second)] {
        write(
            &package,
            "naktam.toml",
            "[package]\nname='Tokens'\npublic=['Api.nk']\n",
        );
        write(
            &package,
            "src/Api.nk",
            "Token ::= { Mk : Token; }\n{ Token, Mk }",
        );
    }
    assert!(run(root, &["package", "resolve"]).status.success());
    let error = run(root, &["check"]);
    let message = String::from_utf8(error.stderr).unwrap();
    assert!(
        message.contains(&format!(
            "expected via `Left:Base` (bundled with `Left` at Git {first})"
        )),
        "{message}"
    );
    assert!(
        message.contains(&format!("found via `Right` (Git {second})")),
        "{message}"
    );
    assert!(!message.contains("example.invalid") && !message.contains(".naktam/deps"));
}
