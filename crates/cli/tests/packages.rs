//! All checks run offline. Only the sync test uses Git, with a local remote.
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
    fails(d, &["package", "graph", "app", "--json"], "missing `Lib`");
    let out = Command::new(env!("CARGO_BIN_EXE_naktam"))
        .current_dir(d)
        .args(["sync", "--locked", "app"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    assert_eq!(fs::read_to_string(&lock).unwrap(), pinned);
    fs::remove_dir_all(&repo).unwrap();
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
    fails(d, &["check", entry], "Type mismatch");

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
