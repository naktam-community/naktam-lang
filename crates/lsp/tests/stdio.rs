use lsp_server::Message;
use serde_json::{Value, json};
use std::{
    io::BufReader,
    process::{Command, Stdio},
    sync::mpsc,
    thread,
    time::Duration,
};

fn session(init: Value, test: impl FnOnce(&mut dyn FnMut(Value), &dyn Fn() -> Value)) {
    let mut server = Command::new(env!("CARGO_BIN_EXE_naktam-lsp"))
        .env("PATH", "")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = server.stdin.take().unwrap();
    let mut output = BufReader::new(server.stdout.take().unwrap());
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        while let Some(message) = Message::read(&mut output).unwrap() {
            tx.send(serde_json::to_value(message).unwrap()).unwrap();
        }
    });
    let mut send = |msg: Value| {
        serde_json::from_value::<Message>(msg)
            .unwrap()
            .write(&mut input)
            .unwrap()
    };
    let recv = || rx.recv_timeout(Duration::from_secs(30)).unwrap();
    send(json!({"id":1,"method":"initialize","params":init}));
    assert_eq!(recv()["id"], 1);
    send(json!({"method":"initialized","params":{}}));
    test(&mut send, &recv);
    send(json!({"id":3,"method":"shutdown","params":null}));
    assert_eq!(recv()["id"], 3);
    send(json!({"method":"exit","params":null}));
    drop(input);
    assert!(server.wait().unwrap().success());
}

#[test]
fn versioned_diagnostics_and_goal_hover() {
    session(json!({}), check_editor);
}

fn check_editor(send: &mut dyn FnMut(Value), recv: &dyn Fn() -> Value) {
    // The checked-in lock supplies package names without editor configuration.
    let example = format!(
        "file://{}/../../examples/main.nk",
        env!("CARGO_MANIFEST_DIR")
    );
    send(
        json!({"method":"textDocument/didOpen","params":{"textDocument":{
            "uri":example,"version":1,"text":"!{ Object = \"Std/Object.nk\", hello : Object.ProducerRef = \"hello\" }\nmain = pure { default = hello }"
        }}}),
    );
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    send(json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":example}}}));
    assert_eq!(recv()["params"]["diagnostics"], json!([]));

    // A change of kind with identical names invalidates the checked shape.
    let dir = tempfile::tempdir().unwrap();
    let lock = dir.path().join("naktam.lock");
    let mixed = format!("file://{}/main.nk", dir.path().display());
    std::fs::write(&lock, "# naktam.lock v2\nsrc=store:/nix/store/file\n").unwrap();
    let text = "!{ Object = \"Std/Object.nk\", src : Object.StoreRef = \"src\" }\nmain = (refStore src).path";
    send(
        json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":mixed,"version":1,"text":text}}}),
    );
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    send(
        json!({"id":100,"method":"textDocument/hover","params":{"textDocument":{"uri":mixed},"position":{"line":1,"character":18}}}),
    );
    assert_eq!(
        recv()["result"]["contents"]["value"],
        "src : Std.Object.StoreRef"
    );
    std::fs::write(&lock, "# naktam.lock v1\nsrc=/nix/store/file.drv\n").unwrap();
    send(json!({"method":"workspace/didChangeWatchedFiles","params":{"changes":[]}}));
    assert!(
        recv()["params"]["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("Drv")
    );
    std::fs::write(&lock, "# naktam.lock v2\nsrc=drv:/nix/store/file.drv^dev\n").unwrap();
    send(
        json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":mixed,"version":2},"contentChanges":[{"text":"!{ Object = \"Std/Object.nk\", src : Object.StoreRef = \"src\" }\nmain = { raw : Object.Store = refStore src;\nraw. }"}]}}),
    );
    assert_eq!(recv()["params"]["version"], 2);
    send(
        json!({"id":101,"method":"textDocument/completion","params":{"textDocument":{"uri":mixed},"position":{"line":2,"character":4}}}),
    );
    assert_eq!(recv()["result"], json!([{"label":"path"}]));
    // Lock keys are not fields of an unknown receiver. Only local import
    // names are in scope in main, even during an incomplete edit.
    for (version, body) in [(3, "unknown."), (4, "inp")] {
        let text = format!(
            "!{{ Object = \"Std/Object.nk\", inputFile : Object.StoreRef = \"src\" }}\nmain = {body}"
        );
        send(
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":mixed,"version":version},"contentChanges":[{"text":text}]}}),
        );
        assert_eq!(recv()["params"]["version"], version);
        send(
            json!({"id":102,"method":"textDocument/completion","params":{"textDocument":{"uri":mixed},"position":{"line":1,"character":7 + body.len()}}}),
        );
        let result = recv();
        let labels = result["result"].as_array().unwrap();
        assert!(!labels.contains(&json!({"label":"src"})));
        assert_eq!(labels.contains(&json!({"label":"inputFile"})), version == 4);
    }
    send(json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":mixed}}}));
    assert_eq!(recv()["params"]["diagnostics"], json!([]));

    // A provider can be checked symbolically, even without an artifact lock.
    std::fs::remove_file(&lock).unwrap();
    let manifest = dir.path().join("naktam.toml");
    let provider = "[package]\nname='Demo'\nsource='.'\n[inputs.tools]\nfrom='sdk'\nprefix='tools'\n[inputs.sdk]\ntype='flake'\nurl='path:./not-present'\nprefix='sdk'\n";
    std::fs::write(&manifest, format!("{provider}output='dev'\n")).unwrap();
    let text = text.replace("\"src\"", "\"input:tools#headers^dev\"");
    send(
        json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":mixed,"version":1,"text":text}}}),
    );
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    let ns = "!{ p = \"input:tools^dev\" }\nmain = pure { a = p.headers, b = p.headers }";
    send(
        json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":mixed,"version":2},"contentChanges":[{"text":ns}]}}),
    );
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    send(
        json!({"id":103,"method":"textDocument/hover","params":{"textDocument":{"uri":mixed},"position":{"line":1,"character":37}}}),
    );
    let hover = recv();
    assert!(
        hover["result"]["contents"]["value"]
            .as_str()
            .is_some_and(|s| s.contains("p.headers") && s.contains("Store")),
        "{hover}"
    );
    // The editor must collect requirements from the unsaved imported module,
    // not its disk copy or the set of all open documents.
    let child = format!("file://{}/Tools.nk", dir.path().display());
    std::fs::write(dir.path().join("Tools.nk"), "{ headers = 0 }").unwrap();
    let tools = "!{ p = \"input:tools\" }\n{ headers = p.headers }";
    send(
        json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":child,"version":1,"text":tools}}}),
    );
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    let entry = "!{ T = \"Tools.nk\", O = \"Std/Object.nk\" }\nmain = { h : O.StoreRef = T.headers; pure { h } }";
    send(
        json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":mixed,"version":3},"contentChanges":[{"text":entry}]}}),
    );
    let response = recv();
    assert_eq!(response["params"]["version"], 3);
    assert_eq!(response["params"]["diagnostics"], json!([]));
    // Changing only the parent changes the imported member's symbolic type.
    std::fs::write(&manifest, provider).unwrap();
    send(json!({"method":"workspace/didChangeWatchedFiles","params":{"changes":[]}}));
    let response = recv();
    assert_eq!(response["params"]["uri"], mixed);
    assert!(
        !response["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    std::fs::write(&manifest, format!("{provider}output='dev'\n")).unwrap();
    send(json!({"method":"workspace/didChangeWatchedFiles","params":{"changes":[]}}));
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    send(json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":child}}}));
    assert_eq!(recv()["params"]["uri"], child);
    let response = recv();
    assert_eq!(response["params"]["uri"], mixed);
    assert!(
        !response["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    send(
        json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":mixed,"version":4},"contentChanges":[{"text":ns}]}}),
    );
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    std::fs::write(&manifest, "[package]\nname='Demo'\nsource='.'\n").unwrap();
    send(json!({"method":"workspace/didChangeWatchedFiles","params":{"changes":[]}}));
    assert!(
        recv()["params"]["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("unknown input `tools`")
    );
    send(json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":mixed}}}));
    assert_eq!(recv()["params"]["diagnostics"], json!([]));

    // Incomplete projections need only the import map and a local name index.
    std::fs::write(&manifest, "[package]\nname='Demo'\nsource='.'\n[inputs.tools]\ntype='manifest'\npath='objects'\n[inputs.plugins]\nfrom='tools'\nprefix='suite'\n").unwrap();
    std::fs::write(
        dir.path().join("objects"),
        concat!(
            "# naktam.lock v2\n",
            "suite.extras.search-plugin=drv:/nix/store/plugin.drv\n",
            "suite.extras.syntax.rust=drv:/nix/store/lang.drv\n",
            "suite.extras.search-plugin.nvim=drv:/nix/store/nvim.drv\n",
            "other=store:/nix/store/other\n"
        ),
    )
    .unwrap();
    let complete = |send: &mut dyn FnMut(Value), version, body: &str| {
        let text = format!("!{{ p = \"input:plugins#extras^out\" }}\nmain = {body}");
        send(
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":mixed,"version":version,"text":text}}}),
        );
        assert_eq!(recv()["params"]["version"], version);
        send(
            json!({"id":104,"method":"textDocument/completion","params":{"textDocument":{"uri":mixed},"position":{"line":1,"character":7 + body.encode_utf16().count()}}}),
        );
        let items = recv()["result"].clone();
        send(json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":mixed}}}));
        assert_eq!(recv()["params"]["diagnostics"], json!([]));
        items
    };
    let items = complete(send, 1, "p.");
    assert_eq!(items.as_array().unwrap().len(), 2, "{items}");
    assert_eq!(items[0]["label"], "search-plugin");
    assert_eq!(items[1]["label"], "syntax");
    let items = complete(send, 2, "p.se");
    assert_eq!(items.as_array().unwrap().len(), 1);
    assert_eq!(
        items[0]["textEdit"],
        json!({"newText":"[\"search-plugin\"]", "range":{"start":{"line":1,"character":8},"end":{"line":1,"character":11}}})
    );
    assert_eq!(complete(send, 3, "p.syntax."), json!([{"label":"rust"}]));
    assert_eq!(
        complete(send, 4, "p[\"search-plugin\"]."),
        json!([{"label":"nvim"}])
    );
    let shadow = complete(send, 5, "{ p = { local = 1 }; p.");
    assert!(
        !shadow
            .as_array()
            .unwrap()
            .iter()
            .any(|i| i["label"] == "syntax")
    );

    let uri = "file:///test.nk";
    let prefix = "proof = n => { label = \"🍵\"; ";
    let col = prefix.encode_utf16().count();
    let src = format!("proof : (n : Nat) -> n === n\r\n{prefix}? }}");
    send(
        json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":src}}}),
    );
    let published = recv();
    assert_eq!(published["method"], "textDocument/publishDiagnostics");
    assert_eq!(published["params"]["version"], 1);
    let d = &published["params"]["diagnostics"][0];
    let pos = json!({"line":1,"character":col});
    assert_eq!(
        d["range"],
        json!({"start":pos,"end":{"line":1,"character":col+1}})
    );
    let hover = json!({"id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":uri},"position":pos}});
    send(hover.clone());
    let response = recv();
    let goal = response["result"]["contents"]["value"].as_str().unwrap();
    assert!(
        goal.contains("n : Nat") && goal.contains("⊢ n = n"),
        "{goal}"
    );

    send(
        json!({"id":4,"method":"textDocument/codeAction","params":{"textDocument":{"uri":uri},"range":{"start":pos,"end":pos}}}),
    );
    let actions = recv();
    let edit = &actions["result"][0]["edit"]["changes"][uri][0];
    assert_eq!(edit["newText"], "Refl");
    assert_eq!(edit["range"], d["range"]);
    send(
        json!({"id":5,"method":"textDocument/semanticTokens/full","params":{"textDocument":{"uri":uri}}}),
    );
    let tokens = recv();
    let data = tokens["result"]["data"].as_array().unwrap();
    assert!(!data.is_empty() && data.len() % 5 == 0);
    assert!(data.chunks(5).any(|t| t[3] == 7 && t[2] == 4)); // quoted non-BMP character
    let change = |version, text: String| {
        json!({"method":"textDocument/didChange","params":{
            "textDocument":{"uri":uri,"version":version},"contentChanges":[{"text":text}]
        }})
    };
    send(change(2, src.replace('?', ";")));
    let syntax = recv();
    assert_eq!(syntax["params"]["version"], 2);
    assert_eq!(syntax["params"]["diagnostics"][0]["range"]["start"], pos);
    send(hover);
    assert_eq!(recv()["result"], Value::Null);
    send(change(3, src.replace('?', "Refl")));
    let fixed = recv();
    assert_eq!(fixed["params"]["version"], 3);
    assert_eq!(fixed["params"]["diagnostics"], json!([]));
    for (version, text, line, col, label) in [
        (4, "!{ L = \"Std/", 0, 12, "List.nk"),
        (5, "!{ L = \"Std/List.nk\" }\nmain = L.", 1, 9, "sum"),
    ] {
        send(change(version, text.into()));
        assert_eq!(recv()["params"]["version"], version);
        send(
            json!({"id":version+10,"method":"textDocument/completion","params":{
                "textDocument":{"uri":uri},"position":{"line":line,"character":col}
            }}),
        );
        assert!(
            recv()["result"]
                .as_array()
                .unwrap()
                .iter()
                .any(|item| item["label"] == label)
        );
    }
    send(change(
        6,
        "!{ L = \"Std/List.nk\" }\nmain = L.sum [1,2]".into(),
    ));
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    send(json!({"id":18,"method":"textDocument/completion","params":{
        "textDocument":{"uri":uri},"position":{"line":1,"character":7}
    }}));
    let names = recv()["result"].clone();
    let names = names.as_array().unwrap();
    assert!(names.iter().any(|item| item["label"] == "L"));
    assert!(!names.iter().any(|item| item["label"] == "Std.List.sum"));
    send(json!({"id":16,"method":"textDocument/definition","params":{
        "textDocument":{"uri":uri},"position":{"line":1,"character":10}
    }}));
    let definition = recv()["result"].clone();
    assert_eq!(definition["uri"], "naktam-std:///Std/List.nk");
    send(json!({"id":17,"method":"naktam/stdlibSource","params":{
        "textDocument":{"uri":definition["uri"]}
    }}));
    let line = definition["range"]["start"]["line"].as_u64().unwrap() as usize;
    assert!(
        recv()["result"]
            .as_str()
            .unwrap()
            .lines()
            .nth(line)
            .unwrap()
            .starts_with("sum =")
    );
    let body = r"size = \{ Z => 0; S n => 1 + size n; }";
    send(change(
        7,
        format!("D ::= {{ Z : D; S : D -> D; }}\nsize : D -> Nat\n{body}"),
    ));
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    send(json!({"id":19,"method":"textDocument/definition","params":{
        "textDocument":{"uri":uri},"position":{"line":2,"character":body.rfind("size").unwrap()}
    }}));
    assert_eq!(
        recv()["result"]["range"]["start"],
        json!({"line":2,"character":0})
    );
    // All opened fields point to `...`, but a search for x must not return y.
    let body = r"sum = \{ {...} => x + y + x; }";
    send(change(
        8,
        format!("sum : {{ x : Nat, y : Nat }} -> Nat\n{body}"),
    ));
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    let pos = json!({"line":1,"character":body.find('x').unwrap()});
    send(json!({"id":20,"method":"textDocument/definition","params":{
        "textDocument":{"uri":uri},"position":pos
    }}));
    assert_eq!(
        recv()["result"]["range"]["start"],
        json!({"line":1,"character":body.find("...").unwrap()})
    );
    send(json!({"id":21,"method":"textDocument/references","params":{
        "textDocument":{"uri":uri},"position":pos,"context":{"includeDeclaration":false}
    }}));
    let refs = recv();
    assert_eq!(refs["result"].as_array().unwrap().len(), 2);
    assert_eq!(
        refs["result"][1]["range"]["start"]["character"],
        body.rfind('x').unwrap()
    );
    send(json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":uri}}}));
    assert_eq!(recv()["params"]["diagnostics"], json!([]));
    let lib = "file:///Lib.nk";
    for (file, text) in [
        (lib, "n = 42\n{ answer = n }"),
        (uri, "!{ L = \"Lib.nk\" }\nmain = L.answer + L.answer"),
    ] {
        send(
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":file,"version":1,"text":text}}}),
        );
        assert_eq!(recv()["params"]["diagnostics"], json!([]));
    }
    let target = json!({"line":1,"character":10});
    for (id, method) in [(6, "definition"), (7, "references"), (8, "hover")] {
        send(
            json!({"id":id,"method":format!("textDocument/{method}"),"params":{"textDocument":{"uri":uri},"position":target,"context":{"includeDeclaration":false}}}),
        );
        let result = recv();
        let r = &result["result"];
        match method {
            "definition" => {
                assert_eq!(r["uri"], lib);
                assert_eq!(r["range"]["start"], json!({"line":0,"character":0}));
            }
            "references" => assert_eq!(r.as_array().unwrap().len(), 3),
            _ => assert_eq!(r["contents"]["value"], "L.answer : Nat"),
        }
    }
    send(
        json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":lib,"version":2},"contentChanges":[{"text":"n = True\n{ answer = n }"}]}}),
    );
    let mut updates = vec![recv(), recv()];
    let importer = updates
        .iter_mut()
        .find(|update| update["params"]["uri"] == uri)
        .unwrap();
    assert!(
        importer["params"]["diagnostics"][0]["message"]
            .as_str()
            .unwrap()
            .contains("Type mismatch")
    );
}

#[test]
fn package_workspace_follows_shared_checkouts_and_preserves_open_buffers_on_reload() {
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let app = root.join("consumer app");
    let rev = "a".repeat(40);
    let cached = app.join(".naktam/deps").join(&rev);
    let local = root.join("local lib 仮");
    let other = root.join("other");
    let adapter = root.join("adapter");
    let pin = format!("{{ git='https://example.invalid/lib', rev='{rev}' }}");
    for (dir, n) in [(&cached, "0"), (&local, "1"), (&other, "2")] {
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("naktam.toml"),
            "[package]\nname='Numbers'\npublic=['N.nk']\n",
        )
        .unwrap();
        fs::write(dir.join("src/N.nk"), format!("n = {n}\n{{ n }}")).unwrap();
    }
    fs::create_dir(&adapter).unwrap();
    fs::write(
        adapter.join("naktam.toml"),
        format!(
            "[package]\nname='Adapter'\nsource='.'\npublic=['Api.nk']\n[dependencies]\nBase={pin}\n"
        ),
    )
    .unwrap();
    fs::write(
        adapter.join("Api.nk"),
        "!{ B = \"Base/N.nk\" }\n{ n = B.n }",
    )
    .unwrap();
    let manifest = format!(
        "[package]\nname='App'\nsource='.'\n[dependencies]\nDirect={pin}\nAdapter={{path='../adapter'}}\n"
    );
    fs::write(app.join("naktam.toml"), &manifest).unwrap();
    naktam_db::packages::resolve(
        &app,
        &mut Default::default(),
        Some(|_, _| panic!("unexpected fetch")),
    )
    .unwrap();
    let lock = app.join("naktam.package.lock");
    let approved = fs::read(&lock).unwrap();
    let workspace = app.join("dev.toml");
    let spec = "[replace]\n'Adapter:Base'='../local lib 仮'\n";
    fs::write(&workspace, spec).unwrap();
    let uri = |path: &std::path::Path| format!("file://{}", path.display()).replace(' ', "%20");
    let main = uri(&app.join("main.nk"));
    let canonical = naktam_db::file_uri(&local.join("src/N.nk"));
    let dep = canonical.replace("%E4%BB%AE", "%e4%bb%ae");
    let alternate = uri(&other.join("src/N.nk"));
    let init = json!({"rootUri":uri(&app),"initializationOptions":{"workspace":"dev.toml","libraries":{}}});
    session(init, |send, recv| {
        let open = |file: &str, version, text: &str| json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":file,"version":version,"text":text}}});
        let watch = |path: &std::path::Path| json!({"method":"workspace/didChangeWatchedFiles","params":{"changes":[{"uri":uri(path),"type":2}]}});
        let definition = |id| json!({"id":id,"method":"textDocument/definition","params":{"textDocument":{"uri":main},"position":{"line":1,"character":9}}});
        let diagnostics = |file: &str, version, expected: &str| {
            let msg = recv();
            assert_eq!(msg["method"], "textDocument/publishDiagnostics", "{msg}");
            let p = &msg["params"];
            assert_eq!(p["uri"], file, "{p}");
            assert_eq!(p["version"], version, "{p}");
            if expected.is_empty() {
                assert_eq!(p["diagnostics"], json!([]), "{p}");
            } else {
                assert!(
                    p["diagnostics"][0]["message"]
                        .as_str()
                        .unwrap()
                        .contains(expected),
                    "{p}"
                );
            }
        };
        // The entry exists only in the editor. Both routes use the same file.
        send(open(
            &main,
            7,
            "!{ D = \"Direct/N.nk\", A = \"Adapter/Api.nk\" }\nmain = D.n + A.n",
        ));
        diagnostics(&main, 7, "");
        send(definition(10));
        assert_eq!(recv()["result"]["uri"], canonical);
        send(open(&dep, 1, "n = 1\n{ n }"));
        diagnostics(&dep, 1, "");
        send(definition(15));
        assert_eq!(recv()["result"]["uri"], dep);
        send(json!({"id":14,"method":"textDocument/references","params":{
            "textDocument":{"uri":main},"position":{"line":1,"character":9},
            "context":{"includeDeclaration":false}
        }}));
        let refs = recv();
        let refs = refs["result"].as_array().unwrap();
        assert!(
            refs.iter()
                .any(|loc| loc["uri"] == uri(&adapter.join("Api.nk"))),
            "{refs:?}"
        );
        assert!(refs.iter().any(|loc| loc["uri"] == main), "{refs:?}");
        send(
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":dep,"version":2},"contentChanges":[{"text":"-- unsaved\nn = True\n{ n }"}]}}),
        );
        diagnostics(&main, 7, "Type mismatch");
        diagnostics(&dep, 2, "");
        fs::write(&workspace, "[replace]\nDirect='../other'\n").unwrap();
        send(watch(&workspace));
        diagnostics(&main, 7, "");
        send(definition(11));
        assert_eq!(recv()["result"]["uri"], alternate);
        // Reject a broken graph, never serve stale navigation, then recover
        // without restarting or losing the unsaved Boolean definition.
        fs::write(&workspace, "[replace]\nMissing='../other'\n").unwrap();
        send(watch(&workspace));
        diagnostics(&main, 7, "unknown workspace route");
        diagnostics(&dep, 2, "unknown workspace route");
        send(definition(12));
        assert_eq!(recv()["result"], Value::Null);
        fs::write(&workspace, spec).unwrap();
        send(watch(&workspace));
        diagnostics(&main, 7, "Type mismatch");
        diagnostics(&dep, 2, "");
        send(json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":dep}}}));
        assert_eq!(recv()["params"]["uri"], dep);
        diagnostics(&main, 7, "");
        fs::write(local.join("src/N.nk"), "-- saved\nn = 9\n{ n }").unwrap();
        send(watch(&local.join("src/N.nk")));
        send(definition(13));
        let result = recv();
        assert_eq!(result["result"]["uri"], canonical);
        assert_eq!(result["result"]["range"]["start"]["line"], 1);
        // The original pin must still be verifiable even while replaced.
        let offline = root.join("offline");
        fs::rename(&cached, &offline).unwrap();
        send(watch(&lock));
        diagnostics(&main, 7, "naktam package restore");
        assert!(!cached.exists());
        fs::rename(&offline, &cached).unwrap();
        send(watch(&lock));
        diagnostics(&main, 7, "");
    });
    assert_eq!(fs::read(lock).unwrap(), approved);
    assert_eq!(
        fs::read_to_string(app.join("naktam.toml")).unwrap(),
        manifest
    );
    assert!(!app.join("main.nk").exists());

    // An installed publication binds the same pin to its immutable tree.
    // Navigate to that file directly, without a workspace or tools on PATH.
    #[cfg(unix)]
    {
        let tree = root.join(format!("store tree-naktam-{rev}"));
        fs::rename(&cached, &tree).unwrap();
        std::os::unix::fs::symlink(&tree, &cached).unwrap();
        session(json!({"rootUri":uri(&app)}), |send, recv| {
            send(
                json!({"method":"textDocument/didOpen","params":{"textDocument":{
                    "uri":main,"version":1,"text":"!{ D = \"Direct/N.nk\", A = \"Adapter/Api.nk\" }\nmain = D.n + A.n"
                }}}),
            );
            assert_eq!(recv()["params"]["diagnostics"], json!([]));
            send(json!({"id":22,"method":"textDocument/definition","params":{
                "textDocument":{"uri":main},"position":{"line":1,"character":9}
            }}));
            assert_eq!(
                recv()["result"]["uri"],
                naktam_db::file_uri(&tree.join("src/N.nk"))
            );
        });
    }
}

#[test]
fn split_diagnostic_uses_the_current_workspace_even_for_identical_sources() {
    use std::fs;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let app = root.join("app");
    let rev = "a".repeat(40);
    for dir in [
        app.join(".naktam/deps").join(&rev),
        root.join("one"),
        root.join("two"),
    ] {
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("naktam.toml"),
            "[package]\nname='Types'\npublic=['Api.nk']\n",
        )
        .unwrap();
        fs::write(
            dir.join("src/Api.nk"),
            "Token ::= { Mk : Token; }\ntake : Token -> Nat\ntake = x => 1\n{ Mk, take }",
        )
        .unwrap();
    }
    fs::write(app.join("naktam.toml"), format!("[package]\nname='Client'\nsource='.'\n[dependencies]\nA={{git='https://example.invalid/types',rev='{rev}'}}\nB={{path='../two'}}\n")).unwrap();
    naktam_db::packages::resolve(&app, &mut Default::default(), Some(|_, _| unreachable!()))
        .unwrap();
    let spec = app.join("dev.toml");
    fs::write(&spec, "[replace]\nA='../one'\n").unwrap();
    let uri = naktam_db::file_uri(&app.join("main.nk"));
    let init = json!({"rootUri":naktam_db::file_uri(&app),"initializationOptions":{"workspace":"dev.toml"}});
    session(init, |send, recv| {
        send(
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,
            "text":"!{ X = \"A/Api.nk\", Y = \"B/Api.nk\" }\nmain = X.take Y.Mk"}}}),
        );
        let msg = recv();
        let diagnostic = &msg["params"]["diagnostics"][0];
        let text = diagnostic["message"].as_str().unwrap();
        assert!(
            text.contains("expected via `A` (workspace replacement)"),
            "{msg}"
        );
        assert!(text.contains("found via `B` (local path)") && !text.contains(&rev));
        assert_eq!(diagnostic["range"]["start"]["line"], 1);
        fs::write(&spec, "[replace]\nA='../two'\n").unwrap();
        send(json!({"method":"workspace/didChangeWatchedFiles","params":{"changes":[]}}));
        assert_eq!(recv()["params"]["diagnostics"], json!([]));
    });
}

#[test]
fn same_text_version_refreshes_closed_imports_and_publishes_diagnostics() {
    let dir = tempfile::tempdir().unwrap();
    let lib = dir.path().join("Lib.nk");
    let uri = naktam_db::file_uri(&dir.path().join("Main.nk"));
    let text = "!{ L = \"Lib.nk\" }\nx : Nat\nx = L.value";
    session(json!({}), |send, recv| {
        for (i, value) in ["1", "1", "True", "1"].iter().enumerate() {
            std::fs::write(&lib, format!("{{ value = {value} }}")).unwrap();
            let version = i + 1;
            if i == 0 {
                send(
                    json!({"method":"textDocument/didOpen","params":{"textDocument":{
                        "uri":uri,"version":version,"text":text
                    }}}),
                );
            } else {
                send(json!({"method":"textDocument/didChange","params":{
                    "textDocument":{"uri":uri,"version":version},"contentChanges":[{"text":text}]
                }}));
            }
            let response = recv();
            let params = &response["params"];
            assert_eq!(params["version"], version);
            assert_eq!(params["uri"], uri);
            assert_eq!(params["diagnostics"].as_array().unwrap().is_empty(), i != 2);
        }
    });
}
