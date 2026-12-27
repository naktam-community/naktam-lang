use lsp_server::Message;
use serde_json::{Value, json};
use std::{
    io::BufReader,
    process::{Command, Stdio},
    sync::mpsc,
    thread,
    time::Duration,
};

#[test]
fn versioned_diagnostics_and_goal_hover() {
    let mut server = Command::new(env!("CARGO_BIN_EXE_naktam-lsp"))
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
    send(json!({"id":1,"method":"initialize","params":{}}));
    assert_eq!(recv()["id"], 1);
    send(json!({"method":"initialized","params":{}}));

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
    let items = complete(&mut send, 1, "p.");
    assert_eq!(items.as_array().unwrap().len(), 2, "{items}");
    assert_eq!(items[0]["label"], "search-plugin");
    assert_eq!(items[1]["label"], "syntax");
    let items = complete(&mut send, 2, "p.se");
    assert_eq!(items.as_array().unwrap().len(), 1);
    assert_eq!(
        items[0]["textEdit"],
        json!({"newText":"[\"search-plugin\"]", "range":{"start":{"line":1,"character":8},"end":{"line":1,"character":11}}})
    );
    assert_eq!(
        complete(&mut send, 3, "p.syntax."),
        json!([{"label":"rust"}])
    );
    assert_eq!(
        complete(&mut send, 4, "p[\"search-plugin\"]."),
        json!([{"label":"nvim"}])
    );
    let shadow = complete(&mut send, 5, "{ p = { local = 1 }; p.");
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
    send(json!({"id":3,"method":"shutdown","params":null}));
    assert_eq!(recv()["id"], 3);
    send(json!({"method":"exit","params":null}));
    drop(input);
    assert!(server.wait().unwrap().success());
}
