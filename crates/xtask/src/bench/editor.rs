use super::*;
use std::io::{BufRead, BufReader};
use std::time::Duration;

fn trial(exe: &Path, uri: &str, texts: &[String], libs: &Value) -> (Value, Vec<Value>) {
    let mut child = Command::new(exe)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let pid = child.id();
    let mut input = child.stdin.take().unwrap();
    let mut output = BufReader::new(child.stdout.take().unwrap());
    // Monitor only this server. Dropping the sender on a failed assertion also reaps it.
    let (tx, rx) = std::sync::mpsc::channel::<()>();
    let watchdog = std::thread::spawn(move || {
        let start = Instant::now();
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                return status;
            }
            if rx
                .recv_timeout(Duration::from_millis(50))
                .is_err_and(|e| e == std::sync::mpsc::RecvTimeoutError::Disconnected)
                || start.elapsed() > Duration::from_secs(180)
            {
                let _ = child.kill();
                return child.wait().unwrap();
            }
        }
    });
    let mut send = |method: &str, params: Value, id: Option<i32>| {
        let mut msg = json!({"jsonrpc":"2.0","method":method,"params":params});
        if let Some(id) = id {
            msg["id"] = json!(id)
        }
        let data = msg.to_string();
        write!(input, "Content-Length: {}\r\n\r\n{data}", data.len()).unwrap();
    };
    let mut receive = || -> Value {
        let mut size = None;
        loop {
            let mut header = String::new();
            assert!(
                output.read_line(&mut header).unwrap() > 0,
                "server disconnected"
            );
            if header == "\r\n" {
                break;
            }
            if let Some(n) = header.strip_prefix("Content-Length:") {
                size = Some(n.trim().parse::<usize>().unwrap())
            }
        }
        let mut data = vec![0; size.unwrap()];
        output.read_exact(&mut data).unwrap();
        serde_json::from_slice(&data).unwrap()
    };
    send(
        "initialize",
        json!({"capabilities":{},"initializationOptions":{"libraries":libs}}),
        Some(1),
    );
    let init = receive();
    assert!(init["id"] == 1 && init.get("result").is_some());
    send("initialized", json!({}), None);
    let mut elapsed = vec![];
    let mut diagnostics = vec![];
    for (i, text) in texts.iter().enumerate() {
        let version = i + 1;
        let mut doc = json!({"uri":uri,"version":version});
        let start = Instant::now();
        if version == 1 {
            doc["languageId"] = json!("naktam");
            doc["text"] = json!(text);
            send("textDocument/didOpen", json!({"textDocument":doc}), None)
        } else {
            send(
                "textDocument/didChange",
                json!({"textDocument":doc,"contentChanges":[{"text":text}]}),
                None,
            )
        }
        let msg = receive();
        elapsed.push(start.elapsed().as_micros() as u64);
        assert_eq!(msg["method"], "textDocument/publishDiagnostics");
        let params = &msg["params"];
        assert_eq!(params["uri"], uri);
        assert_eq!(params["version"], version);
        diagnostics.push(params["diagnostics"].clone())
    }
    let peak = fs::read_to_string(format!("/proc/{pid}/status"))
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))?
                .split_whitespace()
                .nth(1)?
                .parse::<usize>()
                .ok()
        });
    send("shutdown", Value::Null, Some(2));
    let reply = receive();
    assert!(reply["id"] == 2 && reply.get("error").is_none());
    send("exit", Value::Null, None);
    drop(input);
    assert!(watchdog.join().unwrap().success());
    drop(tx);
    (json!({"elapsed_us":elapsed,"peak_kib":peak}), diagnostics)
}

pub fn run(mut a: Args) {
    let runs = a.runs(4);
    let output = a.required("--output");
    let source = a.required("--source");
    let mut texts = vec![read(&source)];
    texts.extend(a.many("--edit").into_iter().map(read));
    let invalid = a
        .many("--invalid")
        .iter()
        .map(|n| n.parse::<usize>().unwrap())
        .collect::<BTreeSet<_>>();
    let mut libs = json!({});
    for spec in a.many("--library") {
        let (k, v) = spec.split_once('=').unwrap();
        libs[k] = json!(v)
    }
    let mut report = json!({
        "source": base(&source),
        "sha256": texts.iter().map(|t| digest(t.as_bytes())).collect::<Vec<_>>(),
        "executables": {}, "trials": {"before": [], "after": []},
    });
    let mut exes = BTreeMap::new();
    for label in order(0) {
        let exe = absolute(&a.required(&format!("--{label}")));
        report["executables"][label] = json!(digest(&fs::read(&exe).unwrap()));
        exes.insert(label, exe);
    }
    a.done();
    use percent_encoding::{NON_ALPHANUMERIC, utf8_percent_encode};
    const ALLOWED: percent_encoding::AsciiSet = NON_ALPHANUMERIC
        .remove(b'/')
        .remove(b'.')
        .remove(b'-')
        .remove(b'_')
        .remove(b'~');
    let uri = format!(
        "file://{}",
        utf8_percent_encode(absolute(&source).to_str().unwrap(), &ALLOWED)
    );
    let mut expected = None;
    for i in 0..runs {
        for label in order(i) {
            let (sample, diagnostics) = trial(&exes[label], &uri, &texts, &libs);
            if let Some(prev) = &expected {
                assert_eq!(prev, &diagnostics, "{label} trial {i}")
            } else {
                let counts = diagnostics
                    .iter()
                    .map(|ds| arr(ds).len())
                    .collect::<Vec<_>>();
                assert_eq!(
                    counts
                        .iter()
                        .enumerate()
                        .filter_map(|(i, n)| (*n > 0).then_some(i + 1))
                        .collect::<BTreeSet<_>>(),
                    invalid
                );
                report["diagnostics"] = json!(counts);
                expected = Some(diagnostics)
            }
            report["trials"][label].as_array_mut().unwrap().push(sample)
        }
    }
    for label in order(0) {
        let times = (0..texts.len())
            .map(|i| {
                median(
                    arr(&report["trials"][label])
                        .iter()
                        .map(|v| v["elapsed_us"][i].as_f64().unwrap())
                        .collect(),
                ) / 1000.
            })
            .collect::<Vec<_>>();
        println!("{label} median ms: {times:.1?}")
    }
    save(&output, &report)
}
