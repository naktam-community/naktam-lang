//! Standalone builder for the backend feasibility test. No host evaluator,
//! compiler, or scheduler is available at build time.
use std::{
    env, fs,
    io::Write,
    process::{Command, Stdio},
};

const OUT: &str = "/1rz4g4znpzjwh1xymhjpm42vipw92pr73vdgl6xs1hycac8kf2n9";
const DEV: &str = "/02qcpld1y6xhs5gz9bchpxaw0xdhmsp5dv88lh25r2ss44kh8dxz";
fn var(name: &str) -> String {
    env::var(name).unwrap()
}
fn main() {
    let builder = var("builder");
    let srcs = var("sources");
    let out = || var("out");
    match env::args().nth(1).unwrap().as_str() {
        "generate" => fs::write(out(), format!(r#"Derive([("out","","text:sha256","")],[],[{srcs}],"x86_64-linux","{builder}",["nested"],[("builder","{builder}"),("name","nested.drv"),("out","{OUT}"),("sources",{})])"#, quoted(&srcs))).unwrap(),
        "nested" => fs::write(out(), format!(r#"Derive([("dev","","r:sha256",""),("out","","r:sha256","")],[],[{srcs}],"x86_64-linux","{builder}",["leaf"],[("builder","{builder}"),("dev","{DEV}"),("name","leaf"),("out","{OUT}"),("sources",{})])"#, quoted(&srcs))).unwrap(),
        "leaf" => { fs::write(var("dev"), "header").unwrap(); fs::write(out(), "object").unwrap(); }
        "child" => fs::write(out(), env::args().nth(2).unwrap()).unwrap(),
        "aggregate" => fs::write(out(), env::args().skip(2).map(|p| fs::read_to_string(p).unwrap()).collect::<String>()).unwrap(),
        "rpc" => generate_graph(),
        _ => panic!("unexpected mode"),
    }
}
fn quoted(s: &str) -> String {
    format!("{s:?}")
}
fn nix() -> Command {
    let mut c = Command::new(var("client"));
    c.args([
        "--extra-experimental-features",
        "nix-command ca-derivations dynamic-derivations",
    ]);
    c
}
fn add(name: &str, args: &str, deps: &str) -> String {
    let builder = var("builder");
    let srcs = var("sources").replace("/nix/store/", "");
    let json = format!(
        r#"{{"version":4,"name":"{name}","system":"x86_64-linux","builder":"{builder}","args":[{args}],"env":{{"builder":"{builder}","name":"{name}","out":"{OUT}","sources":{}}},"inputs":{{"drvs":{{{deps}}},"srcs":[{srcs}]}},"outputs":{{"out":{{"method":"nar","hashAlgo":"sha256"}}}}}}"#,
        quoted(&srcs)
    );
    let mut child = nix()
        .args(["derivation", "add"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(json.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(result.status.success());
    String::from_utf8(result.stdout).unwrap().trim().to_owned()
}

// The RPC sandbox cannot open a newly registered .drv. Pass Nix's
// downstream placeholder and the corresponding explicit dependency edge.
fn generate_graph() {
    let mut deps = Vec::new();
    let mut files = Vec::new();
    for name in fs::read_to_string(var("modules")).unwrap().lines() {
        assert!(!name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric()));
        let drv = add(name, &format!(r#""child","{name}""#), "");
        let base = drv.strip_prefix("/nix/store/").unwrap();
        deps.push(format!(
            r#""{base}":{{"outputs":["out"],"dynamicOutputs":{{}}}}"#
        ));
        let mut hash = nix()
            .args(["hash", "file", "--type", "sha256", "--base32", "/dev/stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        write!(
            hash.stdin.take().unwrap(),
            "nix-upstream-output:{}:{name}",
            &base[..32]
        )
        .unwrap();
        let result = hash.wait_with_output().unwrap();
        assert!(result.status.success());
        files.push(quoted(&format!(
            "/{}",
            String::from_utf8(result.stdout).unwrap().trim()
        )));
    }
    let result = add(
        "aggregate",
        &format!(r#""aggregate",{}"#, files.join(",")),
        &deps.join(","),
    );
    assert!(
        nix()
            .args(["store", "submit-output", &result, "out"])
            .status()
            .unwrap()
            .success()
    );
}
