//! RPC payloads are already computed. Their builder must not contain the
//! generator's continuation (which can change independently of the payload).
use std::{env, fs, io::Write};

fn main() {
    let out = env::var_os("out").unwrap();
    let mode = env::var("naktamWrite").unwrap();
    if mode == "context" {
        fs::write(out, env::args().skip(1).collect::<Vec<_>>().join("\0")).unwrap();
        return;
    }
    if mode == "select" {
        std::os::unix::fs::symlink(env::args().nth(1).unwrap(), out).unwrap();
        return;
    }
    assert_eq!(mode, "write");
    let data = fs::read(env::var_os("naktamDataPath").unwrap()).unwrap();
    let mut file = fs::File::create(out).unwrap();
    for chunk in data.chunks(65536) {
        let hex = std::str::from_utf8(chunk).unwrap();
        let bytes: Vec<_> = (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect();
        file.write_all(&bytes).unwrap();
    }
}
