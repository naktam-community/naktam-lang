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
    let mut file = fs::File::create(out).unwrap();
    for arg in env::args().skip(1) {
        let chunk: Vec<_> = (0..arg.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&arg[i..i + 2], 16).unwrap())
            .collect();
        file.write_all(&chunk).unwrap();
    }
}
