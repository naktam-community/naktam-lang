//! Process doubles for CLI tests. Each invocation runs in a private fixture directory.
use std::{
    env, fs,
    io::{self, Write},
    path::Path,
    process::exit,
    time::{Duration, Instant},
};

fn append(file: impl AsRef<Path>, data: &str) {
    fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(file)
        .unwrap()
        .write_all(data.as_bytes())
        .unwrap();
}

fn compiler(args: &[&str]) {
    if args == ["link"] {
        for file in ["a.o", "b.o", "c.o"] {
            assert!(Path::new(file).exists());
        }
        print!("linked");
        return;
    }
    let name = args[3].trim_start_matches("./");
    let mode = env::var("MODE").unwrap();
    if mode == "serial" || name == "c.o" {
        if name != "a.o" {
            assert!(Path::new("a.o").exists());
        }
        if name == "c.o" {
            assert!(Path::new("b.o").exists());
        }
    } else {
        fs::write(format!("{name}.ready"), []).unwrap();
        let start = Instant::now();
        while !Path::new("a.o.ready").exists() || !Path::new("b.o.ready").exists() {
            assert!(start.elapsed() < Duration::from_secs(10), "missing sibling");
            std::thread::sleep(Duration::from_millis(1));
        }
        if mode == "fail" && name == "a.o" {
            exit(17)
        }
    }
    eprintln!("{name}");
    fs::write(name, []).unwrap();
}

fn workspace(args: &[&str]) {
    match args {
        ["append"] => append("log", "a"),
        ["capture"] => {
            append("log", "b");
            io::stdout().write_all(&[0, 255]).unwrap();
        }
        ["ok"] => (),
        ["fail"] => {
            eprintln!("invalid");
            exit(19)
        }
        ["partial"] => {
            print!("partial");
            eprintln!("invalid");
            exit(23)
        }
        _ => panic!("unexpected operation {args:?}"),
    }
}

fn drv(name: &str) -> String {
    format!("{:032}-{name}.drv", 0)
}
fn client(args: &[&str]) {
    let data = io::read_to_string(io::stdin()).unwrap();
    match args[2] {
        "derivation" => {
            append("recipes", &format!("{}\n", data.trim_end()));
            println!("/nix/store/{}", drv("generated"))
        }
        "hash" => println!("placeholder"),
        "store" => (),
        _ => panic!("unexpected client request {args:?}"),
    }
}

fn nix(args: &[&str]) {
    let last = args.last().unwrap();
    let line = args.join(" ");
    let mode = env::var("MODE").unwrap_or_default();
    let fixture = env::var("NAKTAM_TEST_NIX").unwrap();
    if matches!(fixture.as_str(), "batch" | "sync") {
        append("calls", &format!("{} {} {last}\n", args[0], args[1]));
    }
    match fixture.as_str() {
        "lock" => {
            append(env::var("LOG").unwrap(), &format!("{line}\n"));
            let name = drv("pkg");
            match args[0] {
                "flake" => {
                    assert_eq!(
                        env::current_dir().unwrap(),
                        Path::new(&env::var("SUB").unwrap())
                    );
                    assert_eq!(*last, "../project");
                    println!(r#"{{"url":"github:org/repo/locked"}}"#)
                }
                "eval" => {
                    assert!(matches!(
                        *last,
                        "github:org/repo/locked#pkg" | "github:org/repo/locked#new"
                    ));
                    println!("/nix/store/{name}")
                }
                "derivation" => println!(
                    r#"{{"derivations":{{"{name}":{{"outputs":{{"out":{{}},"dev":{{}}}}}}}}}}"#
                ),
                _ => panic!("{line}"),
            }
        }
        "refresh" => match args[0] {
            "config" => println!("x86_64-linux"),
            "eval" => {
                assert_eq!(*last, "pinned#.");
                let (_, tail) = line.split_once(r#""suite"."plugins""#).unwrap();
                assert!(tail.contains("allow-import-from-derivation false"));
                println!(r#"["rust-tool","rust-tool","lua","bad.name","bad#name"]"#)
            }
            _ => panic!("{line}"),
        },
        "batch" | "sync" => {
            let batch = fixture == "batch";
            let (x, y) = if batch {
                (drv("editor"), drv("plugin"))
            } else {
                (drv("a"), drv("b"))
            };
            match args {
                ["flake", "metadata", ..] if batch => {
                    let repo = match *last {
                        "tools" | "alias" => "tools",
                        "other" => "other",
                        _ => panic!("{line}"),
                    };
                    println!(r#"{{"url":"github:org/{repo}/pinned"}}"#)
                }
                ["config", "show", ..] if batch => {
                    assert_eq!(*last, "system");
                    println!("aarch64-linux")
                }
                ["eval", "--json", ..] if batch => {
                    assert_eq!(*last, "github:org/tools/pinned#.");
                    let mut rest = line.as_str();
                    for token in [
                        r#"packages."aarch64-linux""#,
                        r#"p."editor""#,
                        r#"p."plugins"."some-name""#,
                        "--no-write-lock-file --option allow-import-from-derivation false",
                    ] {
                        rest = rest.split_once(token).unwrap().1;
                    }
                    if mode == "short" {
                        println!("[]")
                    } else {
                        let (a, b) = if mode == "changed" { (y, x) } else { (x, y) };
                        println!(r#"["/nix/store/{a}","/nix/store/{b}"]"#)
                    }
                }
                ["eval", "--raw", ..] if batch => {
                    assert!(matches!(
                        *last,
                        "github:org/other/pinned#editor" | "github:org/tools/pinned#.editor"
                    ));
                    println!("/nix/store/{y}")
                }
                ["eval", "--raw", ..] => {
                    assert_eq!(*last, "github:org/tools/pinned#a");
                    println!("/nix/store/{}", if mode == "drift" { y } else { x })
                }
                ["derivation", "show", ..] => {
                    if !batch {
                        assert_eq!(args[2], "--offline")
                    }
                    println!(
                        r#"{{"derivations":{{"{x}":{{"outputs":{{"dev":{{}}}}}},"{y}":{{"outputs":{{"out":{{}}}}}}}}}}"#
                    )
                }
                _ => panic!("{line}"),
            }
        }
        _ => panic!("unknown fixture"),
    }
}
fn main() {
    let argv = env::args().collect::<Vec<_>>();
    let args = argv[1..].iter().map(String::as_str).collect::<Vec<_>>();
    match Path::new(&argv[0]).file_name().unwrap().to_str().unwrap() {
        "client" => client(&args),
        "tool" => workspace(&args),
        "cc" => compiler(&args),
        "nix" => nix(&args),
        "nix-store" => {
            assert_eq!(args.len(), 4);
            assert_eq!(args[..2], ["--check-validity", "--print-invalid"]);
            if env::var("MODE").unwrap() != "warm" {
                println!("{}", args[2])
            }
        }
        _ => panic!("{argv:?}"),
    }
}
