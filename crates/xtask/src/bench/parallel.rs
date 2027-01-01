use super::*;
use std::{
    io::{Seek, SeekFrom},
    os::unix::process::CommandExt,
    time::Duration,
};
// Prefer separate physical cores, then SMT siblings.
fn available() -> Vec<usize> {
    let mut cores = vec![];
    let mut siblings = vec![];
    let mut seen = BTreeSet::new();
    let mut set = unsafe { std::mem::zeroed::<libc::cpu_set_t>() };
    assert_eq!(
        unsafe { libc::sched_getaffinity(0, size_of_val(&set), &mut set) },
        0
    );
    for i in 0..libc::CPU_SETSIZE as usize {
        if unsafe { libc::CPU_ISSET(i, &set) } {
            let id = fs::read_to_string(format!(
                "/sys/devices/system/cpu/cpu{i}/topology/thread_siblings_list"
            ))
            .unwrap_or_else(|_| i.to_string());
            if seen.insert(id) {
                cores.push(i)
            } else {
                siblings.push(i)
            }
        }
    }
    cores.extend(siblings);
    cores.truncate(4);
    assert!(cores.len() >= 2, "need two available CPUs");
    cores
}

struct Sample {
    wall: f64,
    cores: f64,
    rss: f64,
    peak: usize,
}

fn measure(c: &mut Command, cpus: &[usize], sample: bool) -> (Vec<u8>, Sample) {
    let mut file = tempfile::tempfile().unwrap();
    c.stdout(file.try_clone().unwrap());
    // Prepare the mask before fork. Only the affinity syscall runs in the child.
    unsafe {
        let mut mask = std::mem::zeroed::<libc::cpu_set_t>();
        for &id in cpus {
            libc::CPU_SET(id, &mut mask)
        }
        c.pre_exec(move || {
            if libc::sched_setaffinity(0, size_of_val(&mask), &mask) == 0 {
                Ok(())
            } else {
                Err(std::io::Error::last_os_error())
            }
        });
    }
    let start = Instant::now();
    let child = c.spawn().unwrap();
    let tasks = format!("/proc/{}/task", child.id());
    let mut peak = 1;
    let mut status = 0;
    let mut r = std::mem::MaybeUninit::uninit();
    loop {
        // wait4 reaps this specific child, preserving per-process CPU and peak RSS.
        let pid = unsafe {
            libc::wait4(
                child.id() as i32,
                &mut status,
                if sample { libc::WNOHANG } else { 0 },
                r.as_mut_ptr(),
            )
        };
        if pid > 0 {
            break;
        }
        if pid < 0 {
            let err = std::io::Error::last_os_error();
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted);
            continue;
        }
        if let Ok(threads) = fs::read_dir(&tasks) {
            peak = peak.max(threads.count())
        }
        std::thread::sleep(Duration::from_millis(3))
    }
    let wall = start.elapsed().as_secs_f64();
    let r = unsafe { r.assume_init() };
    assert_eq!(status, 0, "{c:?}");
    assert!(peak <= cpus.len(), "{c:?}: exceeded thread budget ({peak})");
    file.seek(SeekFrom::Start(0)).unwrap();
    let mut data = vec![];
    file.read_to_end(&mut data).unwrap();
    (
        data,
        Sample {
            wall,
            cores: cpu(&r) / wall,
            rss: r.ru_maxrss as f64 / 1024.,
            peak,
        },
    )
}

fn fixtures(dir: &Path) {
    let fields = (0..28)
        .map(|i| format!("v{i} = x + {i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let body = (0..90)
        .map(|i| format!("f{i} = (x : Nat) => {{ {fields} }}\n"))
        .collect::<String>()
        + "{ f0 }\n";
    for k in ["A", "B", "C", "D"] {
        write(dir.join(format!("{k}.nk")), &body)
    }
    write(
        dir.join("main.nk"),
        "!{ A = \"A.nk\", B = \"B.nk\", C = \"C.nk\", D = \"D.nk\" }\nmain = (A.f0 0).v0 + (B.f0 1).v0 + (C.f0 2).v0 + (D.f0 3).v0\n",
    );
    for (name, body) in [
        ("independent", "independent (job 1) (job 2)"),
        ("both", "B.both (job 1) (job 2)"),
        (
            "collect",
            "B.collect { a = job 1, b = job 2, c = job 3, d = job 4 }",
        ),
    ] {
        write(
            dir.join(format!("{name}.nk")),
            format!(
                "!{{ B = \"Std/Build.nk\" }}\njob = (n : Nat) => B.pure (foldNat n (i => x => x + 1) 600000)\nmain = {body}\n"
            ),
        )
    }
}

pub fn run(mut a: Args) {
    let runs = a.runs(3);
    let collection = a.take("--collection");
    let rebuild = a.flag("--rebuild");
    assert!(
        !rebuild || collection.is_some(),
        "--rebuild requires --collection"
    );
    let cli = a.cli(true);
    a.done();
    let cpus = available();
    let bench = |name: &str, dir: &Path, args: &[&str]| {
        let nix = name == "gnum4 rebuild";
        let sample = !nix && name != "add";
        let mut expected = None;
        let mut results = BTreeMap::new();
        for i in 0..runs {
            let mut widths = [1, cpus.len()];
            if i % 2 == 1 {
                widths.reverse()
            }
            for n in widths {
                let mut c = if nix {
                    Command::new("nix")
                } else {
                    Command::new(&cli)
                };
                c.args(args).current_dir(dir);
                if nix {
                    c.arg("--cores").arg(n.to_string());
                }
                let (out, row) = measure(&mut c, &cpus[..n], sample);
                if let Some(old) = &expected {
                    assert_eq!(old, &out, "{name} output changed")
                };
                expected = Some(out);
                results.entry(n).or_insert_with(Vec::new).push(row)
            }
        }
        for (n, rows) in results {
            let mid = |f: fn(&Sample) -> f64| median(rows.iter().map(f).collect());
            print!("{name:16} {n} CPU(s): {:.3}s", mid(|r| r.wall));
            if !nix {
                print!(
                    " {:.2} CPU {:.0} MiB peak RSS",
                    mid(|r| r.cores),
                    mid(|r| r.rss)
                )
            }
            if sample {
                print!(
                    " {} peak threads sampled",
                    rows.iter().map(|r| r.peak).max().unwrap()
                )
            }
            println!()
        }
        expected.unwrap()
    };
    let tmp = tempdir().unwrap();
    let dir = tmp.path();
    fixtures(dir);
    bench("modules", dir, &["types", "main.nk"]);
    for name in ["independent", "both", "collect"] {
        bench(name, dir, &["eval", &format!("{name}.nk")]);
    }
    if let Some(dir) = collection {
        let dir = Path::new(&dir);
        bench("package check", dir, &["package", "check"]);
        bench(
            "diff",
            dir,
            &[
                "diff",
                "main.nk",
                "examples/client/tuned.nk",
                "--inputs",
                "naktam.lock",
                "--json",
            ],
        );
        for k in ["check", "graph"] {
            bench(k, dir, &[k, "main.nk"]);
        }
        if rebuild {
            cmd!(&cli, "add", "main.nk").current_dir(dir).checked();
            let ids: Value =
                serde_json::from_slice(&bench("add", dir, &["add", "main.nk"])).unwrap();
            bench(
                "gnum4 rebuild",
                dir,
                &[
                    "build",
                    "--offline",
                    "--no-link",
                    "--rebuild",
                    "--max-jobs",
                    "1",
                    &format!("{}^out", s(&ids["gnum4"])),
                ],
            );
        }
    }
}
