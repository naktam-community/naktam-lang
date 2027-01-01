//! Binary and JSON assertions shared by the store-facing suites.
use super::*;
use std::ffi::CString;

pub fn pins(path: impl AsRef<Path>) -> BTreeMap<String, String> {
    read(path)
        .lines()
        .filter_map(|l| l.split_once('='))
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
}

pub fn edges(inputs: &Value) -> BTreeMap<&str, BTreeSet<&str>> {
    obj(&inputs["drvs"])
        .iter()
        .map(|(k, d)| (k.as_str(), strings(&d["outputs"]).into_iter().collect()))
        .collect()
}

// These local fixtures export only int fn(void) C functions. Keep the handle
// alive until all calls have returned and unload before the next variant.
pub fn symbols(path: &Path, expected: &[(&str, Option<i32>)]) {
    let file = CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
    unsafe {
        let handle = libc::dlopen(file.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL);
        assert!(!handle.is_null(), "dlopen: {}", path.display());
        for (name, value) in expected {
            let sym = CString::new(*name).unwrap();
            let p = libc::dlsym(handle, sym.as_ptr());
            let got = (!p.is_null()).then(|| {
                std::mem::transmute::<*mut libc::c_void, unsafe extern "C" fn() -> i32>(p)()
            });
            assert_eq!(got, *value, "{name}: {}", path.display())
        }
        assert_eq!(libc::dlclose(handle), 0);
    }
}

pub fn check(args: &[String]) {
    let input = || serde_json::from_reader::<_, Value>(std::io::stdin()).unwrap();
    let paths = &args[1..];
    match args[0].as_str() {
        "get" => {
            let data = input();
            let mut v = &data;
            for k in paths {
                v = &v[k]
            }
            println!("{}", s(v))
        }
        "phase" => {
            let graph = input();
            Command::new("bash")
                .args(arr(&graph["nodes"][0]["args"]).iter().map(|arg| {
                    arr(arg)
                        .iter()
                        .map(|p| s(&p["Literal"]))
                        .collect::<String>()
                }))
                .pass()
        }
        "pair" => {
            let pins = pins("pair.lock");
            let whole = &pins["whole"];
            assert!(whole.starts_with("drv:") && whole.ends_with(".drv"));
            assert_eq!(
                json!(pins),
                json!({
                    "source": format!("store:{}", paths[0]), "whole": whole,
                    "runtime": format!("{whole}^out"), "headers": format!("{whole}^dev"),
                    "aliasOut": format!("{whole}^out"), "aliasDev": format!("{whole}^dev"),
                })
            );
            let g = load("pair-graph.json");
            assert_eq!(g["nodes"], json!([]));
            assert_eq!(obj(&g["inputs"]).len(), 4)
        }
        "record" => {
            let [sh, src, split] = std::array::from_fn(|i| base(&paths[i]));
            let record = load("record.json");
            let inputs = &obj(&record["derivations"]).values().next().unwrap()["inputs"];
            assert_eq!(
                strings(&inputs["srcs"])
                    .into_iter()
                    .collect::<BTreeSet<_>>(),
                BTreeSet::from([sh, src])
            );
            assert_eq!(
                edges(inputs),
                BTreeMap::from([
                    (sh, BTreeSet::from(["out"])),
                    (split, BTreeSet::from(["dev"]))
                ])
            )
        }
        "dependencies" => {
            let [sh, src, lib] = std::array::from_fn(|i| &paths[i]);
            let mut exports = pins("dependencies.lock");
            assert_eq!(exports.remove("forwarded").unwrap(), format!("drv:{lib}"));
            assert_eq!(
                exports.remove("selected").unwrap(),
                format!("drv:{lib}^out")
            );
            assert_eq!(exports.len(), 7);
            for k in [
                "full", "renamed", "noDev", "fewer", "noSource", "noTool", "edited",
            ] {
                let drv = exports[k].strip_prefix("drv:").unwrap();
                let d = &cmd!("nix", "derivation", "show", drv).json()["derivations"][base(drv)];
                let inputs = &d["inputs"];
                let mut outputs = BTreeSet::from(["out"]);
                if !matches!(k, "noDev" | "edited") {
                    outputs.insert("dev");
                }
                let mut expected = BTreeMap::from([(base(lib), outputs)]);
                if k != "noTool" {
                    expected.insert(base(sh), BTreeSet::from(["out"]));
                }
                assert_eq!(edges(inputs), expected, "{k}");
                let sources = if matches!(k, "noSource" | "edited") {
                    vec![]
                } else {
                    vec![base(src)]
                };
                assert_eq!(strings(&inputs["srcs"]), sources);
                if k != "edited" {
                    let a = strings(&d["args"]);
                    assert_eq!(a[0], a[1]);
                    assert_eq!(*a.last().unwrap(), src)
                }
            }
        }
        "frame" => {
            let frame = |bytes: &[u8]| {
                bytes
                    .iter()
                    .flat_map(|&b| [b, 1])
                    .chain([0])
                    .collect::<Vec<_>>()
            };
            assert_eq!(
                fs::read(&paths[1]).unwrap(),
                [frame(b"NK\x01\x01"), frame(&fs::read(&paths[0]).unwrap())].concat()
            )
        }
        "products" => {
            let p = load("products.json");
            assert_eq!(
                s(&p["runtime"]).strip_suffix("^out").unwrap(),
                s(&p["header"]).strip_suffix("^dev").unwrap()
            )
        }
        "symbols" => symbols(
            Path::new(&paths[0]),
            &[("local", Some(17)), ("module_A", Some(65))],
        ),
        cmd => panic!("unknown fixture {cmd}"),
    }
}
