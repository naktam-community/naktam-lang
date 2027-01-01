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
