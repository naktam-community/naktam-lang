use serde_json::json;
use std::ffi::{CStr, CString, c_char};
/// # Safety
/// Both arguments must remain valid NUL-terminated strings for the duration of the call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn naktam_compile(src: *const c_char, keys: *const c_char) -> *mut c_char {
    let result = std::panic::catch_unwind(|| -> anyhow::Result<_> {
        let text = unsafe { CStr::from_ptr(src) }.to_str()?;
        let spec: serde_json::Value =
            serde_json::from_slice(unsafe { CStr::from_ptr(keys) }.to_bytes())?;
        let keys = serde_json::from_value(spec.get("inputs").unwrap_or(&spec).clone())?;
        let mut db = naktam_db::Database::default();
        let ws = naktam_db::Workspace::new(&db, Default::default());
        let root = ws.put(&mut db, "<naktam>".into(), text.into(), keys);
        if let Some(files) = spec["modules"].as_object() {
            for (name, body) in files {
                ws.put(
                    &mut db,
                    format!("{name}.nk"),
                    serde_json::from_value(body.clone())?,
                    vec![],
                );
            }
        }
        let v = naktam_db::link(&db, ws, root).verify()?;
        Ok(serde_json::to_value(naktam_nix::lower(&v)?)?)
    });
    let response = match result {
        Ok(Ok(v)) => v,
        Ok(Err(e)) => json!({"error":format!("{e:#}")}),
        Err(_) => json!({"error":"compiler panic"}),
    };
    CString::new(response.to_string()).unwrap().into_raw()
}
/// # Safety
/// Pass only an outstanding pointer returned by `naktam_compile`, exactly once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn naktam_free(p: *mut c_char) {
    drop(unsafe { CString::from_raw(p) })
}
