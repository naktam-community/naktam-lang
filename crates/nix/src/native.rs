use super::*;
use std::env;

pub(super) fn client() -> Result<String> {
    let path = env::var_os("NAKTAM_RPC_CLIENT")
        .map(std::path::PathBuf::from)
        .or_else(|| {
            env::split_paths(&env::var_os("PATH")?).find_map(|p| p.join("nix").canonicalize().ok())
        })
        .context("deferred Build requires a Nix builder RPC client")?;
    let path = path.to_str().context("non-UTF-8 Nix client path")?;
    ensure!(
        path.strip_suffix("/bin/nix")
            .and_then(concrete_name)
            .is_some(),
        "deferred Build requires NAKTAM_RPC_CLIENT=/nix/store/…/bin/nix"
    );
    Ok(path.into())
}
