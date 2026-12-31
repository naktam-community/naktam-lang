//! Cache bytes are untrusted. An independently stored local producer pin is
//! needed even for a well-typed proposal: replay cannot check source identity.
use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

pub(super) struct Store {
    objects: PathBuf,
    receipts: PathBuf,
    pub compiler: [u8; 32],
}

#[cfg(unix)]
fn directory(root: &Path) -> Result<PathBuf> {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};
    ensure!(root.is_absolute(), "expected an absolute user directory");
    let dir = root.join("naktam-proposals-v1");
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&dir)?;
    let meta = dir.symlink_metadata()?;
    ensure!(
        meta.is_dir()
            && meta.uid() == rustix::process::geteuid().as_raw()
            && meta.mode() & 0o077 == 0,
        "expected a private, owned directory: {}",
        dir.display()
    );
    Ok(dir)
}

#[cfg(unix)]
fn read(path: &Path, limit: usize) -> Option<Vec<u8>> {
    use rustix::fs::OFlags;
    use std::os::unix::fs::OpenOptionsExt;
    let flags = OFlags::NOFOLLOW | OFlags::NONBLOCK;
    let file = fs::OpenOptions::new()
        .read(true)
        .custom_flags(flags.bits() as i32)
        .open(path)
        .ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.len() > limit as u64 {
        return None;
    }
    let mut data = Vec::new();
    file.take(limit as u64 + 1).read_to_end(&mut data).ok()?;
    (data.len() <= limit).then_some(data)
}

#[cfg(not(unix))]
fn read(_: &Path, _: usize) -> Option<Vec<u8>> {
    None
}

fn publish(path: &Path, data: &[u8]) -> Result<()> {
    let mut f = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
    f.write_all(data)?;
    f.persist(path)?;
    Ok(())
}

fn pin(key: &str, data: &[u8]) -> [u8; 32] {
    Sha256::new()
        .chain_update(key)
        .chain_update(data)
        .finalize()
        .into()
}

impl Store {
    #[cfg(not(unix))]
    pub fn open() -> Result<Self> {
        anyhow::bail!("private proposal storage needs Unix")
    }

    #[cfg(unix)]
    pub fn open() -> Result<Self> {
        let root = |key: &str, fallback: &str| -> Result<PathBuf> {
            if let Some(dir) = std::env::var_os(key).filter(|v| !v.is_empty()) {
                return Ok(dir.into());
            }
            Ok(std::env::home_dir()
                .context("no home directory for check cache")?
                .join(fallback))
        };
        let objects = directory(&root("XDG_CACHE_HOME", ".cache")?)?;
        let receipts = directory(&root("XDG_STATE_HOME", ".local/state")?)?;
        ensure!(
            objects.canonicalize()? != receipts.canonicalize()?,
            "cache and producer state must be separate"
        );
        #[cfg(target_os = "linux")]
        let mut exe = fs::File::open("/proc/self/exe")?;
        #[cfg(not(target_os = "linux"))]
        let mut exe = fs::File::open(std::env::current_exe()?)?;
        let mut hash = Sha256::new();
        std::io::copy(&mut exe, &mut hash)?;
        Ok(Self {
            objects,
            receipts,
            compiler: hash.finalize().into(),
        })
    }

    pub fn load(&self, key: &str) -> Option<Vec<u8>> {
        let receipt = read(&self.receipts.join(key), 32)?;
        let data = read(&self.objects.join(key), super::codec::MAX_BYTES)?;
        (receipt == pin(key, &data)).then_some(data)
    }

    pub fn save(&self, key: &str, data: &[u8]) -> Result<()> {
        // Each rename is atomic. Concurrent writers or a crash between renames
        // can cause a miss, never a match for bytes we didn't publish.
        publish(&self.objects.join(key), data)?;
        publish(&self.receipts.join(key), &pin(key, data))
    }
}
