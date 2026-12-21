//! Private, disposable compiler outputs, not Nix registration hints. As with
//! a local Cargo target directory, the user owning the cache must be trusted.
use super::Function;
use anyhow::Result;
use rustix::{fs::OFlags, process::geteuid};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{Read, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    sync::OnceLock,
};

const MAX_IMAGE: u64 = 16 * 1024 * 1024;

// Fingerprint the lowering, ABI, linker, compiler options and pinned backend
// dependencies. Changing Std.Machine or a recipe only matters if the decoded
// IR changes. Map order is canonical; instruction and parameter order matter.
fn key(functions: &BTreeMap<&str, &Function>, arity: u32) -> Option<[u8; 32]> {
    static BACKEND: OnceLock<Sha256> = OnceLock::new();
    let mut hash = BACKEND
        .get_or_init(|| {
            let mut h = Sha256::new();
            h.update(b"naktam-image-v1:x86_64-unknown-linux-gnu");
            for source in [
                include_str!("lib.rs"),
                include_str!("lower.rs"),
                include_str!("x86_64.rs"),
                include_str!("elf.rs"),
                include_str!("../Cargo.toml"),
                include_str!("../../../Cargo.lock"),
            ] {
                h.update((source.len() as u64).to_le_bytes());
                h.update(source.as_bytes());
            }
            h
        })
        .clone();
    hash.update(arity.to_le_bytes());
    serde_json::to_writer(&mut hash, functions).ok()?;
    Some(hash.finalize().into())
}

pub(super) struct Entry {
    path: PathBuf,
    key: [u8; 32],
}

impl Entry {
    pub(super) fn open(functions: &BTreeMap<&str, &Function>, arity: u32) -> Option<Self> {
        if env::var_os("NAKTAM_IMAGE_CACHE").is_some_and(|v| v == "0") {
            return None;
        }
        let base = env::var_os("XDG_CACHE_HOME")
            .map(PathBuf::from)
            .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))?;
        Self::at(&base, key(functions, arity)?)
    }

    pub(super) fn at(base: &Path, key: [u8; 32]) -> Option<Self> {
        if !base.is_absolute() {
            return None;
        }
        let root = base.join("naktam");
        let dir = root.join("images");
        for (path, forbidden) in [(&root, 0o022), (&dir, 0o077)] {
            fs::DirBuilder::new()
                .recursive(true)
                .mode(0o700)
                .create(path)
                .ok()?;
            let meta = path.symlink_metadata().ok()?;
            if !meta.is_dir() || meta.uid() != geteuid().as_raw() || meta.mode() & forbidden != 0 {
                return None;
            }
        }
        let name: String = key.iter().map(|b| format!("{b:02x}")).collect();
        Some(Self {
            path: dir.join(name),
            key,
        })
    }

    // Binding the checksum to the key also rejects well-formed entries
    // accidentally moved under another program's name.
    fn checksum(&self, image: &[u8]) -> [u8; 32] {
        Sha256::new()
            .chain_update(self.key)
            .chain_update(image)
            .finalize()
            .into()
    }

    fn read(&self) -> Option<Vec<u8>> {
        let mut file = fs::OpenOptions::new()
            .read(true)
            .custom_flags((OFlags::NOFOLLOW | OFlags::NONBLOCK).bits() as i32)
            .open(&self.path)
            .ok()?;
        let meta = file.metadata().ok()?;
        if !meta.is_file()
            || meta.uid() != geteuid().as_raw()
            || meta.mode() & 0o077 != 0
            || meta.len() > MAX_IMAGE + 32
        {
            return None;
        }
        let mut expected = [0; 32];
        file.read_exact(&mut expected).ok()?;
        let mut image = Vec::new();
        file.take(MAX_IMAGE + 1).read_to_end(&mut image).ok()?;
        (image.len() as u64 <= MAX_IMAGE
            && image.starts_with(b"\x7fELF\x02\x01")
            && self.checksum(&image) == expected)
            .then_some(image)
    }

    fn save(&self, image: &[u8]) -> Option<()> {
        if image.len() as u64 > MAX_IMAGE {
            return None;
        }
        let mut tmp = tempfile::NamedTempFile::new_in(self.path.parent()?).ok()?;
        tmp.write_all(&self.checksum(image)).ok()?;
        tmp.write_all(image).ok()?;
        tmp.persist(&self.path).ok()?;
        Some(())
    }

    pub(super) fn get_or_compile(&self, emit: impl FnOnce() -> Result<Vec<u8>>) -> Result<Vec<u8>> {
        if let Some(image) = self.read() {
            return Ok(image);
        }
        let image = emit()?;
        self.save(&image);
        Ok(image)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Op, checked, compile, compile_cached};
    use std::os::unix::fs::{PermissionsExt, symlink};

    fn entry(value: u64) -> Function {
        Function {
            name: "main".into(),
            params: vec![],
            body: vec![Op::Const(value), Op::Return],
        }
    }

    #[test]
    fn keys_cover_the_decoded_program_and_argument_layout() {
        let digest = |program: &[Function], n| key(&checked(program, 0).unwrap(), n).unwrap();
        let first = digest(&[entry(1)], 0);
        assert_ne!(first, digest(&[entry(2)], 0));
        assert_ne!(first, digest(&[entry(1)], 1));
        let mut program = [entry(1), entry(2)];
        program[1].name = "helper".into();
        let both = digest(&program, 0);
        assert_ne!(first, both);
        program.reverse();
        assert_eq!(both, digest(&program, 0));
        program[0].body = vec![Op::Data("literal".into()), Op::Return];
        assert_ne!(both, digest(&program, 0));
        assert!(compile_cached(&[entry(1), entry(2)], 0).is_err());
    }

    #[test]
    fn hit_skips_emission_and_bad_entries_are_disposable() {
        let tmp = tempfile::tempdir().unwrap();
        let a = Entry::at(tmp.path(), [1; 32]).unwrap();
        let b = Entry::at(tmp.path(), [2; 32]).unwrap();
        let emit = || compile(&[entry(1)], 0);
        let image = a.get_or_compile(emit).unwrap();
        assert_eq!(image, a.get_or_compile(|| panic!("cache miss")).unwrap());
        fs::copy(&a.path, &b.path).unwrap();
        assert!(b.read().is_none());
        let mut corrupt = fs::read(&a.path).unwrap();
        *corrupt.last_mut().unwrap() ^= 1;
        for bytes in [corrupt, b"truncated".to_vec()] {
            fs::write(&a.path, bytes).unwrap();
            assert!(a.read().is_none());
            assert_eq!(a.get_or_compile(emit).unwrap(), image);
            assert_eq!(a.read().unwrap(), image);
        }
        fs::File::create(&a.path)
            .unwrap()
            .set_len(MAX_IMAGE + 33)
            .unwrap();
        assert!(a.read().is_none());
        fs::remove_file(&a.path).unwrap();
        symlink(&b.path, &a.path).unwrap();
        assert!(a.read().is_none());
        assert_eq!(a.get_or_compile(emit).unwrap(), image);
        assert!(a.path.symlink_metadata().unwrap().is_file());
        fs::set_permissions(a.path.parent().unwrap(), fs::Permissions::from_mode(0o777)).unwrap();
        assert!(Entry::at(tmp.path(), [1; 32]).is_none());
        assert!(Entry::at(Path::new("relative"), [1; 32]).is_none());
    }
}
