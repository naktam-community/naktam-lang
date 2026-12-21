//! Linux x86-64 images. Word programs need only a start stub. Continuations
//! additionally carry the reusable, self-relocating static PIE runtime.
pub const ENTRY: usize = 64 + 2 * 56;

pub fn executable(body: Vec<u8>) -> Vec<u8> {
    let len = ENTRY as u64 + body.len() as u64;
    let mut elf = Vec::with_capacity(len as usize);
    elf.extend(b"\x7fELF\x02\x01\x01\x00\x00\x00\x00\x00\x00\x00\x00\x00");
    elf.extend(3u16.to_le_bytes()); // ET_DYN
    elf.extend(62u16.to_le_bytes()); // EM_X86_64
    elf.extend(1u32.to_le_bytes());
    elf.extend((ENTRY as u64).to_le_bytes());
    elf.extend(64u64.to_le_bytes());
    elf.extend([0; 12]);
    for word in [64u16, 56, 2, 0, 0, 0] {
        elf.extend(word.to_le_bytes());
    }
    // PT_LOAD (read/execute) and PT_GNU_STACK (read/write, never executable).
    for (kind, flags, size, align) in [(1u32, 5u32, len, 4096u64), (0x6474e551, 6, 0, 16)] {
        elf.extend(kind.to_le_bytes());
        elf.extend(flags.to_le_bytes());
        for value in [0, 0, 0, size, size, align] {
            elf.extend(value.to_le_bytes());
        }
    }
    assert_eq!(elf.len(), ENTRY);
    elf.extend(body);
    elf
}

/// The static PIE has two reserved, page-aligned one-byte PT_LOADs. Keep
/// startup, TLS, RELRO and writable data intact. Only replace those loads.
pub(super) fn link_runtime(runtime: &[u8], code: &[u8], data: &[u8]) -> anyhow::Result<Vec<u8>> {
    use anyhow::ensure;
    let mut elf = runtime.to_vec();
    ensure!(
        elf.len() >= 64 && elf.starts_with(b"\x7fELF\x02\x01") && elf[16..20] == [3, 0, 62, 0],
        "expected static Linux x86-64 PIE"
    );
    let word =
        |offset| u64::from_le_bytes(runtime[offset..offset + 8].try_into().unwrap()) as usize;
    let start = word(32);
    let count = u16::from_le_bytes([elf[56], elf[57]]) as usize;
    ensure!(
        elf[54..56] == [56, 0] && start <= elf.len() && count * 56 <= elf.len() - start,
        "invalid runtime header table"
    );
    let mut found = 0;
    for i in 0..count {
        let p = start + 56 * i;
        let kind = word(p) as u32;
        ensure!(kind != 3, "runtime must not use an interpreter");
        if kind == 2 {
            let offset = word(p + 8);
            let size = word(p + 32);
            ensure!(
                offset <= elf.len() && size <= elf.len() - offset && size % 16 == 0,
                "invalid dynamic segment"
            );
            for record in (offset..offset + size).step_by(16) {
                ensure!(
                    word(record) != 1,
                    "runtime must not depend on shared libraries"
                );
            }
        }
        if kind != 1 {
            continue;
        }
        let flags = word(p) >> 32;
        ensure!(flags & 3 != 3, "writable executable runtime load");
        let (payload, permissions) = match word(p + 16) {
            0x1000000 => {
                ensure!(code.len() <= 0xf000000, "oversized continuation");
                (code, 5)
            }
            0x10000000 => (data, 4),
            _ => continue,
        };
        ensure!(
            flags == permissions && word(p + 32) == 1 && word(p + 40) == 1,
            "invalid runtime placeholder"
        );
        let alignment = word(p + 48).max(4096);
        ensure!(alignment.is_power_of_two(), "invalid runtime alignment");
        let offset = elf.len().next_multiple_of(alignment);
        elf.resize(offset, 0);
        elf.extend(payload);
        for (field, n) in [(8, offset), (32, payload.len()), (40, payload.len())] {
            elf[p + field..p + field + 8].copy_from_slice(&(n as u64).to_le_bytes());
        }
        found += 1;
    }
    ensure!(found == 2, "missing continuation segments");
    // Drop the obsolete section table, retaining only the loader's view.
    elf[40..48].fill(0);
    elf[58..64].fill(0);
    Ok(elf)
}
