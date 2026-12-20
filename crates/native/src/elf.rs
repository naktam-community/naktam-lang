//! A position-independent, freestanding Linux executable. All references
//! are relative to RIP, the entry stack or allocated memory. No relocations,
//! interpreter, library dependencies, section names or build timestamps.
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
