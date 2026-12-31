//! Concrete interchange values never enter a program. Only symbolic field
//! kinds and named selections are supplied to elaboration and kernel replay.
use std::collections::BTreeMap;

pub fn valid_key(key: &str) -> bool {
    !key.is_empty() && !key.starts_with('-') && !key.contains(['=', '\r', '\n', '\0'])
}

/// Static selection and staged publication must report the same available names.
pub fn missing_output<T>(outputs: &BTreeMap<String, T>, name: &str) -> String {
    if outputs.is_empty() {
        return "empty package collection".into();
    }
    let names = outputs
        .keys()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .join(", ");
    format!("unknown output `{name}`; choose --output from: {names}")
}

pub fn store_name(path: &str) -> Option<&str> {
    path.strip_prefix("/nix/store/").filter(|s| {
        !s.is_empty()
            && !s.starts_with('.')
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"+-._?=".contains(&c))
    })
}

/// A concrete store object, as opposed to a symbolic checking placeholder.
pub fn concrete_name(path: &str) -> Option<&str> {
    let base = store_name(path)?;
    let (hash, name) = base.split_once('-')?;
    (hash.len() == 32
        && !name.is_empty()
        && hash
            .bytes()
            .all(|c| b"0123456789abcdfghijklmnpqrsvwxyz".contains(&c)))
    .then_some(base)
}

pub fn output_name(name: &str) -> bool {
    !name.is_empty()
        && name != "drvPath"
        && name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"+-._".contains(&c))
}

/// Concrete interchange identities. A selected output is still a producer
/// dependency even if its artifact already exists in the local store.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Object {
    Drv(String),
    Store(String),
    Output { drv: String, name: String },
}
pub type Objects = BTreeMap<String, Object>;

/// An input not in this map is a derivation. Preserve the original ordered
/// keys separately for indexed `Packages` membership and replay.
pub type Stores = BTreeMap<String, StoreInput>;
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum StoreInput {
    Direct,
    Selected(String),
}
impl Object {
    pub fn store_input(&self) -> Option<StoreInput> {
        match self {
            Self::Drv(_) => None,
            Self::Store(_) => Some(StoreInput::Direct),
            Self::Output { name, .. } => Some(StoreInput::Selected(name.clone())),
        }
    }
}

pub fn field_type(stores: &Stores, key: &str) -> &'static str {
    if stores.contains_key(key) {
        "Store"
    } else {
        "Drv"
    }
}

// Canonical SRI: 32 bytes, so the final base64 digit has two zero pad bits.
pub fn valid_sha256(hash: &str) -> bool {
    let Some(payload) = hash.strip_prefix("sha256-") else {
        return false;
    };
    let bytes = payload.as_bytes();
    bytes.len() == 44
        && bytes[43] == b'='
        && b"AEIMQUYcgkosw048".contains(&bytes[42])
        && bytes[..42]
            .iter()
            .all(|b| b.is_ascii_alphanumeric() || b"+/".contains(b))
}

pub fn derivation_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 211
        && !name.starts_with('.')
        && !name.ends_with(".drv")
        && name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"+-._?=".contains(&c))
}
pub fn derivation_output(name: &str) -> bool {
    output_name(name)
        && !matches!(name, "name" | "system" | "builder" | "args" | "outputs")
        && !name.starts_with("__")
}

/// Root and (possibly empty) chain of derivation-producing output selectors.
/// The terminal Store selection is carried separately in Object::Output.
pub fn deriving_path(path: &str) -> Option<&str> {
    let mut pieces = path.split('^');
    let root = pieces.next()?;
    (store_name(root)?.ends_with(".drv") && pieces.all(output_name)).then_some(root)
}

// Shared with the standalone RPC builder. `drv` is an already validated
// store basename followed by zero or more generating output selections.
fn nix32(bytes: &[u8]) -> String {
    const ALPHABET: &[u8] = b"0123456789abcdfghijklmnpqrsvwxyz";
    (0..(bytes.len() * 8).div_ceil(5))
        .rev()
        .map(|n| {
            let i = n * 5 / 8;
            let word = u16::from_le_bytes([bytes[i], bytes.get(i + 1).copied().unwrap_or(0)]);
            ALPHABET[((word >> (n * 5 % 8)) & 31) as usize] as char
        })
        .collect()
}

pub fn placeholder(drv: &str, name: &str, hash_bytes: impl Fn(String) -> [u8; 32]) -> String {
    let mut parts = drv.split('^');
    let (hash, basename) = parts.next().unwrap().split_once('-').unwrap();
    let stem = basename.strip_suffix(".drv").unwrap();
    let mut chain = parts.chain([name]);
    let first = chain.next().unwrap();
    let output = if first == "out" {
        stem.to_string()
    } else {
        format!("{stem}-{first}")
    };
    let mut digest = hash_bytes(format!("nix-upstream-output:{hash}:{output}"));
    for next in chain {
        let mut compressed = [0; 20];
        for (i, b) in digest.iter().enumerate() {
            compressed[i % 20] ^= b;
        }
        digest = hash_bytes(format!("nix-computed-output:{}:{next}", nix32(&compressed)));
    }
    format!("/{}", nix32(&digest))
}
