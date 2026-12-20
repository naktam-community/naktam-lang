//! Concrete interchange values never enter a program. Only symbolic field
//! kinds and named selections are supplied to elaboration and kernel replay.
use std::collections::BTreeMap;

pub fn store_name(path: &str) -> Option<&str> {
    path.strip_prefix("/nix/store/").filter(|s| {
        !s.is_empty()
            && !s.starts_with('.')
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"+-._?=".contains(&c))
    })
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
#[derive(Clone, Debug, PartialEq, Eq)]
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
