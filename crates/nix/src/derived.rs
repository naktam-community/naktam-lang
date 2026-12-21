//! JSON v4 derived paths and downstream placeholders. A generated .drv has
//! no inspectable record at registration. Keep its chain all the way to Nix.
use super::*;
use sha2::{Digest, Sha256};

pub(super) fn placeholder(drv: &str, name: &str) -> String {
    naktam_core::objects::placeholder(drv, name, |text| Sha256::digest(text).into())
}

pub(super) fn dependencies(requirements: BTreeMap<&str, BTreeSet<String>>) -> Value {
    let mut map = json!({});
    for (path, names) in requirements {
        let mut level = &mut map;
        let mut segments = path.split('^').peekable();
        while let Some(segment) = segments.next() {
            if level[segment].is_null() {
                level[segment] = json!({"outputs":[],"dynamicOutputs":{}});
            }
            level = &mut level[segment];
            if segments.peek().is_none() {
                level["outputs"] = json!(names);
            }
            level = &mut level["dynamicOutputs"];
        }
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn combines_named_edges_at_every_depth() {
        let deps = dependencies(BTreeMap::from([
            ("root.drv", BTreeSet::from(["headers".into()])),
            ("root.drv^out", BTreeSet::from(["a".into(), "b".into()])),
            ("root.drv^out^second", BTreeSet::from(["dev".into()])),
            ("root.drv^other", BTreeSet::from(["out".into()])),
        ]));
        let root = &deps["root.drv"];
        assert_eq!(root["outputs"], json!(["headers"]));
        let dynamic = &root["dynamicOutputs"];
        assert_eq!(dynamic["out"]["outputs"], json!(["a", "b"]));
        assert_eq!(
            dynamic["out"]["dynamicOutputs"]["second"]["outputs"],
            json!(["dev"])
        );
        assert_eq!(dynamic["other"]["outputs"], json!(["out"]));
    }
}
