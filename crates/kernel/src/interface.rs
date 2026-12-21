//! Classification of the assumed interface. The declarations supply the
//! types and argument modes; this table grants execution, not typing rules.
use super::*;
use anyhow::ensure;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum HostOp {
    Pure,
    Bind,
    ReadText,
    ReadBytes,
    PersistBytes,
    Utf8Bytes,
    DecodeUtf8,
    PersistText,
    FailBuild,
    Independent,
    Workspace,
    PublishImage,
    Compile,
    Chunks,
    Output,
    Render,
    Node,
    HasPrefix,
    Concat,
    Probe,
    Transfer,
    Replace,
}

impl HostOp {
    // The executable ABI consumes this many values, not this many binders.
    pub fn operands(self) -> usize {
        match self {
            Self::Pure
            | Self::PersistText
            | Self::ReadBytes
            | Self::PersistBytes
            | Self::Utf8Bytes
            | Self::DecodeUtf8
            | Self::ReadText
            | Self::FailBuild
            | Self::Chunks
            | Self::Render
            | Self::Concat => 1,
            Self::Bind
            | Self::Independent
            | Self::Compile
            | Self::Output
            | Self::HasPrefix
            | Self::Replace => 2,
            Self::PublishImage => 3,
            Self::Transfer => 4,
            Self::Probe => 5,
            Self::Workspace => 6,
            Self::Node => 7,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Primitive {
    Carrier,
    Keys,
    Write,
    Run(HostOp),
}

use Primitive::*;
const INTERFACE: &[(&str, Primitive)] = &[
    ("Build", Carrier),
    ("pure", Run(HostOp::Pure)),
    ("bind", Run(HostOp::Bind)),
    ("persistText", Run(HostOp::PersistText)),
    ("readBytes", Run(HostOp::ReadBytes)),
    ("persistBytes", Run(HostOp::PersistBytes)),
    ("utf8Bytes", Run(HostOp::Utf8Bytes)),
    ("decodeUtf8", Run(HostOp::DecodeUtf8)),
    ("readText", Run(HostOp::ReadText)),
    ("failBuild", Run(HostOp::FailBuild)),
    ("independent", Run(HostOp::Independent)),
    ("#nix.workspace", Run(HostOp::Workspace)),
    ("Text", Carrier),
    ("#cmp.concat", Run(HostOp::Concat)),
    ("#cmp.hasPrefix", Run(HostOp::HasPrefix)),
    ("Schema", Carrier),
    ("Record", Carrier),
    ("#row.schemaKeys", Keys),
    ("#row.write", Write),
    ("#row.transfer", Run(HostOp::Transfer)),
    ("KnownMap", Carrier),
    ("#map.probe", Run(HostOp::Probe)),
    ("#map.replace", Run(HostOp::Replace)),
    ("Drv", Carrier),
    ("#nix.node", Run(HostOp::Node)),
    ("Store", Carrier),
    ("output", Run(HostOp::Output)),
    ("#nix.render", Run(HostOp::Render)),
    ("#nix.publishImage", Run(HostOp::PublishImage)),
    ("NativeImage", Carrier),
    ("linuxX86_64", Run(HostOp::Compile)),
    ("imageChunks", Run(HostOp::Chunks)),
];

pub fn primitive(name: &str) -> Option<Primitive> {
    INTERFACE
        .iter()
        .find_map(|(n, op)| (*n == name).then_some(*op))
}

pub fn validate(layouts: &BTreeMap<String, Vec<bool>>) -> anyhow::Result<()> {
    let mut names = BTreeSet::new();
    let mut calls = BTreeSet::new();
    for &(name, kind) in INTERFACE {
        ensure!(names.insert(name), "duplicate primitive `{name}`");
        let Some(slots) = layouts.get(name) else {
            anyhow::bail!("missing primitive `{name}`")
        };
        if let Run(op) = kind {
            ensure!(calls.insert(op), "duplicate binding for {op:?}");
            ensure!(
                slots.iter().filter(|&&slot| slot).count() == op.operands(),
                "wrong host operand count for `{name}`"
            );
        }
    }
    ensure!(layouts.len() == names.len(), "unclassified primitive");
    Ok(())
}

impl Executable {
    pub fn host_bindings(&self) -> impl Iterator<Item = (&'static str, HostOp, &[bool])> {
        INTERFACE.iter().filter_map(|&(name, kind)| match kind {
            Run(op) => Some((name, op, self.host_layouts.get(name)?.as_slice())),
            _ => None,
        })
    }
}
