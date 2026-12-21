//! Classification of the assumed interface. The declarations supply the
//! types and argument modes; this table grants execution, not typing rules.
use super::*;
use anyhow::ensure;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum HostOp {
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
            Self::Chunks | Self::Render | Self::Concat => 1,
            Self::Compile | Self::Output | Self::HasPrefix | Self::Replace => 2,
            Self::Transfer => 4,
            Self::Probe => 5,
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
