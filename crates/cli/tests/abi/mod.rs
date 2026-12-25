//! White-box fixtures for the replay ABI, not a source-level entry mode.
//! KnownMap has no public constructor. Model the linker's private binder to
//! exercise map probes, patches, and noncanonical input orders under replay.
use naktam_core::{ExprKind::*, ItemKind, Mode, Program};
use naktam_syntax::{BindingKind, BlockBinding, LambdaBinder};

pub fn fixture(src: &str, keys: Vec<String>) -> anyhow::Result<Program> {
    let mut program = naktam_db::compile(src.into(), vec![])?;
    program.keys = keys;
    for item in &mut program.items {
        if let ItemKind::Def(name, body) = &mut item.kind
            && name == "main"
        {
            let alias = BlockBinding {
                name: "p".into(),
                kind: BindingKind::Value,
                value: Var("#inputs".into()).into(),
                annotation: None,
                name_span: 0..0,
                operator_span: 0..0,
                span: 0..0,
            };
            *body = Lambda(
                Mode::Explicit,
                LambdaBinder::Name("#inputs".into()),
                None,
                Box::new(Block(vec![alias], Box::new(body.clone())).into()),
            )
            .into();
        }
    }
    Ok(program)
}

pub fn verify_map(src: &str, keys: Vec<String>) -> anyhow::Result<naktam_verify::Verified> {
    naktam_verify::verify(fixture(src, keys)?)
}
