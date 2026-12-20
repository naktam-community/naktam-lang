//! Embedded source, not a table of trusted types. The normal linker resolves
//! each imported module once and passes its declarations to both checkers.
pub struct StandardModule {
    pub name: &'static str,
    pub uri: &'static str,
    pub source: &'static str,
}

macro_rules! modules {
    ($($name:literal),+ $(,)?) => {
        pub const STANDARD_LIBRARY: &[StandardModule] = &[
            $(StandardModule {
                name: concat!("Std.", $name),
                uri: concat!("naktam-std:///Std/", $name, ".nk"),
                source: include_str!(concat!("../../../Std/", $name, ".nk")),
            }),+,
            // The runner is an ordinary source input, not a trusted builtin.
            // Keep the C++ directly compilable and ship it in offline CLIs.
            StandardModule {
                name: "Std.RunnerSource",
                uri: "naktam-std:///Std/RunnerSource.nk",
                source: concat!("{ source = \"\"\"\n", include_str!("../../../Std/runner.cc"), "\n\"\"\" }\n"),
            },
        ];
    };
}

modules!(
    "Action",
    "Archive",
    "Bool",
    "Build",
    "C",
    "Equality",
    "File",
    "Library",
    "List",
    "Nat",
    "Option",
    "Path",
    "Platform",
    "Process",
    "Record",
    "Task",
    "Toolchain",
    "Vec"
);

pub fn standard_module(name: &str) -> Option<&'static StandardModule> {
    STANDARD_LIBRARY.iter().find(|m| m.name == name)
}
