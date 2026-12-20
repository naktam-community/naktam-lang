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
            // Ordinary source data for the bootstrap, not trusted builtins.
            StandardModule {
                name: "Std.PosixSource",
                uri: "naktam-std:///Std/PosixSource.nk",
                source: concat!(
                    "{ header = \"\"\"\n", include_str!("../../../Std/posix.hh"),
                    "\n\"\"\", source = \"\"\"\n", include_str!("../../../Std/posix.cc"), "\n\"\"\" }\n"
                ),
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
    "Config",
    "ELF",
    "Equality",
    "File",
    "IO",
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
