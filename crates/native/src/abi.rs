// Single source of truth for the ordinal helper table. Each helper has
// the System V (u64,u64,u64,u64) -> u64 calling convention.
macro_rules! helpers {
    ($define:ident) => { $define!(
        Unit, Number, Text, Apply, Lambda, Delay, Global, Lookup,
        Environment, Extend, Vector, Push, List, EmptyMap, MapInsert,
        Hidden, Constructor, Layout, Branch, Eliminate, Transport,
        Host, Arithmetic, Comparison, Capture, Render, Concat,
        Pure, Failed, Read, Bind, Both, Local, Effect, Series, Worker, InferredWorker, ReadMember
    ); };
}

// Replayed host operations supported inside a residual function. This list
// defines both the compiler's encoding and the runtime's checked decoding.
macro_rules! host_tags {
    ($define:ident) => { $define!(
        Pure, Bind, FailBuild, ReadText, ReadBytes, PersistText, PersistBytes,
        Independent, Workspace, Utf8Bytes, DecodeUtf8, Concat, HasPrefix,
        Node, Output, Render, Replace, Probe
    ); };
}
