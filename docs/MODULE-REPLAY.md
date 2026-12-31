# P11 design: replayed module environments

This describes the original P11 cursor condition. The [binder-stable
follow-up](BINDER-REPLAY.md) compares relative private allocations for
qualified imports while keeping exact submitted terms. The later
[validation-only finisher](CHECK-EXPORT.md) checks exportability on the
reconstructed environment without producing runtime code for `check` or
editor analysis. It does not change the conditions for admission reuse.

P7 can resume only a contiguous prefix. In the P8 experiment, inserting a
single unrelated numeric definition in front of M31/M42/M52 invalidated
**every** admission despite preserving the old proposals. We need a way to
rejoin after independent earlier work, not to trust the compiler's import DAG.

Keep the existing API, fixed seed and one previous successful run. Index its
private admissions by module, in their original **within-module** order.
Names may be adversarial: the partition only restricts reuse, it does not
prove independence. Each module has a cursor in this invocation. A mismatch
closes that module's remaining old history, not other modules. The whole
submitted order (including interleaving), signature discipline, scope reserve,
actual input/store identity, current fresh cursor and cold reduction state
are still checked. Do not alpha-rename kernel terms or relocate fresh IDs.

An admission has a private generation token. Maintain a map from **exact
name** to the token of its latest writer so far. No writer means the same
fixed seed, which can include a miss. A successful checked header records
the current token for every name read or possibly written. Observe all
reads *before* looking up, including failed and speculative normalization
queries. All maps for a name share one token. A data header covers the
family, every branch and every potential generated name, even absent ones.
It always runs the real rule. It may retain its generation only when the
complete proposals, dependencies and exact cursor effects agree. No token
comes from a digest, compiler, disk, test probe, or another session.

At a potential signature/value hit compare every recorded token against
the **current earlier** writers, as well as the complete structural inputs.
Install only the kernel's prior immutable effects; advance the cursor, order
and name versions as for a fresh check. Otherwise check afresh. A changed
writer dirties its readers transitively. Do not retain chains of old modules:
tokens have no back pointers. No partial publication on error. Always check
entry and export from the reconstructed current environment. No public
access to traces, new logical rules or primitive assumptions.
