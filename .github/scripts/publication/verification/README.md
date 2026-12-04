# Proof verification

The common procedure audits every maintained module and every compiled declaration,
including private declarations. All safe declarations, together with their transitive
dependencies, are exported to the pinned NanoDa checker. The official Lean kernel
also replays the imported environment at trust level zero. The only allowed axioms
are `propext`, `Classical.choice`, and `Quot.sound`; a source, coverage, axiom, checker,
or replay failure fails CI. Full verification retains all of those stages.

NYLL CI explicitly selects the `proof` phase only, at the owner's request. It
requires the normal Lean build, strict axiom inventory (including sorry rejection),
complete declaration/export coverage, and NanoDa for every source shard. The
additional official kernel replay of imported artifacts is not run and is not
claimed by its phase receipts or cache publication. Normal Lean compilation still
uses the Lean kernel; imported `.olean` files are not independently replayed by it.
Other repositories and the local full-verification default are unchanged.

The existing Pro-C Groups, Class Field Theory, and Sawin pipelines remain in place.
The other four standalone libraries use `proof-check.yml` after their depth builds
and aggregate build. The same workflow verifies NYLL by its current primary library
roots. Its plan rejects missing modules and checks that `Nyll.lean` and `Nyll/All.lean`
contain only the exact aggregate imports. Those two declaration-free entry files
are built by the preceding aggregate job; the union of the checker scopes covers
every remaining module. Each shard also audits and binds the entire physical source
tree and configuration, so dividing the work cannot silently exclude a source file.

`Inventory.lean`, `ExportSelected.lean`, and `ReplayKernel.lean` retain the existing
CFT checker wrappers unchanged. `setup_tools.py` pins the exporter and NanoDa Git
commits. `verify.py` binds sources, tool binaries, and intermediate evidence by hash;
it runs a normal incremental warning-free build before checking the proof artifacts.
Build cache hits never replace declaration checks, NanoDa, or any selected replay. The
workflow restores the same cache paths and keys as the preceding build jobs.

For a checker setup benchmark, `setup_tools.py --save-artifacts <directory>`
packages the exporter outputs and the NanoDa release binary after the pinned
setup succeeds. A later run with fresh checkouts and `--restore-artifacts
<directory>` validates the toolchain, build inputs, platform and file hashes
before copying. Both runs use the normal Lake and Cargo commands. A missing or
incompatible package uses the ordinary build path. The setup receipt records
bytes and copy time for comparison with the measured transfer cost.

Every stage records its result and duration. CI displays the active stage once a
minute, and uploads logs and receipts on failure as well as success. Success applies
only to the recorded source commit and completed checks. The official replay uses
the Lean kernel; NanoDa is a separate implementation. Unsafe and partial executable
declarations are inventoried but are not safe proof roots; the strict source and
transitive-axiom checks remain mandatory. No extra mathematical assumptions or
Sawin-specific historical exceptions are introduced by this common pipeline.

Stage receipts distinguish input guards, command execution, validation and artifact
hashing. On Linux, command CPU and maximum RSS come from `wait4` for that command;
the RSS is the largest process, not the sum of a process tree or the runner's memory
peak. Compiler execution counts remain null because no compiler event collector is
installed. Every guard still hashes the actual input and sealed artifact bytes.

`verify.py --nanoda-threads 1|2` (workflow input `nanoda-threads`) changes only the
checker, with a default of 1. Receipts bind that setting to the checker commit,
export digest, export size and declaration count. Compare command measurements on
the same export before adopting 2; elapsed pipeline time also includes other work.
No performance improvement or memory reduction is assumed.

`benchmark_nanoda.py --checks <successful-proof-output> --nanoda-checkout <pinned-checkout>
--nanoda-binary <same-binary> --output <fresh-directory>` compares 1 then 2 threads on
the identical sealed export, without rebuilding or re-exporting it. It requires the
new checker identity fields in the proof receipt and the same binary hash. An explicit
`--order 1 2 2 1` repeats the comparison in reversed order when the available time permits.
`--timeout-seconds` bounds each command. The normal strict axiom configuration and
completion/skipping checks are shared with the verification pipeline. Command CPU/RSS,
host memory, disk space and cgroup mount-root observations have separate scopes.
These experimental receipts cannot resume a formal phase or claim verification PASS;
they do not automatically change the default thread count.

An optional `scope.py --duration-history path.json` (workflow input
`duration-history`) accepts a JSON object mapping shard names to measured seconds.
It orders the audited shards by descending duration, preserving unknown shards and
the complete shard/phase matrix. This sets job creation order, not fixed runner
lanes. Without a history file, the original order is retained.

Local NYLL validation must use the designated canonical Lake root and existing build
guards. Public export checkouts are not local build roots.
