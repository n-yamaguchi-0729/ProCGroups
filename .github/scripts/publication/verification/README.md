# Verification of a public snapshot

The Lean workflow runs on the source commit being reviewed. A successful website deployment, a source inventory or a cache hit alone is insufficient. The final job requires a successful build and a complete set of matching receipts.

1. Inventory every physical source in the package. Check the Lake roots, ownership, source policy, imports, the Lean release and exact Mathlib and Stacks revisions. Resolve Git dependencies and compare their actual checkouts with the manifest.
2. Build the pinned checker tools. Compile a small theorem with Lean, check its full inventory and replay its proof, then export it and run NanoDa. A second example introduces a forbidden axiom. Both the inventory and NanoDa must reject it for the intended reason.
3. Build `+Nyll` with warnings fatal. Rehash the whole entry with rebuilding disabled. An interrupted compile saves its partial build for a retry and remains unsuccessful. Re-run failed jobs on the same commit to continue.
4. Partition only at files consisting entirely of local imports. Keep each proof and its transitive dependencies together. The packing target never truncates a closure. Build the original aggregate separately. Inventory private and generated declarations, require every safe declaration in the export and check transitive axioms. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Unsafe or partial executable constants are reported separately.
5. Check selected declarations with the pinned NanoDa binary. Independently replay each group with the official Lean kernel in an empty environment at trust level zero. Import-only files have no proof bodies. Dependencies can appear in several groups, so per-group declaration counts must not be summed as unique declarations.
6. Recompute the plan and check each receipt against the exact commit, scope, stages and file digests. A missing, cancelled or failed stage blocks completion. The Actions artifact named `verified-<commit>` contains the final record.

For a local run with Python 3.11 or newer, Git, the specified Lean toolchain, Cargo and Rust, run the commands in `.github/workflows/proof-check.yml` from the repository root. The first two commands require only Python and Git.

```sh
V=.github/scripts/publication/verification
python3 "$V/test_release.py"
python3 "$V/check_release.py" plan
lake exe cache get Mathlib
python3 "$V/check_release.py" packages
lake --rehash --wfail build +Nyll
lake --rehash --no-build --wfail build +Nyll
```

Use new output directories for each run. The plan prints the checker groups. A group receipt is evidence for its own scope only. Follow the logs and the final record for the exact revision you intend to use.
