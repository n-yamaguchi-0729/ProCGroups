# Public library publication

This shared owner exports each public library and exactly its recursive NYLL imports.
It also maintains matching CI, source notices and the managed file inventory. The
public repositories receive byte-identical copies of this directory from the recorded
NYLL source commit. Source files retain their original copyright headers.

After validating the selected source at the canonical NYLL root, preview the update:

```sh
python3 -B .github/scripts/publication/public7_sync.py \
  --root /path/to/NYLL --clones /path/to/public-libraries \
  --source FULL_40_CHARACTER_COMMIT_SHA --output /path/to/work/tmp/publication-plan
```

Add `--repository ClassFieldTheory` to select one repository. Add `--apply` to write
the reviewed source/configuration changes; this command does not commit, push or build.
The generalized Jacobian distribution is `GeneralizedJacobianVarieties`; its Lean
module namespace remains `Nyll.JacobianVarieties`.
The two existing `All` imports for `YamaguchiPapersFormalization` select
`Nyll.Papers.Yamaguchi26AbfaithfulGalois` and `Nyll.Papers.Yamaguchi26SolvableCoverings` with their proof dependencies.
For the initial Jannsen-Wingberg publication, clone the empty
public repository, select `--repository JannsenWingberg --initialize-empty`, and
review the plan before applying it. Both steps require the exact official NYLL main
commit and a successful trusted libraries workflow. Later manual updates use
`--repository JannsenWingberg`. The extract has no scheduled sync workflow.
Each existing target must be clean, on `main`, with its exact configured GitHub origin and
`HEAD == origin/main`. Review the plan, commit its explicit paths, and use a normal push.
Local Lean validation always uses the canonical NYLL root and its existing `.lake/build`.

The installed `sync-nyll.yml` checks once a day around 09:00 Japan time (00:00 UTC)
and supports manual dispatch. It accepts only the exact current NYLL `main` SHA with a successful
trusted `libraries.yml` run. A published source must be an ancestor of that SHA: an
older or divergent NYLL main cannot replace a newer development snapshot. Unchanged
extracts do not create commits or advance only the recorded source SHA.

Each repository uses its own `GITHUB_TOKEN`; no extra secret is needed. A change to
`.github/workflows/` requires manual publication and is detected before applying any
files because that token cannot modify workflows. Ordinary module changes use the
stable workflow and its dynamically computed module targets.

After a changed extract is pushed, the updater dispatches that repository's `lean.yml`.
If that dispatch fails, a later check recovers it for the exact public HEAD. An existing
failed Lean run is reported by GitHub and is not repeatedly dispatched. Auto-sync never
runs Lean, bypasses branch protection, or force-pushes.

Run the isolated Python checks from the NYLL root:

```sh
python3 -B -m unittest discover -s .github/scripts/publication/tests -v
```

Tests mock GitHub writes and Git publication operations. Test scratch files stay under
`tmp/publication-tests`; `NYLL_PUBLICATION_TEST_TMP` can select another work-local folder.

The [proof-check procedure](verification/README.md) supplies pinned NanoDa and
official Lean kernel replay for NYLL and the four extracts that previously had
only source audits and Lean builds. The three existing verification pipelines
remain in place. Checker tooling is excluded from the mathematical source inventory.

NYLL's final three CFT stages share one runner checkpoint, retaining the existing
GlobalClassFieldTheory, KroneckerWeber and final ClassFieldTheory selectors and stage
IDs. Public extract and legacy job grouping remains unchanged. The final NYLL `all`
job and all verification gates remain separate. Measure warm and dependency-cache-only
runs before expanding this initial checkpoint; no runtime improvement is assumed.

The shared planner audits each checkpoint once, reuses its import graph, and stores
source, configuration, policy and tool hashes in `snapshot.json`. Stage plan receipts
reference that sealed snapshot; `library-build.sh --plan` consumes it without planning
again. Each actual execution gets a separate result, including command, exit status
and a final inventory/hash comparison. The result records the Lake command's elapsed,
user CPU and system CPU times separately from the enclosing stage time. Peak RSS,
when available, covers the largest waited process. Compiler execution counts remain
unavailable until the runner records actual compiler events. Fresh plan/result paths are mandatory; retries
must use a fresh run directory. A failed stage stops the checkpoint, and unexecuted
stages cannot contribute success. The checkpoint has a cumulative 295-minute execution
budget inside its 300-minute step, retaining the 32 GiB restore guard, 2 GiB execution
guard and cache archive-capacity check.

Successful and partial caches use separate namespaces. Build jobs prefer the same-attempt
predecessor, then explicitly enumerate earlier attempts of the same checkpoint before
broader same-source and compatible candidates. Proof jobs prefer this run's complete
`all` checkpoint and earlier `all` attempts, and do not select partial namespaces.
The actual restored key is compared with the candidates: a prefix hit is never reported
as an exact checkpoint handoff. All restored artifacts still go through the normal
incremental build. Cache receipts record the intended save key, not confirmed
upload success. Final release lookup still requires the existing complete `-all` cache
contract and does not accept a partial cache.

For development impact planning, `affected_stage.py --base-root <old-source-root>
--root <current-root> --output <fresh-output>` audits both complete physical snapshots,
then writes changed leaves and the affected consumer frontier. It runs no builds in
either root. Removed/renamed modules use both import graphs; consumers in other libraries
are included. Only verified declaration-free aggregates are deferred. `--leaves-only`
and `--consumer-owner` explicitly narrow the dry plan, with omitted consumers recorded.
Toolchain, Lake configuration or source-policy changes select the full `Nyll` gate.
This development mode does not replace the publication audit or final aggregate checks.

Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0. Authors: Naganori Yamaguchi (assisted by OpenAI Codex).
