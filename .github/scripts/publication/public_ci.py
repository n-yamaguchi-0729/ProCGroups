#!/usr/bin/env python3
"""Generate public CI policy from an exact module export; never invoke Lean or Git.

Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0. Authors: Naganori Yamaguchi (assisted by OpenAI Codex).
The existing manifest audit and source-frontier builder remain the shared owners.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import re
from pathlib import Path
from ci_templates.generate_manifest import canonical_primary_order
from legacy_ci import legacy_workflow

TEMPLATES = Path(__file__).resolve().with_name("ci_templates")
SCRIPT_REPOS = {"AnabelianGeometry", "EtaleFundamentalGroupsAndCohomology",
                "GeneralizedJacobianVarieties", "YamaguchiPapersFormalization", "JannsenWingberg"}
VERIFICATION_REPOS = {"ClassFieldTheory", "ProCGroups", "SawinTotallyRealTowers"}


# Natural CFT sublibraries prevent a fresh CFT build occupying one five-hour job.
CFT_SUBLIBRARIES = [
    "Algebra", "AbstractClassFieldTheory", "LocalFieldTheory", "RamificationTheory",
    "LubinTate", "AlgebraicNumberTheory", "AlgebraicFunctionFieldTheory", "KummerTheory",
    "LocalClassFieldTheory.ClassFormation", "LocalClassFieldTheory.LubinTateApplication",
    "LocalClassFieldTheory.Finite", "LocalClassFieldTheory", "GlobalClassFieldTheory",
    "KroneckerWeber",
]


NYLL_SOURCE_RULE_FILES = (
    "tools/check_lean_rules.py", "tools/validation/check_lean_rules.py",
    "tools/cache_sources.py", "tools/cache/cache_sources.py",
    "tools/tests/test_check_lean_rules.py",
)


def nyll_source_rule_files(canonical_files):
    """Keep the public source-rules job's executable, imports and tests together."""
    missing = set(NYLL_SOURCE_RULE_FILES) - canonical_files.keys()
    if missing:
        raise ValueError("Missing NYLL source-rule tooling: " + ", ".join(sorted(missing)))
    return {path: canonical_files[path] for path in NYLL_SOURCE_RULE_FILES}


NYLL_STYLE_BASELINE = "e33b859d48bcd59154aaf483309d4b83d18119c4"


def nyll_library_workflow(workflow):
    """Grandfather only pre-existing public style debt; keep full safety audits."""
    if "NYLL_STYLE_BASELINE:" in workflow:
        return workflow
    old = """      - name: Check new violations in pull requests, all sources in manual runs
        env:
          BASE_SHA: ${{ github.event.pull_request.base.sha }}
        run: |
          set -euo pipefail
          args=()
          if [[ -n "$BASE_SHA" ]]; then args+=(--base "$BASE_SHA"); fi
          python3 -B tools/check_lean_rules.py "${args[@]}"
"""
    new = """      - name: Audit every published source and its import closure
        run: |
          set -euo pipefail
          mkdir -p tmp/ci-source-rules
          python3 -B .github/scripts/publication/ci_templates/generate_manifest.py \
            --root . --config .github/scripts/proof-manifest-config.json \
            --manifest tmp/ci-source-rules/modules.json --report tmp/ci-source-rules/audit.json
      - name: Reject new source-rule violations
        # The previously published sources contain existing bare-simp style debt.
        # Preserve that explicit baseline; reject every newly introduced violation.
        # The full source audit above and Lean/NanoDa/kernel checks remain required.
        env:
          BASE_SHA: ${{ github.event.pull_request.base.sha }}
          NYLL_STYLE_BASELINE: """ + NYLL_STYLE_BASELINE + """
        run: |
          set -euo pipefail
          if [[ -z "$BASE_SHA" ]]; then BASE_SHA="$NYLL_STYLE_BASELINE"; fi
          python3 -B tools/check_lean_rules.py --base "$BASE_SHA"
"""
    if old not in workflow:
        raise ValueError("NYLL source-rules workflow layout changed; review the public baseline gate")
    return workflow.replace(old, new, 1)


def library_stages(ordered):
    """Stable selectors: new modules in existing libraries need no workflow edits."""
    if not ordered or len(set(ordered)) != len(ordered) or any(
            not isinstance(name, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name)
            for name in ordered):
        raise ValueError("Expected distinct canonical library names")
    stages = []
    for library in ordered:
        if library == "ClassFieldTheory":
            stages.extend("ClassFieldTheory." + suffix for suffix in CFT_SUBLIBRARIES)
        stages.append(library)
    return stages


def nyll_cft_checkpoint():
    """Group only the final three existing CFT selectors, retaining their stage IDs."""
    selectors = library_stages(["ClassFieldTheory"])[-3:]
    if selectors != ["ClassFieldTheory.GlobalClassFieldTheory", "ClassFieldTheory.KroneckerWeber",
                     "ClassFieldTheory"]:
        raise ValueError("CFT stage policy changed; review the small final checkpoint")
    return [{"stage": "depth2-classfield" + ("-" + selector.split(".", 1)[1].lower()
              if "." in selector else ""), "library": selector} for selector in selectors]


def library_workflow(ordered, *, modules=None, publish_cache=True, proof_only=False):
    """One library/sublibrary per job, with a cache handoff between jobs."""
    text = """name: Lean

on:
  push:
    branches: [main]
  pull_request:
  workflow_dispatch:

permissions:
  contents: read

concurrency:
  group: lean-${{ github.ref }}
  cancel-in-progress: true

jobs:
"""
    previous = None
    for library in library_stages(ordered):
        if modules is not None and not any(m == 'Nyll.' + library or m.startswith('Nyll.' + library + '.')
                                           for m in modules):
            continue
        job = "library-" + library.lower().replace(".", "-")
        text += f"  {job}:\n    name: {library}\n"
        if previous:
            text += f"    needs: {previous}\n"
        text += """    if: github.event.repository.private == false || github.event_name == 'workflow_dispatch'
    uses: ./.github/workflows/library-stage.yml
    with:
"""
        text += f"      stage: {job}\n      library: {library}\n\n"
        previous = job
    text += f"  all:\n    name: Nyll.All and Nyll\n    needs: {previous}\n"
    text += """    if: github.event.repository.private == false || github.event_name == 'workflow_dispatch'
    uses: ./.github/workflows/library-stage.yml
    with:
      stage: all
      target: +Nyll.All

  verify:
    name: NanoDa and Lean kernel replay
    needs: all
    if: github.event.repository.private == false
    uses: ./.github/workflows/proof-check.yml
"""
    if proof_only:
        text = text.replace("    name: NanoDa and Lean kernel replay\n",
                            "    name: NanoDa and strict declaration audit\n")
        text += "    with:\n      kernel-replay: false\n"
    if not publish_cache:
        return text
    text += """
  publish-cache:
    name: Publish verified Lean cache
    needs: verify
    if: github.event.repository.private == false && github.ref == 'refs/heads/main'
    permissions:
      contents: write
    uses: ./.github/workflows/cache-release.yml
    with:
      cache-kind: modern
      cache-prefix: proof-build-v4
"""
    return text



def desired_ci(repo, record, *, seed_config=None):
    """Return relative-path -> bytes updates for one immutable export record.

    The caller owns atomic application, source byte verification and publication.
    This function only reads the supplied checkout and shared templates.
    """
    repo = Path(repo).resolve()
    name = record["repository"]
    if name not in SCRIPT_REPOS | VERIFICATION_REPOS:
        raise ValueError("Unsupported public repository: " + name)
    if not repo.is_dir():
        raise ValueError("Missing public checkout: " + str(repo))
    directory = ".github/scripts" if name in SCRIPT_REPOS else ".github/verification"
    path = directory + "/manifest-config.json"
    config = (dict(seed_config) if seed_config is not None else
              json.loads((repo / path).read_text(encoding="utf-8")))
    ordered = record["ordered_libraries"]
    primary = record["primary_roots"]
    depths = record["depths"]
    if (not ordered or len(set(ordered)) != len(ordered) or set(depths) != set(ordered)
            or not primary or len(set(primary)) != len(primary)):
        raise ValueError("Invalid export library/root policy")
    if any(not isinstance(depths[owner], int) or depths[owner] not in (1, 2, 3)
           for owner in ordered):
        raise ValueError("Unsupported depth in the export")
    if [depths[owner] for owner in ordered] != sorted(depths.values()):
        raise ValueError("Export libraries are not in depth order")
    if not canonical_primary_order(ordered, primary):
        raise ValueError("Export primary roots are missing or out of canonical order")
    config.update(owners={owner: ["Nyll." + owner] for owner in ordered} |
                  {"EntryPoint": ["Nyll"]}, roots=["Nyll"],
                  orderedLibraries=ordered, primaryRoots=primary, depths=depths,
                  leanToolchain=record["lean_toolchain"],
                  mathlibRevision=record["mathlib_revision"],
                  mathlibRepository=record["mathlib_repository"])
    # Distributed checker wrappers are tooling, never maintained library sources.
    # This also covers the three older verification configurations on next sync.
    config["excludedPaths"] = list(dict.fromkeys(config.get("excludedPaths", []) +
                                                [".github/scripts/publication"]))
    desired = {path: (json.dumps(config, indent=2, ensure_ascii=False) + "\n").encode()}
    for filename in ("generate_manifest.py", "build_stage.py"):
        desired[directory + "/" + filename] = (TEMPLATES / filename).read_bytes()
    if name in SCRIPT_REPOS:
        for filename in ("audit.py", "library-build.sh"):
            desired[directory + "/" + filename] = (TEMPLATES / filename).read_bytes()
        desired[".github/workflows/library-stage.yml"] = (TEMPLATES / "library-stage.yml").read_bytes()
        desired[".github/workflows/proof-check.yml"] = (TEMPLATES / "proof-check.yml").read_bytes()
        manual = name == "JannsenWingberg"
        caller = repo / ".github/workflows/lean.yml"
        workflow = caller.read_text() if caller.is_file() else ""
        verify = re.search(r"^  verify:\n.*?(?=^  [\w-]+:|\Z)", workflow, re.M | re.S)
        proof_only = bool(verify and re.search(r"^      kernel-replay: false$", verify[0], re.M))
        desired[".github/workflows/lean.yml"] = library_workflow(
            ordered, modules=record["canonical_modules"] if manual else None,
            publish_cache=not manual, proof_only=proof_only).encode()
    if name in VERIFICATION_REPOS:
        # Legacy runners retain their invocation/configuration, but these two
        # portable wrappers have one canonical owner. Keep name escaping fixes
        # in both inventory production and selector consumption on every sync.
        for filename in ("Inventory.lean", "ExportSelected.lean"):
            desired[directory + "/" + filename] = (
                TEMPLATES.parent / "verification" / filename).read_bytes()
        desired[".github/workflows/build-library.yml"] = (TEMPLATES / "build-library.yml").read_bytes()
        desired[".github/workflows/lean.yml"] = legacy_workflow(
            (repo / ".github/workflows/lean.yml").read_text(), library_stages(ordered)).encode()
    if name == "JannsenWingberg":
        return desired
    desired[".github/workflows/cache-release.yml"] = (TEMPLATES / "cache-release.yml").read_bytes()
    desired[".github/scripts/cache-export.py"] = (TEMPLATES / "cache-export.py").read_bytes()
    desired[".github/workflows/cache-notes.yml"] = (TEMPLATES / "cache-notes.yml").read_bytes()
    desired[".github/scripts/cache-notes.py"] = (TEMPLATES / "cache-notes.py").read_bytes()
    return desired


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path)
    parser.add_argument("--record", type=Path,
                        help="JSON object for one repository from the exporter")
    parser.add_argument("--nyll-cft-checkpoint", action="store_true")
    parser.add_argument("--output", type=Path, required=True,
                        help="Candidate directory; never writes into the public checkout")
    args = parser.parse_args()
    if args.nyll_cft_checkpoint:
        if args.repo or args.record:
            parser.error("Checkpoint planning does not accept publication arguments")
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("x") as stream:
            stream.write(json.dumps(nyll_cft_checkpoint(), indent=2) + "\n")
        return
    if not args.repo or not args.record:
        parser.error("Publication planning requires --repo and --record")
    repo, output = args.repo.resolve(), args.output.resolve()
    if output == repo or output.is_relative_to(repo):
        raise ValueError("Candidate output must be outside the public checkout")
    record = json.loads(args.record.read_text(encoding="utf-8"))
    desired = desired_ci(repo, record)
    output.mkdir(parents=True, exist_ok=False)
    for rel, data in desired.items():
        target = output / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    print(json.dumps({"repository": record["repository"], "files": {
        rel: hashlib.sha256(data).hexdigest() for rel, data in desired.items()},
        "buildsRun": False, "publicCheckoutModified": False}, indent=2))


if __name__ == "__main__":
    main()
