#!/usr/bin/env python3
"""Plan changed leaves and their consumers from complete old/new source snapshots.

Copyright (c) 2026 Naganori Yamaguchi. Apache-2.0.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
https://github.com/n-yamaguchi-0729

This development-only dry plan never runs Lean or replaces publication coverage.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "ci_templates"))
sys.path.insert(0, str(HERE / "verification"))
import generate_manifest
from build_stage import snapshot
from scope import pure_imports


def capture(root, policy):
    """Use the canonical physical audit, retaining its already parsed graph."""
    policy_hash = generate_manifest.sha256(policy)
    config = generate_manifest.load_json(policy)
    manifest, report, graph = generate_manifest.analyze_snapshot(root, config)
    if not report["staticPassed"] or not report["allPhysicalSourcesMapped"]:
        raise ValueError("Incomplete or invalid physical snapshot: " + str(report["errors"]))
    rows = manifest["moduleRows"]
    if manifest["roots"] != ["Nyll"] or not config.get("primaryRoots"):
        raise ValueError("Development impact planning requires a complete canonical Nyll root")
    # The physical audit already checks reachability and the exact primary roots.
    # Verify declaration-free entries without parsing the whole import graph again.
    for name, expected in (("Nyll", ["Nyll.All"]), ("Nyll.All", config["primaryRoots"])):
        if pure_imports((root / rows[name]["path"]).read_text()) != expected:
            raise ValueError("Global aggregate differs from the canonical primary roots")
    facades = set()
    for name, row in rows.items():
        if name == "Nyll" or name.endswith(".All"):
            try:
                pure_imports((root / row["path"]).read_text())
            except ValueError:
                continue
            facades.add(name)
    policies = {"manifestPolicy": policy_hash}
    for relative in (".github/scripts/publication/ci_templates/generate_manifest.py",
                     "tools/check_lean_rules.py", "tools/validation/check_lean_rules.py"):
        path = root / relative
        policies[relative] = generate_manifest.sha256(path) if path.is_file() else None
    current = snapshot(root, manifest, config)
    if ({path: sha for path, sha in current.items() if path.endswith(".lean")} != report["sourceSha256"]
            or any(current[name] != sha for name, sha in report["configurationSha256"].items())
            or generate_manifest.sha256(policy) != policy_hash):
        raise ValueError("Physical source/configuration changed during impact planning")
    return {"rows": rows, "graph": graph, "sourceHashes": report["sourceSha256"],
            "configuration": report["configurationSha256"], "policy": policies,
            "facades": facades, "roots": manifest["roots"]}


def reverse_closure(graphs, seeds):
    reverse = {}
    for graph in graphs:
        for name, dependencies in graph.items():
            for dependency in dependencies:
                reverse.setdefault(dependency, set()).add(name)
    reached, pending = set(), list(seeds)
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(reverse.get(name, ()))
    return reached


def identity(snapshot):
    return hashlib.sha256(json.dumps({key: snapshot[key] for key in
        ("sourceHashes", "configuration", "policy")}, sort_keys=True).encode()).hexdigest()


def affected_plan(before, after, *, leaves_only=False, consumer_owners=()):
    """Removed edges and renamed modules remain seeds through the old graph."""
    changed_paths = sorted(path for path in before["sourceHashes"].keys() | after["sourceHashes"].keys()
                           if before["sourceHashes"].get(path) != after["sourceHashes"].get(path))
    seeds = {name for snapshot in (before, after) for name, row in snapshot["rows"].items()
             if row["path"] in changed_paths}
    current = set(after["rows"])
    affected = reverse_closure((before["graph"], after["graph"]), seeds) & current
    changed_leaves = seeds & (current - after["facades"])
    owners = set(consumer_owners)
    if not owners <= {row["owner"] for row in after["rows"].values()}:
        raise ValueError("Unknown consumer owner")
    omitted = set()
    if owners:
        omitted = {name for name in affected - seeds - after["facades"]
                   if after["rows"][name]["owner"] not in owners}
    selected = (changed_leaves if leaves_only else affected - after["facades"] - omitted)
    imported = {dependency for name in selected for dependency in after["graph"][name]
                if dependency in selected}
    frontier = sorted(selected - imported)
    covered, pending = set(), list(frontier)
    while pending:
        name = pending.pop()
        if name not in covered:
            covered.add(name)
            pending.extend(after["graph"][name])
    if not selected <= covered:
        raise ValueError("Affected frontier omits selected modules")
    configuration_changed = before["configuration"] != after["configuration"]
    policy_changed = before["policy"] != after["policy"]
    full = configuration_changed or policy_changed
    if full:
        frontier = after["roots"]
    return {"schemaVersion": 1, "developmentOnly": True, "planOnly": True, "passed": False,
            "baseSnapshotDigest": identity(before), "sourceSnapshotDigest": identity(after),
            "changedPaths": changed_paths, "changedLeafTargets": sorted(changed_leaves),
            "frontier": frontier, "selectedModuleCount": len(current) if full else len(selected),
            "deferredAggregates": sorted(affected & after["facades"]) if not full else [],
            "omittedConsumers": sorted(omitted), "leavesOnly": leaves_only,
            "requiresFullGate": full, "configurationChanged": configuration_changed,
            "policyChanged": policy_changed,
            "command": ["lake", "--wfail", "--fail-fast", "build", *("+" + name for name in frontier)]
                       if frontier else None}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--base-root", type=Path, required=True,
                        help="Complete old source snapshot; no build is performed there")
    parser.add_argument("--config", type=Path, default=Path(".github/scripts/proof-manifest-config.json"))
    parser.add_argument("--base-config", type=Path,
                        help="Old policy relative to --base-root; defaults to --config")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--leaves-only", action="store_true")
    parser.add_argument("--consumer-owner", action="append", default=[])
    args = parser.parse_args(argv)
    root, base = args.root.resolve(), args.base_root.resolve()
    before = capture(base, base / (args.base_config or args.config))
    after = capture(root, root / args.config)
    result = affected_plan(before, after, leaves_only=args.leaves_only, consumer_owners=args.consumer_owner)
    args.output.mkdir(parents=True, exist_ok=False)
    (args.output / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    (args.output / "targets.txt").write_text("".join("+" + name + "\n" for name in result["frontier"]))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
