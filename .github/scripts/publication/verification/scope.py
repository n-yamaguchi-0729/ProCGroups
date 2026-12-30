#!/usr/bin/env python3
"""Audit the full physical tree before dividing proof checks by import closure.

Copyright (c) 2026 Naganori Yamaguchi. Apache-2.0.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex).
"""
from pathlib import Path
from functools import cache
import argparse
import json
import math
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ci_templates"))
import generate_manifest


def pure_imports(text):
    """The two global entry files must contain imports and comments only.

    Masking strings/quoted names is insufficient here: a string alone must not
    be mistaken for an empty body. Remove only correctly nested comments.
    """
    result, i, depth = [], 0, 0
    while i < len(text):
        if not depth and text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text.startswith("/-", i):
            depth += 1
            result.append(" ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        else:
            result.append(text[i])
            i += 1
    if depth:
        raise ValueError("Unterminated aggregate comment")
    words = "".join(result).split()
    modular = words[:1] == ["module"]
    tokens = iter(words[1:] if modular else words)
    imports = []
    for command in tokens:
        if modular and command == "public":
            command = next(tokens, "")
        target = next(tokens, "")
        if command != "import" or not generate_manifest.valid_name(target):
            raise ValueError("Global entry contains declarations or unsupported commands")
        imports.append(target)
    return imports


def partition(root, manifest, config):
    rows = manifest["moduleRows"]
    primary = config["primaryRoots"]
    if manifest["roots"] != ["Nyll"] or len(primary) != len(set(primary)) or not primary:
        raise ValueError("Invalid full-root/primary partition")
    for entry, expected in (("Nyll", ["Nyll.All"]), ("Nyll.All", primary)):
        if entry not in rows or pure_imports((root / rows[entry]["path"]).read_text()) != expected:
            raise ValueError("Global entry must contain exactly the audited imports: " + entry)
    graph = {name: [dep for dep, _, _ in generate_manifest.header_imports(
        (root / row["path"]).read_text()) if dep in rows] for name, row in rows.items()}
    shards, covered = {}, set()
    published_indexes = primary == list(generate_manifest.PUBLISHED_PAPER_ROOTS)
    for entry in primary:
        if entry not in rows or not (published_indexes or re.fullmatch(r"Nyll\.[A-Za-z0-9_]+\.All", entry)):
            raise ValueError("Missing or invalid primary root: " + entry)
        closure, todo = set(), [entry]
        while todo:
            name = todo.pop()
            if name in closure:
                continue
            closure.add(name)
            todo.extend(graph[name])
        if closure & {"Nyll", "Nyll.All"}:
            raise ValueError("A library imports a global aggregate")
        shard = shards.setdefault(entry.split('.')[1], {"roots": [], "moduleRows": {}})
        shard["roots"].append(entry)
        shard["moduleRows"].update((name, rows[name]) for name in sorted(closure))
        covered.update(closure)
    if covered | {"Nyll", "Nyll.All"} != set(rows):
        raise ValueError("Verification partition omits maintained sources")
    return shards


def replay_partition(root, manifest, limit):
    """Partition whole import closures, never the kernel declaration map."""
    if type(limit) is not int or limit <= 0:
        raise ValueError("Invalid replay closure limit")
    rows = manifest["moduleRows"]
    sources = {name: (root / row["path"]).read_text() for name, row in rows.items()}
    graph = {name: [dep for dep, _, _ in generate_manifest.header_imports(text)]
             for name, text in sources.items()}

    @cache
    def closure(entry):
        found, todo = set(), [entry]
        while todo:
            name = todo.pop()
            if name not in found:
                found.add(name)
                todo.extend(graph.get(name, []))
        return frozenset(found)

    complete = closure("Nyll")
    if manifest["roots"] != ["Nyll"] or complete.intersection(rows) != set(rows):
        raise ValueError("Unpartitionable full replay scope")
    peeled = set()

    expanded = set()

    def expand(entry):
        if entry in expanded:
            return
        expanded.add(entry)
        if entry in rows and len(closure(entry)) > limit:
            try:
                imports = pure_imports(sources[entry])
            except ValueError:
                imports = []
            if imports and imports == graph[entry] and all(i in rows for i in imports):
                peeled.add(entry)
                for child in imports:
                    yield from expand(child)
                return
        yield entry

    entries = list(dict.fromkeys(expand("Nyll")))
    order = {entry: i for i, entry in enumerate(entries)}
    candidates = set(entries)
    # A root already imported by another candidate requires no separate job.
    roots = candidates - set().union(*(closure(n) - {n} for n in candidates))
    groups = []
    for name in sorted(roots, key=lambda n: (-len(closure(n)), n)):
        members = closure(name)
        if len(members) > limit and not manifest.get("retainLargeRoots", False):
            raise ValueError("Indivisible replay closure exceeds limit: " + name)
        fits = [(len(modules | members), i) for i, (_, modules) in enumerate(groups)
                if len(modules | members) <= limit]
        if fits:
            _, i = min(fits)
            group_roots, modules = groups[i]
            groups[i] = (group_roots + [name], modules | members)
        else:
            groups.append(([name], members))
    covered = set().union(*(modules for _, modules in groups))
    # This also checks the exact external import boundary, not merely local rows.
    if not groups or covered | peeled != complete:
        raise ValueError("Replay partition omits constituents of the full environment")
    if len(groups) + 1 > 256:
        raise ValueError("Replay verification exceeds the GitHub job matrix limit")
    return {f"replay-{i:02d}": {"roots": sorted(names, key=order.__getitem__), "moduleRows": {
        n: rows[n] for n in sorted(modules.intersection(rows))}}
        for i, (names, modules) in enumerate(groups, 1)}


def proof_groups(root, manifest, config):
    # Keep every indivisible large proof intact. The limit is a packing
    # target, never a licence to drop imports or to split a declaration.
    audit = {**manifest, "retainLargeRoots": True}
    groups = replay_partition(root, audit, config["proofGroupSize"])
    return {name.replace("replay-", "check-"): payload for name, payload in groups.items()}


def select_scope(root, manifest, config, shard):
    if shard.startswith("check-"):
        return proof_groups(root, manifest, config)[shard]
    if shard.startswith("replay-"):
        shards = replay_partition(root, manifest, config["replayClosureLimit"])
        if shard not in shards:
            raise ValueError("Unknown replay shard: " + shard)
        return shards[shard]
    if shard == "all":
        return manifest
    shards = partition(root, manifest, config)
    if shard not in shards:
        raise ValueError("Unknown verification shard: " + shard)
    return shards[shard]


def prioritize(keys, durations):
    """Order an audited shard set by measured duration without changing coverage."""
    if not isinstance(durations, dict) or any(
            not isinstance(key, str) or type(value) not in (int, float)
            or not math.isfinite(value) or value < 0 for key, value in durations.items()):
        raise ValueError("Shard durations must be finite, nonnegative seconds")
    ordered = sorted(keys, key=lambda key: (-durations.get(key, -1), key))
    if len(ordered) != len(set(ordered)) or set(ordered) != set(keys):
        raise ValueError("Priority ordering changed verification coverage")
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--partition", action="store_true")
    parser.add_argument("--proof-only", action="store_true",
                        help="Require NanoDa and axiom/coverage audits, without optional official replay")
    parser.add_argument("--duration-history", type=Path,
                        help="Optional JSON object mapping shard names to measured elapsed seconds")
    args = parser.parse_args()
    config = generate_manifest.load_json(args.config)
    manifest, report = generate_manifest.analyze(args.root, config)
    args.output.mkdir(parents=True, exist_ok=False)
    (args.output / "source-audit.json").write_text(json.dumps(report, indent=2) + "\n")
    if not report["staticPassed"] or not report["allPhysicalSourcesMapped"]:
        raise ValueError("Physical source audit failed: " + str(report["errors"]))
    (args.output / "modules.json").write_text(json.dumps(manifest, indent=2) + "\n")
    keys = list(partition(args.root, manifest, config)) if args.partition else ["all"]
    if args.duration_history:
        keys = prioritize(keys, generate_manifest.load_json(args.duration_history))
    # The matrix is derived from the exact current source, never a maintained list
    # which could silently omit a newly added library.
    # Every shard retains NanoDa and the axiom/coverage audit. Official replay
    # is additionally required unless the caller explicitly selects proof-only.
    plan = {"shard": keys, "phase": ["proof"] if args.proof_only else ["proof", "replay"]}
    if "replayClosureLimit" in config:
        if args.partition or args.proof_only:
            raise ValueError("Separate replay sharding requires full proof and mandatory replay")
        shards = replay_partition(args.root, manifest, config["replayClosureLimit"])
        plan = {"include": [{"shard": "all", "phase": "proof"}] + [
            {"shard": name, "phase": "replay"} for name in shards]}
    (args.output / "matrix.json").write_text(json.dumps(plan) + "\n")
    print(json.dumps(plan))


if __name__ == "__main__":
    main()
