#!/usr/bin/env python3
"""Order incremental cache candidates without treating prefix hits as completed checkpoints.

Copyright (c) 2026 Naganori Yamaguchi. Apache-2.0.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
https://github.com/n-yamaguchi-0729
"""
import argparse
import json
import os
from pathlib import Path
import re


def candidates(prefix, partial_prefix, platform, configuration, commit, run, attempt, stage,
               predecessor="", include_partial=True):
    tokens = (prefix, partial_prefix, platform, configuration, run, stage)
    if any(not re.fullmatch(r"[A-Za-z0-9_-]+", token) for token in tokens):
        raise ValueError("Invalid cache identity token")
    if not re.fullmatch(r"[0-9a-f]{40}(?:[0-9a-f]{24})?", commit):
        raise ValueError("Cache source must be an exact commit")
    if type(attempt) is not int or attempt < 1 or not run.isdecimal():
        raise ValueError("Invalid workflow run/attempt")
    if predecessor and not re.fullmatch(r"[a-z0-9-]+", predecessor):
        raise ValueError("Invalid predecessor stage")
    if partial_prefix.startswith(prefix) or prefix.startswith(partial_prefix):
        raise ValueError("Partial cache needs a separate namespace")
    compatible = f"{prefix}-{platform}-{configuration}-"
    source = compatible + commit + "-"
    run_prefix = source + run + "-"
    primary = run_prefix + str(attempt) + "-" + stage
    ordered = []

    def add(key, scope, exact):
        ordered.append({"key": key, "scope": scope, "exactPreferred": exact})

    if predecessor:
        add(run_prefix + str(attempt) + "-" + predecessor, "same-attempt-predecessor", True)
    for previous in range(attempt - 1, 0, -1):
        add(run_prefix + str(previous) + "-" + stage, "earlier-attempt-checkpoint", True)
    if predecessor:
        for previous in range(attempt - 1, 0, -1):
            add(run_prefix + str(previous) + "-" + predecessor, "earlier-attempt-predecessor", True)
    add(source, "same-source-complete", False)
    add(compatible, "compatible-complete", False)
    if include_partial:
        partial = f"{partial_prefix}-{platform}-{configuration}-"
        add(partial + commit + "-", "same-source-partial", False)
        add(partial, "compatible-partial", False)
    return {"schemaVersion": 1, "primary": primary, "candidates": ordered,
            "expectedPredecessor": ordered[0]["key"] if predecessor else None,
            "note": "Actions also performs prefix matching; only equality confirms an expected checkpoint."}


def classify(plan, matched):
    if not matched:
        return {"scope": "miss", "exactCheckpoint": False, "coldFallback": True}
    if matched == plan["primary"]:
        return {"scope": "current-checkpoint", "exactCheckpoint": True, "coldFallback": False}
    for row in plan["candidates"]:
        if matched == row["key"] and row["exactPreferred"]:
            return {"scope": row["scope"], "exactCheckpoint": True, "coldFallback": False}
    for row in [{"key": plan["primary"], "scope": "current-key-prefix"}, *plan["candidates"]]:
        if matched.startswith(row["key"]):
            return {"scope": row["scope"] + "-prefix", "exactCheckpoint": False, "coldFallback": False}
    raise ValueError("Restored cache is outside the requested candidates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--classify", type=Path, help="Record an actual restored key against a saved plan")
    args = parser.parse_args()
    env = os.environ
    if args.classify:
        plan = json.loads(args.classify.read_text())
        matched = env.get("RESTORED_CACHE_KEY", "")
        result = dict(classify(plan, matched), restoredKey=matched,
                      expectedPredecessor=plan["expectedPredecessor"])
        with args.output.open("x") as stream:
            stream.write(json.dumps(result, indent=2) + "\n")
        return
    plan = candidates(env["CACHE_PREFIX"], env["CACHE_PARTIAL_PREFIX"], env["RUNNER_OS"],
                      env["CACHE_CONFIG_HASH"], env["GITHUB_SHA"], env["GITHUB_RUN_ID"],
                      int(env["GITHUB_RUN_ATTEMPT"]), env["CACHE_STAGE"],
                      env.get("CACHE_PREDECESSOR", ""), env.get("CACHE_INCLUDE_PARTIAL", "true") == "true")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as stream:
        stream.write(json.dumps(plan, indent=2) + "\n")
    if env.get("GITHUB_OUTPUT"):
        with open(env["GITHUB_OUTPUT"], "a") as stream:
            stream.write("primary=" + plan["primary"] + "\nrestore<<NYLL_RESTORE_KEYS\n")
            stream.write("\n".join(row["key"] for row in plan["candidates"]) + "\nNYLL_RESTORE_KEYS\n")


if __name__ == "__main__":
    main()
