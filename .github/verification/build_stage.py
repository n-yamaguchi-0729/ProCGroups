#!/usr/bin/env python3
"""Build an audited library frontier; retain completed outputs on failure."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
import os
import re
from pathlib import Path
import signal
import subprocess
import sys
import threading
import time

import generate_manifest

HERE = Path(__file__).resolve().parent


def plan(root, manifest, depth, depths, library=None, graph=None):
    depths = dict(depths, EntryPoint=max(depths.values()) + 1)
    rows = manifest["moduleRows"]
    supplied_graph = graph is not None
    if supplied_graph and (set(graph) != set(rows) or any(not set(deps) <= rows.keys()
                                                       for deps in graph.values())):
        raise ValueError("Audited graph differs from the physical manifest")
    graph = {} if graph is None else graph
    for name, row in rows.items():
        owner = row["owner"]
        if owner not in depths:
            raise ValueError("Unassigned public library depth: " + owner)
        source = root / row["path"]
        if not source.resolve().is_relative_to(root):
            raise ValueError("Source outside the package")
        if not supplied_graph:
            graph[name] = {target for target, _, _ in generate_manifest.header_imports(
                source.read_text(encoding="utf-8")) if target in rows}
        for target in graph[name]:
            if depths[rows[target]["owner"]] > depths[owner]:
                raise ValueError("Reverse-depth import: " + name + " -> " + target)
    if library is not None:
        prefix = "Nyll." + library
        if not generate_manifest.valid_name(prefix) or library.split(".")[0] not in depths:
            raise ValueError("Unknown library selector: " + library)
        if library == "EntryPoint":
            selected = {name for name, row in rows.items() if row["owner"] == "EntryPoint"}
        else:
            selected = {name for name in rows if generate_manifest.prefix_of(prefix, name)}
    else:
        selected = {name for name, row in rows.items() if depths[row["owner"]] == depth}
        if not selected:
            raise ValueError("This package has no modules at the requested depth")
    imported = {target for name in selected for target in graph[name] if target in selected}
    frontier = sorted(selected - imported)
    seen, pending = set(), list(frontier)
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph[name])
    if not selected <= seen:
        raise ValueError("Depth frontier omits modules (possibly a local import cycle)")
    return frontier, len(selected)


def library_plan(root, manifest, library, depths, graph=None):
    """Use included physical sources only; partial extracts need no fake All module."""
    return plan(root, manifest, None, depths, library=library, graph=graph)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def contained(root, name):
    path = Path(name)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError("Snapshot path escapes its root")
    path = root / path
    if not path.resolve().is_relative_to(root) or path.is_symlink():
        raise ValueError("Snapshot path escapes its root or is a symlink")
    return path


def snapshot(root, manifest, config=None, inputs=()):
    if config is None:
        paths = [row["path"] for row in manifest["moduleRows"].values()]
    else:
        def reject(kind, message, **context):
            raise ValueError(message + ": " + str(context))
        files, _ = generate_manifest.physical_sources(root, config, reject)
        paths = [path.relative_to(root).as_posix() for path in files]
    paths += ["lean-toolchain", "lakefile.toml", "lake-manifest.json", *inputs]
    return {name: digest(contained(root, name)) for name in sorted(set(paths))}


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)


def plan_bundle(root, config_path, stages, output, *, extra_inputs=()):
    """Audit once and seal a shared snapshot for distinct ordered stage plans."""
    config = generate_manifest.load_json(config_path)
    manifest, audit, graph = generate_manifest.analyze_snapshot(root, config)
    if not audit["staticPassed"] or not audit["allPhysicalSourcesMapped"]:
        raise ValueError("Physical source audit failed: " + str(audit["errors"]))
    names = [row.get("stage") for row in stages]
    if not names or len(set(names)) != len(names) or any(
            not isinstance(name, str) or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", name) for name in names):
        raise ValueError("Stage IDs must be distinct safe names")
    plans = []
    for row in stages:
        depth, library = row.get("depth"), row.get("library")
        targets = row.get("targets")
        if sum(value is not None for value in (depth, library, targets)) != 1:
            raise ValueError("Each stage must select one library, depth or target list")
        if targets is None:
            frontier, count = plan(root, manifest, depth, config["depths"], library, graph=graph)
        else:
            if not isinstance(targets, list) or not targets or any(
                    not isinstance(name, str) or name.removeprefix("+") not in graph for name in targets):
                raise ValueError("Explicit targets must belong to the audited physical manifest")
            frontier = list(dict.fromkeys(name.removeprefix("+") for name in targets))
            count = len(frontier)
        plans.append({"stage": row["stage"], "depth": depth, "library": library,
                      "moduleCount": count, "frontier": frontier})
    inputs = [Path(config_path).resolve().relative_to(root).as_posix(),
              Path(__file__).resolve().relative_to(root).as_posix(),
              Path(generate_manifest.__file__).resolve().relative_to(root).as_posix(), *extra_inputs]
    inputs += [name for name in (".github/scripts/library-build.sh",
                               ".github/scripts/publication/public_ci.py",
                               ".github/scripts/publication/cache_restore.py") if (root / name).is_file()]
    # The source hash map from the audit is authoritative; reject edits after it.
    before = snapshot(root, manifest, config, inputs)
    expected = audit["sourceSha256"] | audit["configurationSha256"]
    physical = {path: sha for path, sha in before.items() if path.endswith(".lean")}
    if physical != audit["sourceSha256"] or any(before.get(path) != sha for path, sha in expected.items()):
        raise ValueError("Source/configuration changed during planning")
    output.mkdir(parents=True, exist_ok=False)
    shared = {"schemaVersion": 2, "config": inputs[0], "inputs": sorted(set(inputs)),
              "files": before, "plans": plans}
    write_json(output / "snapshot.json", shared)
    reference = {"path": "snapshot.json", "sha256": digest(output / "snapshot.json")}
    for row in plans:
        receipt = dict(row, schemaVersion=2, snapshot=reference, planOnly=True, passed=False,
                       exitCode=0, sourceConfigUnchanged=True,
                       startedUTC=datetime.now(timezone.utc).isoformat(),
                       command=["lake", "--wfail", "--no-ansi", "build",
                                *("+" + name for name in row["frontier"])])
        write_json(output / (row["stage"] + ".json"), receipt)
    return plans


def load_plan(root, path, stage=None):
    """Check a fresh plan, its shared policy and the complete physical inventory."""
    path = path.resolve()
    receipt = generate_manifest.load_json(path)
    if (receipt.get("schemaVersion") != 2 or receipt.get("planOnly") is not True
            or receipt.get("exitCode") != 0 or receipt.get("passed") is not False):
        raise ValueError("Invalid plan receipt")
    if stage is not None and receipt["stage"] != stage:
        raise ValueError("Plan stage ID mismatch")
    reference = receipt["snapshot"]
    shared_path = contained(path.parent, reference["path"])
    if digest(shared_path) != reference["sha256"]:
        raise ValueError("Shared snapshot digest mismatch")
    shared = generate_manifest.load_json(shared_path)
    matching = [row for row in shared["plans"] if row["stage"] == receipt["stage"]]
    if len(matching) != 1 or any(receipt.get(key) != value for key, value in matching[0].items()):
        raise ValueError("Plan selector/frontier differs from its sealed snapshot")
    config = generate_manifest.load_json(contained(root, shared["config"]))
    if snapshot(root, {}, config, shared["inputs"]) != shared["files"]:
        raise ValueError("Source/configuration or physical inventory changed after planning")
    return receipt, shared


def read_command_usage(path):
    """Read command measurements without treating them as build evidence."""
    if path is None:
        return None
    try:
        elapsed, user, system, *peak = path.read_text(encoding="utf-8").split()
        elapsed, user, system = (float(value.replace(",", ".")) for value in (elapsed, user, system))
        peak_kib = int(peak[0]) if peak else None
    except (OSError, UnicodeError, ValueError):
        return None
    if len(peak) > 1 or (peak_kib is not None and peak_kib < 0):
        return None
    if any(value < 0 or not math.isfinite(value) for value in (elapsed, user, system)):
        return None
    return {"elapsedSeconds": elapsed, "userCPUSeconds": user,
            "systemCPUSeconds": system,
            "peakRSSBytes": None if peak_kib is None else peak_kib * 1024,
            "memoryScope": "unavailable" if peak_kib is None else
            "largest RSS in the Lake command and its waited children"}


def result_record(root, plan_path, stage, output, exit_code=None, command_executed=False,
                  command_usage=None):
    """Keep actual shell execution evidence separate from immutable plan evidence."""
    if exit_code is None:
        if output.exists():
            raise ValueError("Result exists; choose a fresh stage directory")
        receipt, _ = load_plan(root, plan_path, stage)
        result = {"schemaVersion": 1, "stage": stage, "passed": False, "state": "running",
                  "actualCommand": None, "commandExecuted": False,
                  "plannedCommand": (["lake", "--wfail", "--no-ansi", "build",
                                    *("+" + name for name in receipt["frontier"])]
                                     if receipt["frontier"] else None),
                  "planDigest": digest(plan_path), "sourceSnapshotDigest": receipt["snapshot"]["sha256"],
                  "startedUTC": datetime.now(timezone.utc).isoformat(),
                  "startedMonotonic": time.monotonic(), "exitCode": None,
                  "compilerExecutions": None, "commandResources": None}
        write_json(output, result)
        for name in receipt["frontier"]:
            print("+" + name)
        return 0
    result = generate_manifest.load_json(output)
    if result["stage"] != stage or result["state"] != "running":
        raise ValueError("Result is not the matching active stage")
    unchanged = False
    try:
        if result["planDigest"] != digest(plan_path):
            raise ValueError("Plan changed during execution")
        receipt, _ = load_plan(root, plan_path, stage)
        unchanged = receipt["snapshot"]["sha256"] == result["sourceSnapshotDigest"]
    except (ValueError, OSError) as error:
        result["error"] = str(error)
    code = exit_code if exit_code != 0 else (0 if unchanged else 1)
    if code == 0 and result["plannedCommand"] is not None and not command_executed:
        code = 1
        result["error"] = "A selected nonempty stage never executed its command"
    result.update(exitCode=code, actualExitCode=exit_code, sourceConfigUnchanged=unchanged,
                  commandExecuted=command_executed,
                  actualCommand=result["plannedCommand"] if command_executed else None,
                  commandResources=read_command_usage(command_usage) if command_executed else None,
                  passed=code == 0, state="complete" if code == 0 else "partial",
                  finishedUTC=datetime.now(timezone.utc).isoformat(),
                  elapsedSeconds=round(time.monotonic() - result.pop("startedMonotonic"), 3))
    write_json(output, result)
    return code


def finish_group(root, shared_path, output):
    shared = generate_manifest.load_json(shared_path)
    complete, failed, missing = [], [], []
    for row in shared["plans"]:
        path = output.parent / (row["stage"] + "-result.json")
        if not path.is_file():
            missing.append(row["stage"])
            continue
        result = generate_manifest.load_json(path)
        plan_path = shared_path.parent / (row["stage"] + ".json")
        if (result.get("stage") == row["stage"] and result.get("state") == "complete"
                and result.get("passed") is True and result.get("exitCode") == 0
                and result.get("sourceSnapshotDigest") == digest(shared_path)
                and result.get("planDigest") == digest(plan_path)):
            complete.append(row["stage"])
        else:
            failed.append(row["stage"])
    unchanged, error = False, None
    try:
        load_plan(root, shared_path.parent / (shared["plans"][-1]["stage"] + ".json"))
        unchanged = True
    except (ValueError, OSError) as problem:
        error = str(problem)
    passed = not failed and not missing and unchanged
    write_json(output, {"state": "complete" if passed else "partial", "passed": passed,
        "completedStages": complete, "failedStages": failed, "unexecutedStages": missing,
        "sourceConfigUnchanged": unchanged, "sourceSnapshotDigest": digest(shared_path),
        "actualExitCode": 0 if passed else 1, "error": error,
        "finishedUTC": datetime.now(timezone.utc).isoformat()})
    return 0 if passed else 1


def cache_state(root, stage, output):
    if not stage or not re.fullmatch(r"[a-z0-9][a-z0-9-]*", stage):
        raise ValueError("Invalid cache stage")
    result = {}
    for suffix in ("checkpoint", "result"):
        path = output.parent / (stage + "-" + suffix + ".json")
        if path.is_file():
            result = generate_manifest.load_json(path)
            break
    complete = os.environ["BUILD_OUTCOME"] == "success"
    if complete and result.get("passed") is not True:
        raise ValueError("A complete cache needs a successful actual build receipt")
    key = os.environ["COMPLETE_CACHE_KEY" if complete else "PARTIAL_CACHE_KEY"]
    if os.environ["PARTIAL_CACHE_KEY"].startswith(os.environ["COMPLETE_CACHE_KEY"]):
        raise ValueError("Partial cache must use a separate key namespace")
    state = {"state": "complete" if complete else "partial", "stage": stage,
             "sourceCommit": os.environ["GITHUB_SHA"],
             "sourceSnapshotDigest": result.get("sourceSnapshotDigest"),
             "configDigest": hashlib.sha256(json.dumps({name: digest(root / name) for name in
                 ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}, sort_keys=True).encode()).hexdigest(),
             "completedStages": result.get("completedStages", [stage] if complete else []),
             "actualExitCode": result.get("actualExitCode", result.get("exitCode")),
             "selectedSaveKey": key, "restoredCacheKey": os.environ.get("RESTORED_CACHE_KEY", ""),
             "saveConfirmed": False}
    restore_plan = output.parent / (stage + "-cache-plan.json")
    if restore_plan.is_file():
        sys.path.insert(0, str(root / ".github/scripts/publication"))
        from cache_restore import classify
        state["restoreMatch"] = classify(generate_manifest.load_json(restore_plan), state["restoredCacheKey"])
    write_json(output, state)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            stream.write("key=" + key + "\n")
    return 0


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=HERE.parents[1])
    selection = parser.add_mutually_exclusive_group(required=True)
    selection.add_argument("--depth", type=int, choices=(1, 2, 3))
    selection.add_argument("--library", help="Library or sublibrary prefix below Nyll")
    selection.add_argument("--libraries-file", type=Path, help="JSON array of distinct stage/library records")
    selection.add_argument("--use-plan", type=Path, help="Start/finalize a shell stage from a sealed plan")
    selection.add_argument("--finish-group", type=Path, help="Finalize a shared checkpoint snapshot")
    selection.add_argument("--targets", nargs="+", help="Explicit audited local module targets")
    selection.add_argument("--cache-state", action="store_true", help="Record complete/partial cache selection")
    parser.add_argument("--stage", help="Stable stage ID")
    parser.add_argument("--exit-code", type=int, help="Finalize the actual shell result")
    parser.add_argument("--command-executed", action="store_true")
    parser.add_argument("--command-usage", type=Path, help="Optional timing output for an actual stage")
    parser.add_argument("--config", type=Path, default=HERE / "manifest-config.json")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--plan-only", action="store_true")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    if args.cache_state:
        return cache_state(root, args.stage, args.output)
    if args.finish_group:
        return finish_group(root, args.finish_group, args.output)
    if args.use_plan:
        if not args.stage:
            parser.error("--use-plan requires --stage")
        return result_record(root, args.use_plan, args.stage, args.output,
                             args.exit_code, args.command_executed, args.command_usage)
    if args.libraries_file:
        if not args.plan_only:
            parser.error("--libraries-file requires --plan-only; the guarded shell executes each stage")
        stages = generate_manifest.load_json(args.libraries_file)
        plan_bundle(root, args.config, stages, args.output,
                    extra_inputs=[args.libraries_file.resolve().relative_to(root).as_posix()])
        return 0
    if args.plan_only:
        stage = args.stage or ("depth" + str(args.depth) if args.depth is not None
                               else "library-" + args.library.lower().replace(".", "-") if args.library else "targets")
        plan_bundle(root, args.config, [{"stage": stage, "depth": args.depth,
                                       "library": args.library, "targets": args.targets}],
                    args.output)
        # Keep the established single-stage receipt path as well as its stable ID.
        (args.output / "receipt.json").write_bytes((args.output / (stage + ".json")).read_bytes())
        return 0
    if args.targets:
        parser.error("--targets requires --plan-only")
    config = generate_manifest.load_json(args.config)
    manifest, audit, graph = generate_manifest.analyze_snapshot(root, config)
    if not audit["staticPassed"]:
        raise ValueError("Physical source audit failed: " + str(audit["errors"]))
    frontier, count = plan(root, manifest, args.depth, config["depths"], args.library, graph=graph)
    command = ["lake", "--no-ansi", "--rehash", "--wfail", "build",
               *("+" + name for name in frontier)]
    args.output.mkdir(parents=True, exist_ok=False)
    before = snapshot(root, manifest, config, [args.config.resolve().relative_to(root).as_posix()])
    receipt = {"depth": args.depth, "library": args.library, "moduleCount": count, "frontier": frontier,
               "command": command, "sourceConfigSHA256": before, "passed": False,
               "startedUTC": datetime.now(timezone.utc).isoformat(), "planOnly": args.plan_only}
    code, start = 1, time.monotonic()
    try:
        if args.plan_only or not frontier:
            code = 0
        else:
            environment = dict(os.environ, LEAN_NUM_THREADS="1")
            environment.pop("LEAN_PATH", None)
            environment.pop("LEAN_SYSROOT", None)
            with (args.output / "build.log").open("wb") as log:
                process = subprocess.Popen(command, cwd=root, env=environment,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
                def stream():
                    for line in iter(process.stdout.readline, b""):
                        log.write(line)
                        log.flush()
                        print(line.decode(errors="replace"), end="", flush=True)
                worker = threading.Thread(target=stream)
                worker.start()
                try:
                    code = process.wait(timeout=300 * 60)
                except subprocess.TimeoutExpired:
                    receipt["timeoutSeconds"] = 300 * 60
                    os.killpg(process.pid, signal.SIGTERM)
                    try:
                        process.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
                    code = 124
                finally:
                    worker.join()
        receipt["sourceConfigUnchanged"] = snapshot(root, manifest, config, [args.config.resolve().relative_to(root).as_posix()]) == before
        receipt["passed"] = code == 0 and receipt["sourceConfigUnchanged"] and not args.plan_only
        if not receipt["sourceConfigUnchanged"]:
            code = 1
    finally:
        receipt.update(exitCode=code, elapsedSeconds=round(time.monotonic() - start, 3))
        (args.output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps({k: receipt[k] for k in
              ("depth", "library", "moduleCount", "passed", "planOnly", "exitCode", "elapsedSeconds")}))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
