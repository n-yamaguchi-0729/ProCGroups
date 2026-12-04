#!/usr/bin/env python3
"""Compare NanoDa thread counts on one sealed export; never issue a verification PASS.

Copyright (c) 2026 Naganori Yamaguchi. Apache-2.0.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
https://github.com/n-yamaguchi-0729
"""
import argparse
import os
from pathlib import Path
import shutil
import signal
import subprocess
import time

import verify


def inputs(checks, checkout, binary):
    """Require successful sealed proof evidence and the identical pinned checker binary."""
    final_path, provenance_path = checks / "final.json", checks / "inputs.json"
    final = verify.read_json(final_path)
    phase = final.get("phase")
    verify.require(phase in ("proof", "full") and final.get("phasePassed") is True
                   and final.get("exitCode") == 0, "Benchmark requires a successful proof phase")
    verify.require(verify.digest(provenance_path) == final.get("inputsSha256"), "Input receipt changed")
    provenance = verify.read_json(provenance_path)
    verify.require(provenance["nanoda"]["commit"] == verify.NANODA_COMMIT
                   and provenance["exporter"]["commit"] == verify.EXPORT_COMMIT, "Checker pins changed")
    stages = final["stages"]
    verify.require([row["stage"] for row in stages] == verify.PHASE_STAGES[phase], "Incomplete proof evidence")
    paths = [final_path, provenance_path]
    receipts = {}
    for row in stages:
        path = checks / (row["stage"] + ".json")
        verify.require(row["passed"] is True and verify.digest(path) == row["sha256"], "Stage receipt changed")
        receipt = verify.read_json(path)
        verify.require(receipt["passed"] is True and receipt["exitCode"] == 0, "Unsuccessful proof stage")
        receipts[row["stage"]] = receipt
        paths.append(path)
    original = receipts["nanoda"]
    checker = original["checker"]
    exported = checks / "selected.ndjson"
    verify.require(checker["commit"] == verify.NANODA_COMMIT
                   and verify.digest(exported) == checker["exportSha256"]
                   and exported.stat().st_size == checker["exportBytes"], "Sealed export changed")
    count = checker["selectedDeclarations"]
    verify.require(type(count) is int and count > 0 and count == final["safeSelectedDeclarations"]
                   and receipts["coverage"]["validation"]["selectedRootCount"] == count
                   and receipts["coverage"]["validation"]["completeSafeUnion"] is True
                   and original["validation"]["strictThreeAxioms"] is True, "Invalid safe-union evidence")
    verify.require(binary.is_file() and os.access(binary, os.X_OK) and binary.is_relative_to(checkout),
                   "Checker binary must be executable inside its pinned checkout")
    verify.git_identity(checkout, verify.NANODA_COMMIT)
    expected_binary = provenance["fileSha256"][original["command"][0]]
    verify.require(verify.digest(binary) == expected_binary, "Benchmark checker differs from the verified binary")
    paths += [exported, binary, Path(__file__).resolve(), Path(verify.__file__).resolve()]
    baseline = {str(path): verify.digest(path) for path in paths}
    return exported, count, provenance, baseline


def resources(path):
    """Record resource scopes separately; cgroup peaks are cumulative, never subtracted."""
    cgroup = Path("/sys/fs/cgroup")
    values = {}
    for name in ("cpu.max", "memory.max", "memory.current", "memory.peak", "memory.events"):
        try:
            values[name] = (cgroup / name).read_text().strip()
        except OSError:
            values[name] = None
    memory = {}
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            key, value = line.split(":", 1)
            if key in ("MemAvailable", "SwapTotal", "SwapFree"):
                memory[key] = value.strip()
    except OSError:
        pass
    return {"logicalCPUs": os.cpu_count(),
            "allowedCPUs": sorted(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else None,
            "hostMemory": memory, "freeDiskBytes": shutil.disk_usage(path).free,
            "cgroupMountRoot": values,
            "memoryScope": "host meminfo and cgroup mount root; may include other processes"}


def run(args):
    checks, checkout, binary = args.checks.resolve(), args.nanoda_checkout.resolve(), args.nanoda_binary.resolve()
    verify.require(set(args.order) == {1, 2}, "A comparison must include both thread counts")
    verify.require(args.timeout_seconds > 0, "Timeout must be positive")
    output = args.output.resolve()
    verify.require(not output.exists(), "Choose a fresh benchmark output directory")
    exported, count, provenance, baseline = inputs(checks, checkout, binary)
    output.mkdir(parents=True)
    report = {"experimentOnly": True, "officialVerification": False, "comparisonComplete": False,
              "sourceCommit": provenance["sourceCommit"], "checkerCommit": verify.NANODA_COMMIT,
              "exportSha256": baseline[str(exported)], "exportBytes": exported.stat().st_size,
              "selectedDeclarations": count, "order": args.order, "inputSha256": baseline, "runs": []}

    def guard():
        verify.git_identity(checkout, verify.NANODA_COMMIT)
        verify.require({path: verify.digest(Path(path)) for path in baseline} == baseline,
                       "Benchmark inputs changed")

    code = 1
    try:
        for number, threads in enumerate(args.order, 1):
            guard()
            directory = output / f"run-{number:02d}-threads-{threads}"
            directory.mkdir()
            config_path, log = directory / "config.json", directory / "nanoda.log"
            verify.write_json(config_path, verify.nanoda_config(exported, threads))
            config_hash = verify.digest(config_path)
            row = {"threads": threads, "startedUTC": verify.utc(), "exitCode": None,
                   "command": [str(binary), str(config_path)],
                   "configSha256": config_hash, "resourcesBefore": resources(exported.parent)}
            report["runs"].append(row)
            proc = None
            previous = signal.getsignal(signal.SIGALRM)

            def deadline(_signal, _frame):
                raise TimeoutError("NanoDa benchmark command exceeded its deadline")

            try:
                signal.signal(signal.SIGALRM, deadline)
                signal.alarm(args.timeout_seconds)
                start = time.monotonic()
                with log.open("wb") as stream:
                    proc = subprocess.Popen(row["command"], cwd=checkout,
                                            stdout=stream, stderr=subprocess.STDOUT, start_new_session=True)
                    row["commandResources"] = verify.wait_command(proc, "nanoda benchmark", log, start)
                row["exitCode"] = proc.returncode
                verify.require(proc.returncode == 0, "NanoDa benchmark command failed")
                row["validation"] = verify.check_nanoda_output(log, count)
                guard()
                verify.require(verify.digest(config_path) == config_hash, "Benchmark configuration changed")
            except BaseException as error:
                row.update(error=str(error), timedOut=isinstance(error, TimeoutError))
                raise
            finally:
                signal.alarm(0)
                signal.signal(signal.SIGALRM, previous)
                if proc is not None and proc.returncode is None:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                row.update(finishedUTC=verify.utc(), resourcesAfter=resources(exported.parent))
                verify.write_json(directory / "result.json", row)
        report["comparisonComplete"] = True
        code = 0
    except BaseException as error:
        report["error"] = str(error)
    finally:
        report.update(exitCode=code, finishedUTC=verify.utc(),
                      note="Experimental measurements cannot resume or replace a formal verification phase.")
        verify.write_json(output / "benchmark.json", report)
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("checks", "nanoda-checkout", "nanoda-binary", "output"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--order", nargs="+", type=int, choices=(1, 2), default=[1, 2])
    parser.add_argument("--timeout-seconds", type=int, default=18000)
    return run(parser.parse_args())


if __name__ == "__main__":
    raise SystemExit(main())
