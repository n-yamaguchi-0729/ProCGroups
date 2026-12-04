#!/usr/bin/env python3
"""Install exact checker revisions; failures retain logs and a failed receipt."""
import argparse
from datetime import datetime, timezone
import hashlib
import os
from pathlib import Path
import subprocess
import time

import tool_artifacts
from verify import EXPORT_COMMIT, LEAN, NANODA_COMMIT, git_identity, write_json

TOOLS = {
    "lean4export": ("https://github.com/leanprover/lean4export.git", EXPORT_COMMIT),
    "nanoda_lib": ("https://github.com/ammkrn/nanoda_lib.git", NANODA_COMMIT),
}
BUILD = {
    "lean4export": ["lake", "--no-ansi", "build", "Export"],
    "nanoda_lib": ["cargo", "build", "--release", "--locked", "--bin", "nanoda_bin"],
}

def utc():
    return datetime.now(timezone.utc).isoformat()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkouts", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--restore-artifacts", type=Path,
                        help="Restore compatible checker outputs into the fresh pinned checkouts")
    parser.add_argument("--save-artifacts", type=Path,
                        help="Write checker outputs and their manifest after successful setup")
    args = parser.parse_args()
    args.checkouts = args.checkouts.resolve()
    args.output.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    receipt = {"passed": False, "startedUtc": utc(), "commands": [], "pins": TOOLS}
    code = 1

    def run(command, cwd=None):
        row = {"command": command, "cwd": str(cwd) if cwd else None, "startedUtc": utc(),
               "exitCode": None}
        receipt["commands"].append(row)
        began = time.monotonic()
        with (args.output / "setup.log").open("ab") as log:
            result = subprocess.run(command, cwd=cwd, stdout=log, stderr=subprocess.STDOUT,
                                    env=dict(os.environ, ELAN_TOOLCHAIN=LEAN, LEAN_NUM_THREADS="1", CARGO_BUILD_JOBS="1"))
        row.update(exitCode=result.returncode, completedUtc=utc(),
                   elapsedSeconds=round(time.monotonic() - began, 3))
        if result.returncode:
            raise RuntimeError("Tool setup command failed: " + repr(command))

    try:
        args.checkouts.mkdir(parents=True, exist_ok=False)
        for name, (url, commit) in TOOLS.items():
            dest = args.checkouts / name
            run(["git", "init", str(dest)])
            run(["git", "-C", str(dest), "remote", "add", "origin", url])
            run(["git", "-C", str(dest), "fetch", "--depth=1", "origin", commit])
            run(["git", "-C", str(dest), "checkout", "--detach", commit])
            git_identity(dest, commit)
        if args.restore_artifacts or args.save_artifacts:
            identity = tool_artifacts.checker_identity(args.checkouts, TOOLS, BUILD)
        if args.restore_artifacts:
            began = time.monotonic()
            restored = tool_artifacts.restore(args.checkouts, args.restore_artifacts, identity)
            receipt["artifactRestore"] = dict(restored, elapsedSeconds=round(time.monotonic() - began, 3))
        for name, command in BUILD.items():
            run(command, args.checkouts / name)
        for name, (_, commit) in TOOLS.items():
            git_identity(args.checkouts / name, commit)
        receipt["rustcVersion"] = subprocess.check_output(["rustc", "--version"], text=True).strip()
        receipt["cargoVersion"] = subprocess.check_output(["cargo", "--version"], text=True).strip()
        if args.save_artifacts:
            began = time.monotonic()
            size = tool_artifacts.save(args.checkouts, args.save_artifacts, identity)
            receipt["artifactSave"] = {"bytes": size, "elapsedSeconds": round(time.monotonic() - began, 3)}
        receipt["passed"], code = True, 0
    except Exception as error:
        receipt["error"] = str(error)
    finally:
        log = args.output / "setup.log"
        receipt.update(completedUtc=utc(), elapsedSeconds=round(time.monotonic() - start, 3),
                       exitCode=code, logSha256=hashlib.sha256(log.read_bytes()).hexdigest()
                       if log.is_file() else None)
        write_json(args.output / "setup.json", receipt)
    return code

if __name__ == "__main__":
    raise SystemExit(main())
