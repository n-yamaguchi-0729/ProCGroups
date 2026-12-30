"""Check the public package, plan closed scopes, and reconcile full receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import os
import subprocess
import sys

from scope import generate_manifest, proof_groups, pure_imports

CONFIG = Path(".github/scripts/proof-manifest-config.json")
STAGES = ["build", "inventory", "selection", "export", "coverage", "nanoda", "replay"]

def require(result, error):
    if not result:
        raise ValueError(error)

def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True) + "\n", encoding="utf8")

def plan(root, directory):
    directory.mkdir(parents=True, exist_ok=True)
    config = generate_manifest.load_json(root / CONFIG)
    manifest, report = generate_manifest.analyze(root, config)
    write(directory / "audit.json", report)
    require(report["staticPassed"] and report["allPhysicalSourcesMapped"], str(report["errors"][:12]))
    write(directory / "modules.json", manifest)
    groups = proof_groups(root, manifest, config)
    checked = set().union(*(g["moduleRows"] for g in groups.values()))
    rows = manifest["moduleRows"]
    omitted = set(rows) - checked
    # Only files consisting exclusively of module/import commands may be peeled.
    # The full package is built and rehashed separately, including those files.
    for name in omitted:
        imports = pure_imports((root / rows[name]["path"]).read_text(encoding="utf8"))
        require(imports and set(imports) <= set(rows), "Uncovered source " + name)
    require(checked and checked <= set(rows), "Invalid proof coverage")
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    info = {"commit": commit, "sourceDigest": digest(report["sourceSha256"]),
            "configurationDigest": digest(report["configurationSha256"]),
            "fileCount": len(rows), "importsOnly": sorted(omitted),
            "groups": {k: digest(v) for k, v in groups.items()}}
    write(directory / "plan.json", info)
    print("Checked", len(rows), "physical modules.", len(omitted), "import-only entry files.")
    matrix = {"shard": list(groups)}
    print(json.dumps(matrix))
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print("matrix=" + json.dumps(matrix, separators=(",", ":")), file=output)
    return info

def verify_receipt(path, shard, expected):
    get = generate_manifest.load_json
    final = get(path / "final.json")
    require(final.get("exitCode") == 0 and final.get("fullPassed") is True and
            final.get("passed") is True and final.get("phasePassed") is True and
            final.get("phase") == "full" and final.get("status") == "finished",
            "Incomplete verification for " + shard)
    require(final["sourceCommit"] == expected["commit"] and final["shard"] == shard,
            "Stale checkout or shard " + shard)
    require(final["requiredStages"] == STAGES and [r["stage"] for r in final["stages"]] == STAGES,
            "Verification stages differ for " + shard)
    require(final["safeSelectedDeclarations"] > 0, "No safe declarations")
    require(digest(get(path / "scope.json")) == expected["groups"][shard], "Wrong scope " + shard)
    for row in final["stages"]:
        receipt = path / (row["stage"] + ".json")
        require(row["passed"] is True and generate_manifest.sha256(receipt) == row["sha256"],
                "Invalid stage receipt for " + row["stage"])
        detail = get(receipt)
        require(detail["passed"] is True and detail["exitCode"] == 0,
                "Failed stage " + row["stage"])
    return final["safeSelectedDeclarations"]

def reconcile(directory, receipts):
    plan_info = generate_manifest.load_json(directory / "plan.json")
    found = {p.parent.name for p in receipts.glob("*/final.json")}
    require(found == set(plan_info["groups"]), "Unexpected or missing receipts: " +
            repr(sorted(found.symmetric_difference(plan_info["groups"]))))
    counts = {label: verify_receipt(receipts / label, label, plan_info) for label in sorted(found)}
    require(counts, "No full verification evidence")
    write(directory / "completed.json", {**plan_info, "safeRootCountsWithOverlap": counts})
    print("Full verification receipts matched for", len(counts), "groups at", plan_info["commit"])

def check_packages(root):
    lock = generate_manifest.load_json(root / "lake-manifest.json")
    for dep in lock["packages"]:
        directory = root / lock["packagesDir"] / dep["name"]
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=directory, text=True).strip()
        require(Path(git("rev-parse", "--show-toplevel")).resolve() == directory.resolve(),
                "Dependency checkout missing: " + dep["name"])
        require(git("rev-parse", "HEAD") == dep["rev"] and not git("status", "--porcelain", "--untracked-files=no"),
                "Unexpected dependency checkout: " + dep["name"])
    print("All dependency revisions match the Lake manifest.")

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=("plan", "packages", "finish"))
    ap.add_argument("--directory", type=Path, default=Path("tmp/evidence"))
    ap.add_argument("--receipts", type=Path)
    args = ap.parse_args()
    if args.action == "packages":
        check_packages(Path.cwd())
    else:
        plan(Path.cwd(), args.directory)
        if args.action == "finish":
            reconcile(args.directory, args.receipts)
