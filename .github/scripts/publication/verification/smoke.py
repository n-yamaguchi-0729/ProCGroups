"""Run a real theorem through all checkers. Require rejection of an extra axiom."""
import json, os, subprocess as sp, sys, tempfile
from pathlib import Path
from verify import nanoda_config, check_nanoda_output, export_coverage, LEAN_COMMIT, require

HERE = Path(__file__).resolve().parent
tools = Path(sys.argv[1]).resolve()
prefix = Path(sp.check_output(["lean", "--print-prefix"], text=True).strip())
lean = [str(prefix / "bin/lean"), "-j1", "-s65536", "-DautoImplicit=false"]
require(LEAN_COMMIT in sp.check_output(lean + ["--version"], text=True), "Unexpected Lean version")
with tempfile.TemporaryDirectory(prefix="lean-roundtrip-") as tmp:
    root = Path(tmp)
    env = dict(os.environ, LEAN_SYSROOT=str(prefix),
               LEAN_PATH=os.pathsep.join([tmp, str(tools / "lean4export/.lake/build/lib/lean")]))
    def run(args, ok=True):
        r = sp.run(args, cwd=tmp, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        require((r.returncode == 0) == ok, r.stdout[-2400:])
        return r.stdout
    (root / "Positive.lean").write_text("""import Init
namespace RoundTrip
theorem accepted (p q : Prop) (h : p ↔ q) (e : Nonempty Nat) :
    Quot.mk (fun _ _ : Nat => True) (Classical.choice e) = Quot.mk (fun _ _ : Nat => True) 0 ∧ p = q :=
  ⟨Quot.sound trivial, propext h⟩
end RoundTrip
""")
    (root / "Negative.lean").write_text("import Init\naxiom extraPremise : False\ntheorem rejected : False := extraPremise\n")
    for mod, good, name in [("Positive", True, "RoundTrip.accepted"), ("Negative", False, "rejected")]:
        run(lean + ["-o", mod+".olean", mod+".lean"])
        (root / "inputs.json").write_text(json.dumps({"roots": [mod], "moduleRows": {
            mod: {"path": mod+".lean", "owner": "Control"}}}))
        run(lean + ["--run", str(HERE/"Inventory.lean"), "inputs.json", mod], good)
        report = json.loads((root/mod/"summary.json").read_text())
        require(report["auditPassed"] == good and report["moduleCoverageExact"], "Incorrect axiom policy")
        if good:
            replay = run(lean + ["--run", str(HERE/"ReplayKernel.lean"), mod])
            require(any(json.loads(line).get("result") == "PASS" for line in replay.splitlines()
                        if line.startswith("{")), "Replay missing completion record")
        source = root / "input.ndjson"
        (root / "names").write_text(name + "\n")
        with source.open("wb") as output:
            sp.run(lean + ["--run", str(HERE/"ExportSelected.lean"), "names", mod],
                   check=True, cwd=tmp, env=env, stdout=output)
        inventory = {row["name"]: row for row in map(json.loads,(root/mod/"declarations.jsonl").read_text().splitlines())}
        evidence = export_coverage(source, inventory, [name])
        require(evidence["allSelectedPresent"] and bool(evidence["unexpectedAxiomNameParts"]) != good,
                "Unexpected export or axiom set")
        (root/"nano.json").write_text(json.dumps(nanoda_config(source, 1)))
        log = run([str(tools/"nanoda_lib/target/release/nanoda_bin"), "nano.json"], good)
        if good:
            (root/"nano.log").write_text(log)
            print(check_nanoda_output(root/"nano.log",1))
        else:
            require("unpermitted axiom" in log and "extraPremise" in log, "Wrong negative control")
    print("Lean, declaration inventory, export, NanoDa and replay controls passed.")
