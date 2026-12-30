"""Regression tests for false alarms, incomplete verification and stale receipts."""
import tempfile
import unittest
from pathlib import Path
from check_release import STAGES, digest, generate_manifest as gm, reconcile, write
from scope import proof_groups

class Guards(unittest.TestCase):
    def test_commands(self):
        for text in ["def constant := 1", "example := (constant P X).obj U", "constant P X", "  constant π (𝟙 X) (K) U x := by",
                     "/- axiom a : False -/\nexample := \"sorry\""]:
            code = gm.mask_noncode(text)
            self.assertFalse(gm.CONSTANT_COMMAND.search(code) or gm.FORBIDDEN.search(code))
        for text in ["constant fake : False", "private constant t : Nat", "constant bad (n : Nat) : False", "axiom t : False",
                     "theorem t : False := by sorry", "example : False := by admit", "by native_decide"]:
            self.assertTrue(gm.CONSTANT_COMMAND.search(text) or gm.FORBIDDEN.search(text))

    def setUp(self):
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        self.root = Path(td.name)

    def test_partition(self):
        rows = {}
        for name, body in {"Nyll":"public import Nyll.All","Nyll.All":"public import Nyll.One\npublic import Nyll.Two",
                           "Nyll.One":"def first := 1","Nyll.Two":"def second := 2"}.items():
            path = name + ".lean"
            (self.root/path).write_text("module\n"+body+"\n")
            rows[name] = dict(path=path,owner="Fixture")
        manifest = {"roots":["Nyll"],"moduleRows":rows}
        scopes = proof_groups(self.root, manifest, {"proofGroupSize":1})
        self.assertEqual(set().union(*(set(g["moduleRows"]) for g in scopes.values())), {"Nyll.One","Nyll.Two"})
        (self.root/"Nyll.All.lean").write_text("module\npublic import Nyll.One\n")
        with self.assertRaises(ValueError):
            proof_groups(self.root, manifest, {"proofGroupSize":1})

    def test_receipt(self):
        d = self.root/"receipts"/"check-01"
        d.mkdir(parents=True)
        scope = {"roots":["Nyll.One"]}
        write(d/"scope.json",scope)
        write(self.root/"plan.json",dict(commit="base",groups={"check-01":digest(scope)}))
        with self.assertRaises(ValueError):
            reconcile(self.root,d.parent)
        stages=[]
        for s in STAGES:
            write(d/(s+".json"),dict(passed=True,exitCode=0))
            stages.append(dict(stage=s,passed=True,sha256=gm.sha256(d/(s+".json"))))
        valid = dict(passed=True,exitCode=0,fullPassed=True,phasePassed=True,phase="full",shard=d.name,
                     sourceCommit="base",status="finished",requiredStages=STAGES,stages=stages,safeSelectedDeclarations=3)
        write(d/"final.json",valid)
        reconcile(self.root,d.parent)
        for override in [dict(sourceCommit="other"),dict(stages=stages[:-1]),dict(phase="proof"),
                         dict(exitCode=139),dict(phasePassed=False),dict(fullPassed=False)]:
            write(d/"final.json",{**valid,**override})
            with self.assertRaises(ValueError):
                reconcile(self.root,d.parent)
        write(d/"final.json",valid)
        write(d/"nanoda.json",dict(passed=False,exitCode=1))
        with self.assertRaises(ValueError):
            reconcile(self.root,d.parent)

if __name__ == "__main__":
    unittest.main()
