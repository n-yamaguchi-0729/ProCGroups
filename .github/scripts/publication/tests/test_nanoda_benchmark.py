"""Exercise benchmark evidence and orchestration with a tiny fake checker, never Lean/NanoDa."""
from argparse import Namespace
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verification"))
import benchmark_nanoda
import verify


class NanoDaBenchmarkTests(unittest.TestCase):
    def setUp(self):
        scratch = Path.cwd() / "tmp/cft-ci-tests"
        scratch.mkdir(parents=True, exist_ok=True)
        self.temp = tempfile.TemporaryDirectory(dir=scratch)
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()

    def fixture(self, message="Checked 2 declarations with no errors"):
        checks, checkout = self.root / "checks", self.root / "checker"
        checks.mkdir()
        checkout.mkdir()
        binary = checkout / "fake-checker"
        binary.write_text("#!" + sys.executable + "\nprint(" + repr(message) + ")\n")
        binary.chmod(0o755)
        exported = checks / "selected.ndjson"
        exported.write_bytes(b"fixture export for a fake checker")
        inputs = {"sourceCommit": "a" * 40, "nanoda": {"commit": verify.NANODA_COMMIT},
                  "exporter": {"commit": verify.EXPORT_COMMIT},
                  "fileSha256": {str(binary): verify.digest(binary)}}
        verify.write_json(checks / "inputs.json", inputs)
        stages = []
        for stage in verify.PHASE_STAGES["proof"]:
            receipt = {"stage": stage, "passed": True, "exitCode": 0}
            if stage == "coverage":
                receipt["validation"] = {"selectedRootCount": 2, "completeSafeUnion": True}
            if stage == "nanoda":
                receipt.update(command=[str(binary), "config.json"],
                    validation={"strictThreeAxioms": True},
                    checker={"commit": verify.NANODA_COMMIT, "exportSha256": verify.digest(exported),
                             "exportBytes": exported.stat().st_size, "selectedDeclarations": 2})
            path = checks / (stage + ".json")
            verify.write_json(path, receipt)
            stages.append({"stage": stage, "passed": True, "sha256": verify.digest(path)})
        verify.write_json(checks / "final.json", {"phase": "proof", "phasePassed": True, "exitCode": 0,
            "stages": stages, "safeSelectedDeclarations": 2, "inputsSha256": verify.digest(checks / "inputs.json")})
        return Namespace(checks=checks, nanoda_checkout=checkout, nanoda_binary=binary,
                         output=self.root / "benchmark", order=[1, 2], timeout_seconds=5)

    def test_same_export_and_binary_are_measured_without_issuing_a_verification_pass(self):
        args = self.fixture()
        with patch.object(verify, "git_identity", return_value={}):
            self.assertEqual(benchmark_nanoda.run(args), 0)
        report = json.loads((args.output / "benchmark.json").read_text())
        self.assertTrue(report["comparisonComplete"])
        self.assertFalse(report["officialVerification"])
        self.assertNotIn("passed", report)
        self.assertEqual([row["threads"] for row in report["runs"]], [1, 2])
        for index, threads in enumerate((1, 2), 1):
            config = json.loads((args.output / f"run-{index:02d}-threads-{threads}/config.json").read_text())
            self.assertEqual(config["num_threads"], threads)
            self.assertEqual(config["permitted_axioms"], sorted(verify.ALLOWED))
            self.assertFalse(config["unsafe_permit_all_axioms"])
            self.assertEqual(config["export_file_path"], str(args.checks / "selected.ndjson"))

    def test_modified_export_is_rejected_before_launch(self):
        args = self.fixture()
        (args.checks / "selected.ndjson").write_bytes(b"changed")
        with patch.object(verify, "git_identity", return_value={}), \
             patch.object(benchmark_nanoda.subprocess, "Popen", side_effect=AssertionError("launched")):
            with self.assertRaisesRegex(verify.VerificationError, "Sealed export changed"):
                benchmark_nanoda.run(args)
        self.assertFalse(args.output.exists())

    def test_skipped_declarations_stop_the_experiment(self):
        args = self.fixture("Checked 2 declarations with no errors\nskipping something")
        with patch.object(verify, "git_identity", return_value={}):
            self.assertEqual(benchmark_nanoda.run(args), 1)
        report = json.loads((args.output / "benchmark.json").read_text())
        self.assertFalse(report["comparisonComplete"])
        self.assertEqual(len(report["runs"]), 1)
        self.assertIn("skipped", report["error"])

    def test_thread_count_never_relaxes_checker_policy(self):
        for threads in (1, 2):
            config = verify.nanoda_config(Path("sealed.ndjson"), threads)
            self.assertTrue(config["unpermitted_axiom_hard_error"])
            self.assertTrue(config["unknown_pp_declar_hard_error"])
        with self.assertRaises(verify.VerificationError):
            verify.nanoda_config(Path("sealed.ndjson"), 3)


if __name__ == "__main__":
    unittest.main()
