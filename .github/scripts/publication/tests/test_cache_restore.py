"""Checkpoint preference never confuses a partial cache or prefix hit with completion."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import cache_restore


class CacheRestoreTests(unittest.TestCase):
    def plan(self, **options):
        return cache_restore.candidates("nyll-proof-v1", "nyll-partial-v1", "Linux", "config",
                                        "a" * 40, "123", 3, "all", **options)

    def test_predecessor_then_same_checkpoint_on_earlier_attempts_then_broad_candidates(self):
        plan = self.plan(predecessor="depth3-anabelian")
        candidates = plan["candidates"]
        self.assertEqual([row["scope"] for row in candidates[:5]], ["same-attempt-predecessor",
            "earlier-attempt-checkpoint", "earlier-attempt-checkpoint",
            "earlier-attempt-predecessor", "earlier-attempt-predecessor"])
        self.assertTrue(candidates[0]["key"].endswith("-123-3-depth3-anabelian"))
        self.assertTrue(candidates[1]["key"].endswith("-123-2-all"))
        self.assertTrue(candidates[2]["key"].endswith("-123-1-all"))
        self.assertEqual([row["scope"] for row in candidates[-4:]], ["same-source-complete",
            "compatible-complete", "same-source-partial", "compatible-partial"])

    def test_verification_prefers_all_and_excludes_partial_namespaces(self):
        plan = self.plan(include_partial=False)
        self.assertTrue(plan["primary"].endswith("-123-3-all"))
        self.assertTrue(plan["candidates"][0]["key"].endswith("-123-2-all"))
        self.assertFalse(any("partial" in row["key"] for row in plan["candidates"]))

    def test_only_exact_equality_confirms_a_checkpoint(self):
        plan = self.plan(predecessor="depth3-anabelian")
        exact = plan["expectedPredecessor"]
        self.assertTrue(cache_restore.classify(plan, exact)["exactCheckpoint"])
        self.assertFalse(cache_restore.classify(plan, exact + "-other")["exactCheckpoint"])
        self.assertTrue(cache_restore.classify(plan, "")["coldFallback"])
        with self.assertRaises(ValueError):
            cache_restore.classify(plan, "unrequested-cache")

    def test_attempt_one_never_invents_a_previous_attempt(self):
        plan = cache_restore.candidates("proof", "partial", "Linux", "config", "a" * 40,
                                         "123", 1, "all")
        self.assertFalse(any(row["exactPreferred"] for row in plan["candidates"]))

    def test_overlapping_partial_namespace_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "separate namespace"):
            cache_restore.candidates("proof", "proof-partial", "Linux", "config", "a" * 40,
                                      "123", 1, "all")


if __name__ == "__main__":
    unittest.main()
