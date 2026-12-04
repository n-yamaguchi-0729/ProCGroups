"""Impact planning preserves old edges and never turns a leaf plan into a facade build."""
import copy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import affected_stage


def fixture():
    graph = {"Nyll.Base.Leaf": set(), "Nyll.Target.Consumer": {"Nyll.Base.Leaf"},
             "Nyll.Outside.User": {"Nyll.Target.Consumer"},
             "Nyll.Base.All": {"Nyll.Base.Leaf"}, "Nyll.Target.All": {"Nyll.Target.Consumer"},
             "Nyll.Outside.All": {"Nyll.Outside.User"},
             "Nyll.All": {"Nyll.Base.All", "Nyll.Target.All", "Nyll.Outside.All"},
             "Nyll": {"Nyll.All"}}
    rows = {name: {"path": name.replace(".", "/") + ".lean",
                   "owner": name.split(".")[1] if "." in name else "EntryPoint"} for name in graph}
    return {"rows": rows, "graph": graph, "sourceHashes": {row["path"]: "same" for row in rows.values()},
            "configuration": {"lean-toolchain": "fixed"}, "policy": {"source": "fixed"},
            "roots": ["Nyll"], "facades": {name for name in graph if name == "Nyll" or name.endswith(".All")}}


class AffectedStageTests(unittest.TestCase):
    def test_base_change_keeps_consumers_in_other_libraries_without_global_aggregate(self):
        before = fixture()
        after = copy.deepcopy(before)
        after["sourceHashes"]["Nyll/Base/Leaf.lean"] = "changed"
        plan = affected_stage.affected_plan(before, after)
        self.assertEqual(plan["changedLeafTargets"], ["Nyll.Base.Leaf"])
        self.assertEqual(plan["frontier"], ["Nyll.Outside.User"])
        self.assertIn("Nyll", plan["deferredAggregates"])
        self.assertFalse(plan["requiresFullGate"])

    def test_old_removed_edge_still_marks_its_current_consumer(self):
        before = fixture()
        after = copy.deepcopy(before)
        del after["rows"]["Nyll.Base.Leaf"]
        del after["sourceHashes"]["Nyll/Base/Leaf.lean"]
        del after["graph"]["Nyll.Base.Leaf"]
        after["graph"]["Nyll.Target.Consumer"] = set()
        after["graph"]["Nyll.Base.All"] = set()
        plan = affected_stage.affected_plan(before, after)
        self.assertEqual(plan["frontier"], ["Nyll.Outside.User"])
        self.assertEqual(plan["changedLeafTargets"], [])

    def test_rename_includes_new_leaf_and_old_consumers(self):
        before = fixture()
        after = copy.deepcopy(before)
        after["rows"]["Nyll.Base.New"] = {"owner": "Base", "path": "Nyll/Base/New.lean"}
        after["sourceHashes"]["Nyll/Base/New.lean"] = after["sourceHashes"].pop("Nyll/Base/Leaf.lean")
        after["graph"]["Nyll.Base.New"] = after["graph"].pop("Nyll.Base.Leaf")
        del after["rows"]["Nyll.Base.Leaf"]
        for name in ("Nyll.Target.Consumer", "Nyll.Base.All"):
            after["graph"][name] = {"Nyll.Base.New"}
        self.assertEqual(affected_stage.affected_plan(before, after)["changedLeafTargets"], ["Nyll.Base.New"])

    def test_configuration_or_policy_change_requires_the_full_gate(self):
        for key in ("configuration", "policy"):
            before = fixture()
            after = copy.deepcopy(before)
            after[key]["new"] = "changed"
            plan = affected_stage.affected_plan(before, after, leaves_only=True)
            self.assertTrue(plan["requiresFullGate"])
            self.assertEqual(plan["frontier"], ["Nyll"])

    def test_owner_filter_exposes_omitted_consumers_and_keeps_changed_leaves(self):
        before = fixture()
        after = copy.deepcopy(before)
        after["sourceHashes"]["Nyll/Base/Leaf.lean"] = "changed"
        plan = affected_stage.affected_plan(before, after, consumer_owners=["Target"])
        self.assertEqual(plan["frontier"], ["Nyll.Target.Consumer"])
        self.assertEqual(plan["omittedConsumers"], ["Nyll.Outside.User"])
        with self.assertRaisesRegex(ValueError, "Unknown"):
            affected_stage.affected_plan(before, after, consumer_owners=["Missing"])

    def test_all_named_module_with_declarations_is_not_assumed_to_be_a_facade(self):
        before = fixture()
        after = copy.deepcopy(before)
        after["facades"].remove("Nyll.Target.All")
        after["sourceHashes"]["Nyll/Target/All.lean"] = "has declarations"
        self.assertEqual(affected_stage.affected_plan(before, after)["frontier"], ["Nyll.Target.All"])


if __name__ == "__main__":
    unittest.main()
