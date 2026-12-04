"""Initial publication and standalone CI for the Jannsen--Wingberg extract."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import public7_sync as sync
import public_ci


class TestInitialPublication(unittest.TestCase):
    def test_empty_target_rejects_remote_refs_and_ignored_local_files(self):
        parent = Path(os.environ.get("NYLL_PUBLICATION_TEST_TMP", "tmp/publication-tests")).resolve()
        parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as temp:
            remote = Path(temp) / "remote.git"
            repo = Path(temp) / "JannsenWingberg"
            subprocess.run(["git", "init", "-q", "--bare", "-b", "main", str(remote)], check=True)
            subprocess.run(["git", "clone", "-q", str(remote), str(repo)], check=True,
                           stderr=subprocess.PIPE)
            sync.check_empty_target(repo)
            (repo / ".git" / "info" / "exclude").write_text("local-only\n")
            (repo / "local-only").write_text("protected content")
            with self.assertRaisesRegex(ValueError, "empty worktree"):
                sync.check_empty_target(repo)
            (repo / "local-only").unlink()
            upstream = Path(temp) / "upstream"
            subprocess.run(["git", "clone", "-q", str(remote), str(upstream)], check=True,
                           stderr=subprocess.PIPE)
            subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=test@localhost",
                            "commit", "-q", "--allow-empty", "-m", "Initialized"], cwd=upstream, check=True)
            subprocess.run(["git", "push", "-q", "origin", "HEAD:main"], cwd=upstream, check=True)
            with self.assertRaisesRegex(ValueError, "empty GitHub repository"):
                sync.check_empty_target(repo)

    def test_manual_source_gate_binds_success_to_the_exact_official_sha(self):
        with patch.object(sync, "SOURCE", "a" * 40):
            for earlier in (None, "b" * 40):
                with patch("auto_sync.verified_main", return_value=earlier):
                    with self.assertRaisesRegex(ValueError, "successful libraries workflow"):
                        sync.require_verified_jannsen_source()
            with patch("auto_sync.verified_main", return_value="a" * 40):
                sync.require_verified_jannsen_source()

    def test_manual_extract_only_schedules_real_selectors(self):
        modules = ["Nyll.ClassFieldTheory.LocalFieldTheory.Basic", "Nyll.JannsenWingberg.All"]
        workflow = public_ci.library_workflow(["ClassFieldTheory", "JannsenWingberg"],
                                              modules=modules, publish_cache=False)
        self.assertIn("library: ClassFieldTheory.LocalFieldTheory\n", workflow)
        self.assertIn("library: JannsenWingberg\n", workflow)
        self.assertNotIn("ClassFieldTheory.KroneckerWeber", workflow)
        self.assertNotIn("publish-cache:", workflow)
        self.assertIn("proof-check.yml", workflow)
