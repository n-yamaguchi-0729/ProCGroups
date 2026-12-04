"""Checker artifact round trips on fixture checkouts."""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verification"))
import tool_artifacts


class ToolArtifactTests(unittest.TestCase):
    def setUp(self):
        scratch = Path.cwd() / "tmp/publication-tests"
        scratch.mkdir(parents=True, exist_ok=True)
        temporary = tempfile.TemporaryDirectory(dir=scratch)
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name)
        self.producer, self.consumer, self.package = (root / path for path in
                                                      ("producer", "consumer", "package"))
        self.identity = {"lean": "pinned", "machine": "test"}
        self.outputs = {
            tool_artifacts.EXPORT_CORE: b"core",
            tool_artifacts.EXPORT_CORE + ".private": b"private",
            tool_artifacts.EXPORT_CORE + ".server": b"server",
            tool_artifacts.NANODA: b"checker",
        }
        for name, value in self.outputs.items():
            dest = self.producer / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(value)
        (self.producer / tool_artifacts.NANODA).chmod(0o755)
        (self.producer / "nanoda_lib/target/release/unrelated.bin").write_bytes(b"excluded")

    def test_round_trip_copies_companion_parts_and_original_binary(self):
        size = tool_artifacts.save(self.producer, self.package, self.identity)
        self.assertEqual(size, sum(map(len, self.outputs.values())))
        self.assertEqual(tool_artifacts.restore(self.consumer, self.package, self.identity),
                         {"status": "restored", "bytes": size})
        for name, value in self.outputs.items():
            self.assertEqual((self.consumer / name).read_bytes(), value)
        self.assertTrue((self.consumer / tool_artifacts.NANODA).stat().st_mode & 0o100)
        self.assertFalse((self.package / "nanoda_lib/target/release/unrelated.bin").exists())

    def test_miss_and_corrupt_inputs_leave_checkout_empty(self):
        self.assertEqual(tool_artifacts.restore(self.consumer, self.package, self.identity)["status"],
                         "miss")
        tool_artifacts.save(self.producer, self.package, self.identity)
        self.assertEqual(tool_artifacts.restore(self.consumer, self.package, {"lean": "different"})["status"],
                         "incompatible")
        (self.package / (tool_artifacts.EXPORT_CORE + ".private")).write_bytes(b"changed")
        with self.assertRaisesRegex(tool_artifacts.ArtifactMismatch, "checksum mismatch"):
            tool_artifacts.restore(self.consumer, self.package, self.identity)
        self.assertFalse(self.consumer.exists())

    def test_symlinked_destination_is_rejected(self):
        tool_artifacts.save(self.producer, self.package, self.identity)
        self.consumer.mkdir()
        (self.consumer / "lean4export").symlink_to(self.producer / "lean4export")
        with self.assertRaisesRegex(tool_artifacts.ArtifactMismatch, "Symlink"):
            tool_artifacts.restore(self.consumer, self.package, self.identity)
        self.assertFalse((self.consumer / tool_artifacts.NANODA).exists())


if __name__ == "__main__":
    unittest.main()
