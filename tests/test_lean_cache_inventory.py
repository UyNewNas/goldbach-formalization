"""Meaningful regression coverage for legacy cache lookup and overlay semantics."""
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "lean_cache_inventory.py"
SPEC = importlib.util.spec_from_file_location("lean_cache_inventory", SCRIPT)
inventory_tool = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(inventory_tool)


class InventoryTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name)
        self.manifest = self.base / "manifest.json"
        self.roots = [self.base / "first", self.base / "second"]
        for root in self.roots:
            root.mkdir()
        self.rows = [self.row("Test.A", b"right"), self.row("Test.B", b"second")]
        self.save()

    def row(self, module, content):
        return {"module": module, "olean_sha256": hashlib.sha256(content).hexdigest(),
                "olean_bytes": len(content), "source_status": "PINNED_VERIFICATION_SOURCE_MATCH"}

    def save(self, **extra):
        self.manifest.write_text(json.dumps({"module_objects": self.rows, **extra}))

    def put(self, index, module, content):
        path = self.roots[index] / inventory_tool.module_path(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
        return path

    def inspect(self, selected=None):
        return inventory_tool.inventory(self.manifest, self.roots, selected)

    def test_first_wrong_later_matching_is_shadowed(self):
        self.put(0, "Test.A", b"wrong")
        matching = self.put(1, "Test.A", b"right")
        self.put(0, "Test.B", b"second")
        report = self.inspect()
        self.assertEqual((report["matched_count"], report["shadowed_count"], report["missing_count"]), (1, 1, 0))
        self.assertEqual(report["recoverable_count"], 2)
        self.assertFalse(report["byte_inventory_complete"])
        self.assertEqual(report["items"][0]["recoverable_matches"][0]["path"], str(matching))
        self.assertEqual(report["items"][0]["first_resolution"]["status"], "byte_mismatch")
        self.assertEqual(report["lean_import_check"], "NOT_RUN")

    def test_missing_counts_and_wrong_only_are_missing(self):
        self.put(0, "Test.A", b"wrong")
        report = self.inspect()
        self.assertEqual(report["missing_count"], 2)
        self.assertEqual(report["missing_bytes"], 11)
        self.assertEqual(report["shadowed_count"], 0)
        self.assertEqual(report["items"][0]["first_resolution"]["status"], "byte_mismatch")

    def test_first_match_remains_selected_despite_later_wrong(self):
        self.put(0, "Test.A", b"right")
        self.put(1, "Test.A", b"wrong")
        self.put(0, "Test.B", b"second")
        report = self.inspect()
        self.assertTrue(report["byte_inventory_complete"])
        self.assertEqual(report["matched_count"], 2)
        self.assertEqual(report["kernel_replay"], "NOT_RUN")

    def test_early_package_directory_shadows_missing_submodule(self):
        (self.roots[0] / "Test").mkdir()
        self.put(1, "Test.A", b"right")
        self.put(1, "Test.B", b"second")
        report = self.inspect()
        self.assertEqual(report["matched_count"], 0)
        self.assertEqual(report["shadowed_count"], 2)
        self.assertEqual(report["missing_count"], 0)
        self.assertEqual(report["items"][0]["first_resolution"]["status"], "absent")
        self.assertIn("simulated", report["resolution_model"])

    def test_decl_subset_explicitly_not_import_closure(self):
        self.save(root_dependency_summaries=[{"root": "Test.A.theorem", "modules": ["Test.A"]}])
        self.put(0, "Test.A", b"right")
        report = self.inspect("Test.A.theorem")
        self.assertEqual(report["expected_count"], 1)
        self.assertEqual(report["scope"], "declaration_dependency_subset_not_import_closure")
        self.assertTrue(report["byte_inventory_complete"])
        with self.assertRaises(inventory_tool.ManifestError):
            self.inspect("Test.Unknown")
        self.save(root_dependency_summaries=[{"root": "Test.A.theorem", "modules": ["Test.Unlisted"]}])
        with self.assertRaises(inventory_tool.ManifestError):
            self.inspect("Test.A.theorem")

    def test_reads_real_symlink_bytes_without_following_tree(self):
        actual = self.base / "actual-object"
        actual.write_bytes(b"right")
        link = self.put(0, "Test.A", b"placeholder")
        link.unlink()
        link.symlink_to(actual)
        irrelevant = self.roots[0] / "unlisted" / "Test" / "B.olean"
        irrelevant.parent.mkdir(parents=True)
        irrelevant.write_bytes(b"second")
        report = self.inspect()
        self.assertEqual(report["items"][0]["first_resolution"]["real_path"], str(actual))
        self.assertEqual(report["matched_count"], 1)
        self.assertEqual(report["missing_count"], 1)

    def test_gzip_json_and_module_keyed_mapping(self):
        self.manifest = self.base / "manifest.json.gz"
        mapping = {row["module"]: {k: v for k, v in row.items() if k != "module"} for row in self.rows}
        self.manifest.write_bytes(gzip.compress(json.dumps({"module_objects": mapping}).encode()))
        self.assertEqual(self.inspect()["expected_count"], 2)

    def test_actual_reachable_sources_tsv_schema(self):
        self.manifest = self.base / "reachable_sources.tsv"
        row = self.rows[0]
        self.manifest.write_text("module\tolean_sha256\tbytes\tlean_path_index\tsource_git_blob\tsource_status\tresolved_object\n"
                                 f"Test.A\t{row['olean_sha256']}\t5\t0\tabc\tSOURCE_UNAVAILABLE\t/old/A.olean\n")
        self.put(0, "Test.A", b"right")
        report = self.inspect()
        self.assertEqual(report["matched_count"], 1)
        self.assertEqual(report["items"][0]["source_status"], "SOURCE_UNAVAILABLE")
        self.assertEqual(report["items"][0]["expected"]["provenance"]["resolved_object"], "/old/A.olean")

    def test_schema_errors_do_not_become_cache_misses(self):
        invalid = [[], {}, {"module_objects": []}, {"module_objects": [self.rows[0], self.rows[0]]},
                   {"module_objects": [{**self.rows[0], "olean_sha256": "bad"}]},
                   {"module_objects": [{**self.rows[0], "olean_bytes": True}]},
                   {"module_objects": [{**self.rows[0], "module": "../Test.A"}]},
                   {"module_objects": [{**self.rows[0], "module": "Test..A"}]}]
        for data in invalid:
            with self.subTest(data=data):
                self.manifest.write_text(json.dumps(data))
                with self.assertRaises(inventory_tool.ManifestError):
                    self.inspect()

    def test_size_must_match_even_when_sha_matches(self):
        self.rows[0]["olean_bytes"] += 1
        self.save()
        self.put(0, "Test.A", b"right")
        self.assertEqual(self.inspect()["items"][0]["status"], "missing")

    def test_cli_exit_codes_and_report_output(self):
        command = [sys.executable, str(SCRIPT), "--manifest", str(self.manifest),
                   "--search-root", str(self.roots[0])]
        report_path = self.base / "report.json"
        result = subprocess.run(command + ["--output", str(report_path)], capture_output=True, text=True)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(json.loads(report_path.read_text()), json.loads(result.stdout))
        self.put(0, "Test.A", b"right")
        self.put(0, "Test.B", b"second")
        result = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0)
        before = self.manifest.read_bytes()
        result = subprocess.run(command + ["--output", str(self.manifest)], capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertEqual(self.manifest.read_bytes(), before)
        self.manifest.write_text("invalid json")
        result = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(result.returncode, 2)
        self.assertEqual(json.loads(result.stderr)["kind"], "inventory_input_or_io_error")


if __name__ == "__main__":
    unittest.main()
