"""Regression checks for runner startup only; no Lean process or receipt is created."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
TARGET = 5900940623085383187303


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def startup_fragment(first, stop, scope):
    """Execute the real preflight statements without CLI/build side effects."""
    tree = ast.parse((HERE / "run_f073_full.py").read_text())
    def assigns(node, name):
        return isinstance(node, ast.Assign) and any(
            isinstance(t, ast.Name) and t.id == name for t in node.targets)
    begin = next(i for i, n in enumerate(tree.body) if assigns(n, first))
    end = next(i for i, n in enumerate(tree.body[begin:], begin)
               if assigns(n, stop) or isinstance(n, ast.FunctionDef) and n.name == stop)
    imports = [n for n in tree.body if isinstance(n, (ast.Import, ast.ImportFrom))]
    exec(compile(ast.Module(imports + tree.body[begin:end], type_ignores=[]),
                 str(HERE / "run_f073_full.py"), "exec"), scope)


class ProviderBindingTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        root = Path(self.temp.name)
        self.lib, self.current, self.old = [root / p for p in ("lib", "current", "old")]
        for p in (self.lib, self.current, self.old):
            (p / "ImbalancedChen").mkdir(parents=True)
        self.rel = Path("ImbalancedChen/Provider.olean")
        # Deliberately plain fixture bytes, never passed to Lean or a checker.
        (self.current / self.rel).write_bytes(b"current provider fixture")
        (self.old / self.rel).write_bytes(b"old provider fixture")
        (self.lib / self.rel).symlink_to(self.old / self.rel)

    def check(self):
        scope = dict(lib=self.lib, basepaths=[self.current],
                     modules={"Sample": {"externals": ["ImbalancedChen.Provider"]}})
        startup_fragment("ns", "base", scope)
        return scope

    def test_rejects_stale_provider_symlink(self):
        with self.assertRaisesRegex(RuntimeError, "provider.*mismatch"):
            self.check()

    def test_rejects_broken_provider_symlink(self):
        (self.old / self.rel).unlink()
        with self.assertRaisesRegex(RuntimeError, "provider.*missing"):
            self.check()

    def test_accepts_same_provider_bytes_without_rewriting_symlink(self):
        (self.old / self.rel).write_bytes((self.current / self.rel).read_bytes())
        before = (self.lib / self.rel).readlink()
        scope = self.check()
        self.assertEqual(scope["external_hash"]("ImbalancedChen.Provider"),
                         sha(self.current / self.rel))
        self.assertEqual((self.lib / self.rel).readlink(), before)


class ArchivePlanTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.out = Path(self.temp.name)
        self.idrows = [dict(row_id=str(i + 1), code=str(code), legacy=str(old))
                       for i, (code, old) in enumerate(
                           [(10, 0), (20, 1), (30, 0), (40, 0), (50, 1), (60, 0)])]
        (self.out / "ids.tsv").write_text("row_id\tcode\tlegacy\n" + "".join(
            f"{r['row_id']}\t{r['code']}\t{r['legacy']}\n" for r in self.idrows))
        (self.out / "archive.tsv").write_text("row_id\tcode\tfloor\tlegacy\n" + "".join(
            f"{r['row_id']}\t{r['code']}\t{floor}\t{r['legacy']}\n"
            for r, floor in zip(self.idrows, [7, 11, 13, 17, 19, TARGET - 67])))
        (self.out / "log.tsv").write_text("a\tb\tL\tshard\n11\t2\t3\t0\n12\t3\t4\t0\n13\t4\t5\t1\n")
        (self.out / "shape.tsv").write_text(
            "shape_id\tb\tgap\tx\tstep\tshard\tq0\tq1\tq2\tq3\tq4\tq5\tq6\tq7\n"
            "0\t1\t2\t3\t4\t0\t10\t11\t12\t13\t14\t15\t16\t17\n"
            "1\t2\t3\t4\t5\t1\t20\t21\t22\t23\t24\t25\t26\t27\n")
        self.meta = dict(data={n: sha(self.out / n) for n in
                              ["ids.tsv", "archive.tsv", "log.tsv", "shape.tsv"]},
                         old_value="30", integer_target=str(TARGET), already_checked_log_pairs=2)
        self.modules = {}
        for name, kind, lo, hi, rows, old, value in [
            ("Block000", "block", 0, 30, 3, 1, 20),
            ("Block001", "block", 30, 60, 3, 1, TARGET - 50),
            ("Bench2", "benchmark", 0, 20, 2, 1, 7),
            ("Bench4", "benchmark", 0, 40, 4, 1, 37),
        ]:
            self.modules[name] = dict(kind=kind, lo=lo, hi=hi, rows=rows,
                                      old_rows=old, new_rows=rows - old, value=str(value))
            self.write_source(name)
        for name, kind, keys, body in [
            ("Log000", "log", 2,
             "def f073Log000 : RestoreLogCache := cached512Logs\n"
             "theorem f073Log000_check : f073Log000.check logCacheValue = true := cached512Logs_check\n"),
            ("Log001", "log", 1,
             "def f073Log001 : RestoreLogCache := .leaf (13,4) 5\n"),
            ("Shape000", "shape", 1,
             "def f073Shape000 : RestoreShapeCache := .leaf ⟨1,2,3,4⟩ ![10,11,12,13,14,15,16,17]\n"),
            ("Shape001", "shape", 1,
             "def f073Shape001 : RestoreShapeCache := .leaf ⟨2,3,4,5⟩ ![20,21,22,23,24,25,26,27]\n"),
        ]:
            self.modules[name] = dict(kind=kind, keys=keys, deps=[], externals=[])
            if kind == "log": self.modules[name]["legacy"] = name == "Log000"
            self.source(name).write_text(body)
            self.modules[name]["sha256"] = sha(self.source(name))
        self.modules["Final"] = dict(kind="final", deps=["Block000", "Block001"], externals=[])
        self.source("Final").write_text(
            "import ImbalancedChen.F073Auto.Block000\nimport ImbalancedChen.F073Auto.Block001\n"
            "namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope\n"
            f"theorem sourceRestoreTotal_bound : {TARGET} ≤ sourceRestoreTotal := fixtureProof\n"
            f"theorem sourceRestoreIntegral_bound : ({TARGET}:ℝ)/2^80 ≤\n"
            "    ∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box) (qA1 box),\n"
            "      restoreKernel (restoreCap box) t := fixtureProof\n")
        self.modules["Final"]["sha256"] = sha(self.source("Final"))
        self.plan = dict(modules=self.modules, final="Final", benchmarks=["Bench2", "Bench4"])

    def source(self, name):
        return self.out / (name + ".lean")

    def write_source(self, name):
        m = self.modules[name]
        m.setdefault("deps", [])
        m.setdefault("externals", [])
        # Declaration text is only inspected; it is not compiled or counted as a proof.
        self.source(name).write_text(
            f"def f073{name} : RestoreBatch {m['lo']} {m['hi']} := fixtureBatch\n"
            f"theorem f073{name}_value : f073{name}.value = {m['value']} := fixtureProof\n")
        m["sha256"] = sha(self.source(name))

    def check(self):
        (self.out / "manifest.json").write_text(json.dumps(self.meta))
        startup_fragment("meta", "recover", dict(
            out=self.out, idrows=self.idrows,
            ids=[int(r["code"]) for r in self.idrows], modules=self.modules,
            plan=self.plan, digest=sha, srcpath=self.source))

    def test_accepts_exact_intervals_and_overlapping_benchmarks(self):
        self.check()

    def test_rejects_plan_only_value_change(self):
        self.modules["Block000"]["value"] = "21"
        with self.assertRaisesRegex(RuntimeError, "Block000.*value"):
            self.check()

    def test_rejects_plan_only_row_counts(self):
        for field in ("rows", "new_rows", "old_rows"):
            with self.subTest(field=field):
                saved = self.modules["Block000"][field]
                self.modules["Block000"][field] += 1
                with self.assertRaisesRegex(RuntimeError, "Block000.*" + field):
                    self.check()
                self.modules["Block000"][field] = saved

    def test_rejects_noncanonical_endpoint(self):
        self.modules["Block000"]["hi"] = 31
        with self.assertRaisesRegex(RuntimeError, "Block000.*endpoint"):
            self.check()

    def test_rejects_missing_production_interval(self):
        del self.modules["Block001"]
        with self.assertRaisesRegex(RuntimeError, "production.*coverage"):
            self.check()

    def test_rejects_duplicate_production_interval(self):
        self.modules["Block002"] = copy.deepcopy(self.modules["Block000"])
        self.write_source("Block002")
        with self.assertRaisesRegex(RuntimeError, "production.*overlap"):
            self.check()

    def test_rejects_benchmark_metadata_change(self):
        self.modules["Bench2"]["value"] = "8"
        with self.assertRaisesRegex(RuntimeError, "Bench2.*value"):
            self.check()

    def test_rejects_swapped_metadata_with_unchanged_sources(self):
        for field in ("lo", "hi", "rows", "new_rows", "old_rows", "value"):
            a, b = self.modules["Block000"], self.modules["Block001"]
            a[field], b[field] = b[field], a[field]
        with self.assertRaisesRegex(RuntimeError, "Block000.*source"):
            self.check()

    def test_rejects_archive_id_mismatch(self):
        path = self.out / "archive.tsv"
        path.write_text(path.read_text().replace("2\t20\t11\t1", "2\t21\t11\t1"))
        self.meta["data"]["archive.tsv"] = sha(path)
        with self.assertRaisesRegex(RuntimeError, "archive.*ids"):
            self.check()

    def test_keeps_existing_frozen_hash_check(self):
        path = self.out / "archive.tsv"
        path.write_text(path.read_text().replace("2\t20\t11\t1", "2\t20\t12\t1"))
        with self.assertRaisesRegex(RuntimeError, "canonical archive changed"):
            self.check()

    def test_rejects_changed_legacy_starting_total(self):
        self.meta["old_value"] = "31"
        with self.assertRaisesRegex(RuntimeError, "old_value"):
            self.check()

    def test_rejects_redirected_final_target(self):
        self.plan["final"] = "Block000"
        with self.assertRaisesRegex(RuntimeError, "Final.*terminal"):
            self.check()

    def test_rejects_reclassified_final(self):
        self.modules["Final"]["kind"] = "shape"
        with self.assertRaisesRegex(RuntimeError, "Final.*kind"):
            self.check()

    def test_rejects_missing_final_production_dependency(self):
        self.modules["Final"]["deps"] = ["Block000"]
        with self.assertRaisesRegex(RuntimeError, "Final.*depend"):
            self.check()

    def test_rejects_changed_final_statement_or_source_hash(self):
        original = self.source("Final").read_text()
        for old, new, refresh_hash, error in [
            (str(TARGET), "0", True, "Final.*statement"),
            ("sourceBank", "differentBank", True, "Final.*statement"),
            ("sourceBank", "differentBank", False, "Final.*source hash"),
        ]:
            with self.subTest(new=new, refresh_hash=refresh_hash):
                self.source("Final").write_text(original.replace(old, new))
                if refresh_hash: self.modules["Final"]["sha256"] = sha(self.source("Final"))
                with self.assertRaisesRegex(RuntimeError, error):
                    self.check()
                self.source("Final").write_text(original)
                self.modules["Final"]["sha256"] = sha(self.source("Final"))

    def test_rejects_plan_only_log_or_shape_key_counts(self):
        for name in ("Log000", "Log001", "Shape000", "Shape001"):
            with self.subTest(module=name):
                old = self.modules[name]["keys"]
                self.modules[name]["keys"] += 100
                with self.assertRaisesRegex(RuntimeError, name + ".*keys"):
                    self.check()
                self.modules[name]["keys"] = old

    def test_rejects_changed_log_legacy_flag(self):
        self.modules["Log001"]["legacy"] = True
        with self.assertRaisesRegex(RuntimeError, "Log001.*legacy"):
            self.check()

    def test_rejects_changed_already_checked_log_pairs(self):
        self.meta["already_checked_log_pairs"] = 999
        with self.assertRaisesRegex(RuntimeError, "already_checked_log_pairs"):
            self.check()

    def test_rejects_shared_cache_source_that_does_not_match_frozen_shard(self):
        for name, old, new in [("Log001", "(13,4)", "(14,4)"),
                               ("Shape000", "⟨1,2,3,4⟩", "⟨9,2,3,4⟩")]:
            with self.subTest(module=name):
                original = self.source(name).read_text()
                self.source(name).write_text(original.replace(old, new))
                self.modules[name]["sha256"] = sha(self.source(name))
                with self.assertRaisesRegex(RuntimeError, name + ".*shard"):
                    self.check()
                self.source(name).write_text(original)
                self.modules[name]["sha256"] = sha(self.source(name))


if __name__ == "__main__":
    unittest.main()
