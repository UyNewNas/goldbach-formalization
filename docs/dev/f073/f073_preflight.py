"""Read-only bindings for F073 bookkeeping; these checks are not Lean proofs."""
import bisect
import csv
import hashlib
from pathlib import Path
import re


def validate_provider_bindings(lib, names, expected_hash):
    """The merged ImbalancedChen namespace must match the existing baseline resolver."""
    for name in names:
        actual = lib / Path(*name.split(".")).with_suffix(".olean")
        if not actual.is_file():
            raise RuntimeError(f"provider missing from merged namespace: {name}: {actual}")
        observed = hashlib.sha256(actual.read_bytes()).hexdigest()
        expected = expected_hash(name)
        if observed != expected:
            raise RuntimeError(
                f"provider hash mismatch: {name}: imported {actual.resolve()} "
                f"has {observed}, baseline resolver has {expected}")


def validate_plan_archive(plan, idrows, archive_path, meta, srcpath):
    """Call after the frozen TSV hashes are checked, before reading any receipt."""
    modules = plan["modules"]
    if plan.get("final") != "Final":
        raise RuntimeError("Final must be the fixed terminal module")
    if modules.get("Final", {}).get("kind") != "final":
        raise RuntimeError("Final must retain kind final")

    def checked_source(name):
        source = srcpath(name).read_bytes()
        if hashlib.sha256(source).hexdigest() != modules[name]["sha256"]:
            raise RuntimeError(f"{name}: generated source hash mismatch")
        return source.decode()

    codes = [int(r["code"]) for r in idrows]
    code_set = set(codes)
    old_counts, new_values = [0], [0]
    old_value = 0
    with archive_path.open() as f:
        for i, row in enumerate(csv.DictReader(f, delimiter="\t")):
            if i >= len(idrows) or any(
                    int(row[k]) != int(idrows[i][k]) for k in ("row_id", "code", "legacy")):
                raise RuntimeError(f"archive/ids row mismatch at row {i + 1}")
            old, value = int(row["legacy"]), int(row["floor"])
            old_counts.append(old_counts[-1] + old)
            new_values.append(new_values[-1] + (0 if old else value))
            old_value += value if old else 0
    if len(old_counts) != len(codes) + 1:
        raise RuntimeError("archive/ids row count mismatch")
    if old_value != int(meta["old_value"]):
        raise RuntimeError("archive old_value differs from manifest")
    if old_value + new_values[-1] != int(meta["integer_target"]):
        raise RuntimeError("archive integer_target differs from manifest")

    intervals = []
    for name, m in modules.items():
        if m["kind"] not in ("block", "benchmark"):
            continue
        lo, hi = m["lo"], m["hi"]
        if (lo != 0 and lo not in code_set) or hi not in code_set or lo >= hi:
            raise RuntimeError(f"{name}: noncanonical interval endpoint")
        start, end = bisect.bisect_right(codes, lo), bisect.bisect_right(codes, hi)
        old = old_counts[end] - old_counts[start]
        expected = dict(rows=end - start, old_rows=old, new_rows=end - start - old,
                        value=new_values[end] - new_values[start])
        for field, value in expected.items():
            if int(m[field]) != value:
                raise RuntimeError(f"{name}: {field} differs from frozen archive interval")

        # Bind interval metadata to the declarations already covered by receipt source hashes.
        # This also rejects swapping otherwise valid metadata between two module names.
        text = checked_source(name)
        symbol = re.escape("f073" + name)
        bounds = re.search(rf"(?m)^def {symbol} : RestoreBatch (\d+) (\d+) :=", text)
        total = re.search(rf"(?m)^theorem {symbol}_value : {symbol}\.value = (\d+) :=", text)
        if (bounds is None or tuple(map(int, bounds.groups())) != (lo, hi)
                or total is None or int(total[1]) != expected["value"]):
            raise RuntimeError(f"{name}: interval/value metadata differs from generated source")
        if m["kind"] == "block":
            intervals.append((lo, hi, name))

    previous = 0
    for lo, hi, name in sorted(intervals):
        if lo != previous:
            reason = "overlap" if lo < previous else "coverage gap"
            raise RuntimeError(f"production {reason} at {name}")
        previous = hi
    if not codes or previous != codes[-1]:
        raise RuntimeError("production coverage does not reach the final canonical ID")

    final = checked_source("Final")
    blocks = sorted(name for _, _, name in intervals)
    imported = re.findall(r"(?m)^import ImbalancedChen\.F073Auto\.(\w+)$", final)
    if sorted(modules["Final"]["deps"]) != blocks or sorted(imported) != blocks:
        raise RuntimeError("Final dependencies must contain every production block exactly once")
    target = 5900940623085383187303
    statements = {
        "sourceRestoreTotal_bound": f"{target} ≤ sourceRestoreTotal",
        "sourceRestoreIntegral_bound": f"({target}:ℝ)/2^80 ≤ "
            "∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box) (qA1 box), "
            "restoreKernel (restoreCap box) t",
    }
    for name, expected in statements.items():
        found = re.findall(rf"(?m)^theorem {name}\s*:\s*(.*?)\s*:=", final, re.S)
        if len(found) != 1 or re.sub(r"\s+", "", found[0]) != re.sub(r"\s+", "", expected):
            raise RuntimeError(f"Final statement mismatch: {name}")
    if not re.search(r"(?m)^namespace ImbalancedChen\.P5OriginalRestoreThirdEnvelope$", final):
        raise RuntimeError("Final statement namespace mismatch")
    if int(meta["integer_target"]) != target:
        raise RuntimeError("Final statement target differs from the frozen manifest")

    # Statistics must describe the checked frozen shards, never editable plan-only counts.
    for kind, prefix, columns in [
        ("log", "Log", ["a", "b", "L"]),
        ("shape", "Shape", ["b", "gap", "x", "step"] + [f"q{i}" for i in range(8)]),
    ]:
        shards = {}
        with (archive_path.parent / (kind + ".tsv")).open() as f:
            for row in csv.DictReader(f, delimiter="\t"):
                name = prefix + f"{int(row['shard']):03d}"
                shards.setdefault(name, []).append(tuple(int(row[k]) for k in columns))
        if set(shards) != {n for n, m in modules.items() if m["kind"] == kind}:
            raise RuntimeError(f"{prefix}: module kinds/names differ from frozen shards")
        if kind == "log" and int(meta["already_checked_log_pairs"]) != len(shards["Log000"]):
            raise RuntimeError("already_checked_log_pairs differs from frozen Log000 shard")
        for name, leaves in shards.items():
            m = modules[name]
            if m["keys"] != len(leaves):
                raise RuntimeError(f"{name}: keys differs from frozen shard")
            if kind == "log" and m.get("legacy") is not (name == "Log000"):
                raise RuntimeError(f"{name}: legacy flag differs from frozen shard")
            text = checked_source(name)
            if name == "Log000":
                if ("def f073Log000 : RestoreLogCache := cached512Logs" not in text or
                        "theorem f073Log000_check : f073Log000.check logCacheValue = true := cached512Logs_check" not in text):
                    raise RuntimeError("Log000: source no longer reuses the checked legacy shard")
                continue
            if kind == "log":
                actual = [tuple(map(int, leaf)) for leaf in re.findall(
                    r"\.leaf\s+\((\d+),(\d+)\)\s+(\d+)", text)]
            else:
                actual = [tuple(map(int, leaf[:4])) + tuple(map(int, leaf[4].split(',')))
                          for leaf in re.findall(
                              r"\.leaf\s+⟨(\d+),(\d+),(\d+),(\d+)⟩\s+!\[([\d,]+)\]", text)]
            if sorted(actual) != sorted(leaves):
                raise RuntimeError(f"{name}: source leaves differ from frozen shard")
