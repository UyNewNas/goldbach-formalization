#!/usr/bin/env python3
"""Archive existing F073 evidence. Python integrity checks are NOT Lean proofs.

Run only after the final runner job has exited. Does not compile, replay,
rewrite receipts/state, or export large olean files. Only `lean --version`
is executed to reconstruct the unchanged receipt baseline.
"""
import argparse
import base64
import bisect
import csv
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

TARGET = 5900940623085383187303
BASELINE = "12f25708eb6244c59e0370fda2f2f927a21f5b8160d72595de5ccb4e20bbed66"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stable(value):
    # Identical JSON hashing convention to the accepted runner.
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path("/workspace/mainline-c-starts-beta-20261130"))
    args = parser.parse_args()
    project = args.root.resolve()
    out = project / "f073-auto"
    stem = Path("ImbalancedChen/F073Auto")
    sys.path.insert(0, str(project))
    from f073_preflight import validate_provider_bindings, validate_plan_archive

    raw = {n: (out / (n + ".json")).read_bytes() for n in ("manifest", "plan", "state")}
    meta, plan, state = [json.loads(raw[n]) for n in ("manifest", "plan", "state")]
    modules = plan["modules"]
    source = lambda n: out / "src" / stem / (n + ".lean")
    olean = lambda n: out / "lib" / stem / (n + ".olean")
    for name, expected in meta["data"].items():
        need(digest(out / name) == expected, "frozen data hash mismatch: " + name)
    with (out / "ids.tsv").open() as f:
        idrows = list(csv.DictReader(f, delimiter="\t"))
    ids = [int(r["code"]) for r in idrows]
    legacy = {int(r["code"]) for r in idrows if r["legacy"] == "1"}
    need(len(ids) == 98668 and ids == sorted(set(ids)) and len(legacy) == 640,
         "canonical ID/legacy cardinality or uniqueness failed")
    validate_plan_archive(plan, idrows, out / "archive.tsv", meta, source)

    lean, checker = shutil.which("lean"), shutil.which("leanchecker")
    need(lean and checker, "pinned lean/leanchecker unavailable")
    basepaths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(":") if p]
    names = sorted({e for m in modules.values() for e in m["externals"]})
    need(names == ["ImbalancedChen.P5OriginalRestoreCache", "ImbalancedChen.P5OriginalRestoreCached512",
                   "ImbalancedChen.P5OriginalRestoreGlobalCDF", "ImbalancedChen.P5OriginalRestoreSharded"],
         "external provider set changed")
    resolved = {}
    for name in names:
        rel = Path(*name.split(".")).with_suffix(".olean")
        found = next((p / rel for p in basepaths if (p / rel).is_file()), None)
        need(found is not None, "missing baseline provider: " + name)
        resolved[name] = dict(baseline_path=str(found), baseline_realpath=str(found.resolve()),
                              imported_path=str(out / "lib" / rel),
                              imported_realpath=str((out / "lib" / rel).resolve()), sha256=digest(found))
    validate_provider_bindings(out / "lib", names, lambda n: resolved[n]["sha256"])
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    baseline_input = dict(lean=version, lean_sha=digest(Path(lean).resolve()),
                          checker_sha=digest(Path(checker).resolve()),
                          external={n: resolved[n]["sha256"] for n in names},
                          flags=["-j1", "-M10000", "-DwarningAsError=true"])
    baseline = stable(baseline_input)
    need(baseline == BASELINE, "accepted baseline changed; refusing to rebind old receipts")

    known, rejected, artifacts, visiting = {}, {}, {}, set()
    def visit(name):
        if name in known:
            return True
        if name in rejected:
            return False
        need(name not in visiting, "dependency cycle: " + name)
        visiting.add(name)
        m = modules[name]
        if not all(visit(d) for d in m["deps"]):
            rejected[name] = "unverified dependency"
            visiting.remove(name)
            return False
        path = out / "receipts" / (name + ".json")
        if not path.is_file():
            rejected[name] = "no receipt"
            visiting.remove(name)
            return False
        try:
            receipt = json.loads(path.read_bytes())
            expected = dict(source=digest(source(name)), baseline=baseline,
                            deps={d: known[d]["receipt_id"] for d in m["deps"]})
            need(receipt.get("inputs") == expected and expected["source"] == m["sha256"], "input binding")
            need(receipt.get("receipt_id") == stable({k: v for k, v in receipt.items() if k != "receipt_id"}),
                 "receipt content hash")
            need(olean(name).is_file() and digest(olean(name)) == receipt.get("olean"), "olean hash")
            need(receipt.get("status") == "VERIFIED" and receipt.get("compile_exit") == 0
                 and receipt.get("replay_exit") == 0 and receipt.get("audit_ok") is True, "acceptance gates")
            need(set(receipt["axioms"]) <= ALLOWED and receipt["audited"] >= m["audits"], "axiom audit")
            need(receipt["kind"] == m["kind"] and receipt["rows"] == m.get("rows", 0)
                 and receipt["new_rows"] == m.get("new_rows", 0), "receipt metadata")
            known[name] = receipt
            artifacts[name] = dict(source_sha256=expected["source"], olean_sha256=receipt["olean"],
                                   source_bytes=source(name).stat().st_size, olean_bytes=olean(name).stat().st_size,
                                   receipt_file_sha256=digest(path))
        except (RuntimeError, KeyError, ValueError, OSError) as error:
            rejected[name] = str(error)
        visiting.remove(name)
        return name in known
    for name in modules:
        visit(name)
    need("Final" in known, "Final has no matching valid receipt: " + rejected.get("Final", "missing"))
    required = set()
    def closure(name):
        if name not in required:
            required.add(name)
            for dep in modules[name]["deps"]:
                closure(dep)
    closure("Final")
    need(required <= set(known), "required Final dependency lacks valid evidence")

    covered, production_rows, numerator, blocks = set(legacy), set(), int(meta["old_value"]), []
    for name, m in sorted(modules.items()):
        if m["kind"] != "block" or name not in known:
            continue
        rows = set(ids[bisect.bisect_right(ids, m["lo"]):bisect.bisect_right(ids, m["hi"])])
        selected = rows - legacy
        need(not rows & production_rows and not selected & covered, "overlapping production interval: " + name)
        production_rows.update(rows)
        covered.update(selected)
        numerator += int(m["value"])
        blocks.append(name)
    pending = set(ids) - covered
    need(production_rows == set(ids) and covered == set(ids) and not pending, "coverage incomplete")
    need(numerator == TARGET, "aggregate numerator differs from target")
    verified_text = "".join(f"{n}\n" for n in sorted(covered)).encode()
    need((out / "verified_ids.txt").read_bytes() == verified_text, "verified ID file disagrees with union")
    need((out / "pending_ids.txt").read_bytes() == b"", "pending ID file is not empty")
    need(state["final_kernel_verified"] is True and state["status"] == "COMPLETE"
         and state["verified_ids"] == 98668 and state["pending_ids"] == 0
         and state["verified_blocks"] == blocks and int(state["certified_block_numerator"]) == TARGET,
         "saved state does not match final evidence")
    log_count = meta["already_checked_log_pairs"] + sum(modules[n]["keys"] for n in known
                   if modules[n]["kind"] == "log" and not modules[n].get("legacy"))
    shape_count = sum(modules[n]["keys"] for n in known if modules[n]["kind"] == "shape")
    need(log_count == 43157 == state["verified_log_pairs"] and shape_count == 11743 == state["verified_shapes"],
         "shared-table coverage incomplete or stale")

    final_files = {}
    for name, path in [("Final.lean", source("Final")),
                       ("Final.compile.log", out / "buildlogs/Final.compile.log"),
                       ("Final.replay.log", out / "buildlogs/Final.replay.log")]:
        data = path.read_bytes()
        final_files[name] = dict(sha256=hashlib.sha256(data).hexdigest(), bytes=len(data), text=data.decode())
    log = final_files["Final.compile.log"]["text"]
    ax = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log, re.S)
    axioms = sorted({x.strip() for group in ax for x in group.split(",") if x.strip()})
    audited = len(ax) + log.count("does not depend on any axioms")
    need(axioms == known["Final"]["axioms"] and audited == known["Final"]["audited"],
         "Final compile log audit differs from receipt")
    final_receipt = known["Final"]
    evidence = dict(
        schema="F073-final-evidence-v1", created_utc=datetime.now(timezone.utc).isoformat(),
        evidence_boundary="Python checks archival consistency only, not a Lean proof. Compilation and independent "
            "kernel replay are the pre-existing valid receipts. This exporter performs no compilation/replay "
            "and no complete transitive audit of external imports.",
        checkpoint_theorem=dict(name="ImbalancedChen.P5OriginalRestoreThirdEnvelope.sourceRestoreTotal_bound",
            integral_name="ImbalancedChen.P5OriginalRestoreThirdEnvelope.sourceRestoreIntegral_bound",
            numerator=str(TARGET), strict_compile_exit=final_receipt["compile_exit"],
            independent_replay_exit=final_receipt["replay_exit"], source_sha256=final_receipt["inputs"]["source"],
            olean_sha256=final_receipt["olean"], receipt_id=final_receipt["receipt_id"]),
        production_chunk=meta["chunk_size"], manifest=meta, plan=plan, state=state, receipts=known,
        invalid_or_missing_receipts=rejected, required_final_closure=sorted(required),
        module_artifacts=artifacts, final_files=final_files,
        baseline=dict(sha256=baseline, inputs=baseline_input), providers=resolved,
        tool_paths=dict(lean=str(Path(lean).resolve()), leanchecker=str(Path(checker).resolve())),
        search_paths=dict(original=[str(p) for p in basepaths], effective=[str(out / "lib")] + [str(p) for p in basepaths]),
        file_sha256={**{n + ".json": hashlib.sha256(data).hexdigest() for n, data in raw.items()},
                     **{n: digest(project / n) for n in ("run_f073_full.py", "f073_preflight.py", "gen_f073_full.py")}},
        coverage=dict(canonical_ids=98668, distinct_ids=len(covered), legacy_ids=len(legacy),
            new_ids=len(covered - legacy), pending_ids=0, production_blocks=len(blocks), no_duplicate_ids=True,
            numerator=str(numerator), verified_ids_sha256=hashlib.sha256(verified_text).hexdigest(),
            pending_ids_sha256=digest(out / "pending_ids.txt")))
    payload = json.dumps(evidence, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    compressed = gzip.compress(payload, compresslevel=9, mtime=0)
    encoded = base64.b64encode(compressed)
    export = out / "export"
    export.mkdir(exist_ok=True)
    (export / "f073-final-evidence.json.gz").write_bytes(compressed)
    (export / "f073-final-evidence.json.gz.b64").write_bytes(encoded)
    print(json.dumps(dict(status="ARCHIVE_INTEGRITY_CHECKED_NOT_A_NEW_PROOF", valid_receipts=len(known),
        required_modules=len(required), json_bytes=len(payload), json_sha256=hashlib.sha256(payload).hexdigest(),
        gzip_bytes=len(compressed), gzip_sha256=hashlib.sha256(compressed).hexdigest(),
        base64_bytes=len(encoded), base64_path=str(export / "f073-final-evidence.json.gz.b64")), indent=2))


if __name__ == "__main__":
    main()
