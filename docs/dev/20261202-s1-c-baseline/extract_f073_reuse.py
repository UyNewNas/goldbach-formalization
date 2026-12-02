"""Extract archived accepted F073 bindings; no compilation or certification.

Receipt fingerprint semantics are the original run_f073_full.py `stable`:
sha256(json.dumps(record_without_receipt_id, sort_keys=True).encode()).
"""
from pathlib import Path
import argparse
import hashlib
import json

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--source", type=Path,
                    default=HERE.parent / "f073/checkpoints/20261201-fullbank-final.json")
SOURCE = parser.parse_args().source
raw = SOURCE.read_bytes()
sha = hashlib.sha256(raw).hexdigest()
blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
assert len(raw) == 306739
assert sha == "cc90c94903bdb93268979ef5e3195e8768df8189079c3d5cd5b8cc5b370c7d79"
assert blob == "e4054dd623e2acf2702367b96af7f9a8ff401bba"
d = json.loads(raw)
required = d["required_final_closure"]
assert len(required) == len(set(required)) == 119
assert set(d["receipts"]) - set(required) == {"Bench512", "Bench1024"}
assert set(d["module_artifacts"]) - set(required) == {"Bench512", "Bench1024"}
assert "Bench2048" in required
assert d["receipts"]["Block000"]["inputs"]["deps"] == {
    "Bench2048": d["receipts"]["Bench2048"]["receipt_id"]}

def digest_bytes(b):
    return hashlib.sha256(b).hexdigest()

def stable(x):
    return digest_bytes(json.dumps(x, sort_keys=True).encode())

assert stable(d["baseline"]["inputs"]) == d["baseline"]["sha256"]
modules = {}
dependency_links_verified = 0
for name in required:
    rec = d["receipts"][name]
    art = d["module_artifacts"][name]
    plan = d["plan"]["modules"][name]
    assert rec["status"] == "VERIFIED"
    assert rec["compile_exit"] == rec["replay_exit"] == 0
    assert rec["audit_ok"] is True
    assert set(rec["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    assert stable({k: v for k, v in rec.items() if k != "receipt_id"}) == rec["receipt_id"]
    receipt_file_sha = digest_bytes((json.dumps(rec, sort_keys=True, indent=2)+"\n").encode())
    assert receipt_file_sha == art["receipt_file_sha256"]
    assert rec["inputs"]["source"] == art["source_sha256"] == plan["sha256"]
    assert rec["olean"] == art["olean_sha256"]
    assert rec["inputs"]["baseline"] == d["baseline"]["sha256"]
    assert set(rec["inputs"]["deps"]) == set(plan["deps"])
    for dep, fingerprint in rec["inputs"]["deps"].items():
        assert dep in required
        assert fingerprint == d["receipts"][dep]["receipt_id"]
        dependency_links_verified += 1
    source_obj = d["final_files"].get(name+".lean")
    embedded = isinstance(source_obj, dict) and isinstance(source_obj.get("text"), str)
    if embedded:
        text_bytes = source_obj["text"].encode()
        assert len(text_bytes) == art["source_bytes"] == source_obj["bytes"]
        assert digest_bytes(text_bytes) == art["source_sha256"] == source_obj["sha256"]
    full_name = "ImbalancedChen.F073Auto." + name
    modules[full_name] = {
        "source_sha256": art["source_sha256"],
        "source_bytes": art["source_bytes"],
        "olean_sha256": art["olean_sha256"],
        "olean_bytes": art["olean_bytes"],
        "receipt_fingerprint": rec["receipt_id"],
        "receipt_file_sha256": art["receipt_file_sha256"],
        "source_exact_text_in_checkpoint_json": embedded,
    }

assert [k for k, v in modules.items() if v["source_exact_text_in_checkpoint_json"]] == ["ImbalancedChen.F073Auto.Final"]
out = {
    "schema": "F073-119-archived-reuse-bindings-v1",
    "status": "ARCHIVED_RECEIPTS_SELF_CONSISTENT_RUNTIME_BINDING_PENDING",
    "repository": "UyNewNas/goldbach-formalization",
    "commit": "b6a454b7e12d9b3bb4834a3e9c4abec455c1cb0f",
    "checkpoint_path": "docs/dev/f073/checkpoints/20261201-fullbank-final.json",
    "checkpoint_git_blob": blob,
    "checkpoint_tree": "05e5cfa5491da86572c5118c93fc4bfffb9d141d",
    "checkpoint_bytes": len(raw),
    "checkpoint_sha256": sha,
    "runner_path": "docs/dev/f073/run_f073_full.py",
    "runner_git_blob": "9498e42e05a68e05e702600a67baf7352b387d06",
    "receipt_fingerprint_algorithm": "SHA256(UTF8(json.dumps(receipt_without_receipt_id, sort_keys=True)))",
    "receipt_file_sha256_algorithm": "SHA256(UTF8(json.dumps(receipt, sort_keys=True, indent=2) + newline))",
    "required_count": len(modules),
    "excluded_unneeded_verified_benchmarks": ["Bench1024", "Bench512"],
    "retained_required_benchmark": "Bench2048: Block000 directly imports its accepted proof",
    "source_texts_embedded_count": 1,
    "source_texts_not_embedded_count": 118,
    "embedded_source_json_pointers": {"ImbalancedChen.F073Auto.Final": "/final_files/Final.lean/text"},
    "all_119_archived_receipts": {
        "status": "VERIFIED", "strict_compile_exit": 0, "independent_replay_exit": 0,
        "audit_ok": True, "axioms_subset": ["propext", "Classical.choice", "Quot.sound"],
        "receipt_fingerprints_recomputed": 119, "receipt_file_sha256_recomputed": 119,
        "source_hash_receipt_plan_artifact_matches": 119,
        "olean_hash_receipt_artifact_matches": 119,
        "baseline_fingerprint_matches": 119,
        "direct_dependency_receipt_fingerprint_links_verified": dependency_links_verified,
        "source_runtime_checks_by_this_worker": 0, "olean_runtime_checks_by_this_worker": 0,
    },
    "runtime_source_root": "/workspace/mainline-c-starts-beta-20261130/f073-auto/src",
    "runtime_olean_root": "/workspace/mainline-c-starts-beta-20261130/f073-auto/lib",
    "runtime_path_rule": "Replace dots in module name with '/' and append .lean or .olean under the corresponding root.",
    "baseline": d["baseline"],
    "external_providers": d["providers"],
    "checkpoint_theorem": d["checkpoint_theorem"],
    "archived_coverage_reused_only": d["coverage"],
    "new_numerical_coverage": 0,
    "compiler_or_kernel_run_by_this_worker": False,
    "evidence_boundary": "Only immutable Git bytes, existing receipt fingerprints, internal dependency links and archived hash identities were checked. The root must compare present runtime source and olean bytes before counting them as current compiled dependency bindings. No re-certification and no new numerical coverage.",
    "modules": modules,
}
dest = HERE / "f073-reuse-bindings.json"
dest.write_text(json.dumps(out, indent=2, sort_keys=True)+"\n")
print(json.dumps({
    "path": str(dest), "bytes": dest.stat().st_size,
    "sha256": digest_bytes(dest.read_bytes()),
    "required": len(modules), "fingerprints_recomputed": len(modules),
    "receipt_file_hashes_recomputed": len(modules),
    "embedded_source_modules": [k for k,v in modules.items() if v["source_exact_text_in_checkpoint_json"]],
    "excluded": out["excluded_unneeded_verified_benchmarks"],
    "new_numerical_coverage": 0,
}, indent=2))
