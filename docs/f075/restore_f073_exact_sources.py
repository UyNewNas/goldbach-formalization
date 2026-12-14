#!/usr/bin/env python3
"""Recover the existing F073 accepted source closure; NEVER generate witnesses.

Default: read-only preflight of the current project. --source-dir names the
original generated F073Auto directory. --install copies only hash-identical
missing source files, after checking the entire closure and six providers.
This script does not invoke the generator, Lean, or leanchecker; a separate
new build and replay are still required on the destination environment.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

PIN = "d6624404e9da76037988da03233e063ede3ac75a"
EVIDENCE_SHA = "cc90c94903bdb93268979ef5e3195e8768df8189079c3d5cd5b8cc5b370c7d79"
BASELINE = "12f25708eb6244c59e0370fda2f2f927a21f5b8160d72595de5ccb4e20bbed66"
TARGET = "5900940623085383187303"
FINAL_RECEIPT = "db0ab6c5e8ed0d1e5968eb9d40ac4f62ff9d68b0ca91f4406aa874e5ba5af979"
PREFIX = "ImbalancedChen.F073Auto."
CHECKPOINT = Path("docs/dev/f073/checkpoints")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def need(ok, message):
    if not ok:
        raise ValueError(message)


def read_evidence(project):
    raw = (project / CHECKPOINT / "20261201-fullbank-final.json").read_bytes()
    need(sha(raw) == EVIDENCE_SHA, "original evidence SHA-256 mismatch")
    e = json.loads(raw)
    need(e["schema"] == "F073-final-evidence-v1", "wrong evidence schema")
    need(e["baseline"]["sha256"] == BASELINE, "baseline mismatch")
    need(e["coverage"]["canonical_ids"] == 98668
         and e["coverage"]["distinct_ids"] == 98668
         and e["coverage"]["pending_ids"] == 0
         and e["coverage"]["production_blocks"] == 49
         and e["coverage"]["no_duplicate_ids"] is True
         and str(e["coverage"]["numerator"]) == TARGET, "coverage mismatch")
    f = e["checkpoint_theorem"]
    need(f["strict_compile_exit"] == f["independent_replay_exit"] == 0
         and f["receipt_id"] == FINAL_RECEIPT
         and str(f["numerator"]) == TARGET, "Final receipt mismatch")
    need(len(e["receipts"]) == 121, "unexpected accepted receipt count")
    mods = e["plan"]["modules"]
    visiting, closure = set(), set()

    def visit(name):
        need(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name), "invalid module name")
        need(name not in visiting, "cycle in accepted module plan")
        if name in closure:
            return
        visiting.add(name)
        m, r, a = mods[name], e["receipts"][name], e["module_artifacts"][name]
        for dep in m["deps"]:
            visit(dep)
        need(r["status"] == "VERIFIED" and r["compile_exit"] == r["replay_exit"] == 0
             and r["audit_ok"] is True and set(r["axioms"]) <= ALLOWED,
             "old receipt did not pass: " + name)
        need(r["inputs"]["source"] == a["source_sha256"] == m["sha256"],
             "source binding mismatch: " + name)
        need(r["inputs"]["baseline"] == BASELINE and
             r["inputs"]["deps"] == {d: e["receipts"][d]["receipt_id"] for d in m["deps"]},
             "receipt dependency mismatch: " + name)
        need(r["olean"] == a["olean_sha256"], "object binding mismatch: " + name)
        need(sha(json.dumps({k: v for k, v in r.items() if k != "receipt_id"},
                            sort_keys=True).encode()) == r["receipt_id"],
             "receipt content mismatch: " + name)
        visiting.remove(name)
        closure.add(name)

    visit("Final")
    need(len(closure) == 119 and closure == set(e["required_final_closure"]),
         "incomplete original Final closure")
    need(e["receipts"]["Final"]["receipt_id"] == FINAL_RECEIPT, "wrong Final receipt")
    return e, sorted(closure)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project", type=Path, default=Path("."))
    ap.add_argument("--source-dir", type=Path)
    ap.add_argument("--install", action="store_true")
    args = ap.parse_args()
    project = args.project.resolve()
    target = project / "ImbalancedChen/F073Auto"
    e, closure = read_evidence(project)
    missing, mismatched, provider_errors, staged = [], [], [], {}
    for p, expected in e["manifest"]["providers"].items():
        file = project / "ImbalancedChen" / p
        if not file.is_file() or sha(file.read_bytes()) != expected:
            provider_errors.append(p)
    # The checkpoint itself is an exact original source, not a proof of
    # any of its dependencies. Only use it to supply the Final source.
    final_bytes = (project / CHECKPOINT / "Final.lean").read_bytes()
    need(sha(final_bytes) == e["checkpoint_theorem"]["source_sha256"],
         "Final checkpoint mismatch")
    need(final_bytes == e["final_files"]["Final.lean"]["text"].encode(),
         "Final checkpoint and evidence differ")
    for name in closure:
        f = target / (name + ".lean")
        expected = e["module_artifacts"][name]["source_sha256"]
        if f.is_file():
            if sha(f.read_bytes()) != expected:
                mismatched.append(str(f.relative_to(project)))
            continue
        src = args.source_dir / f.name if args.source_dir else None
        if name == "Final":
            data = final_bytes
        elif src is not None and src.is_file():
            data = src.read_bytes()
        else:
            missing.append(name)
            continue
        if sha(data) != expected:
            mismatched.append("source:" + name)
        else:
            staged[name] = data
    complete = not (missing or mismatched or provider_errors)
    # No writes at all unless the full source closure has passed. Never
    # replace an existing file, even if a race occurs after preflight.
    if args.install and complete:
        target.mkdir(parents=True, exist_ok=True)
        for name, data in staged.items():
            with (target / (name + ".lean")).open("xb") as stream:
                stream.write(data)
    installed = sum(1 for name in closure if (target / (name + ".lean")).is_file()
                    and sha((target / (name + ".lean")).read_bytes()) ==
                    e["module_artifacts"][name]["source_sha256"])
    report = dict(status="EXACT_SOURCE_CLOSURE_PRESENT" if complete and installed == 119
                  else "SOURCE_CLOSURE_NOT_INSTALLED",
                  historical_pin=PIN, required_modules=119,
                  installed_exact=installed, recoverable_exact=len(staged),
                  missing=missing, mismatched=mismatched, provider_errors=provider_errors,
                  source_bytes=sum(e["module_artifacts"][n]["source_bytes"] for n in closure),
                  proof_boundary="Historical receipts only; no new Lean build or replay.")
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if complete and installed == 119 else 42


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print("F073 exact recovery blocked: " + str(exc), file=sys.stderr)
        sys.exit(42)
