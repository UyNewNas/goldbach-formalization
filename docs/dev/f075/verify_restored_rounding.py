#!/usr/bin/env python3
"""Compile and replay actual source-bank rounding and grouped-count proofs.

Run with the pinned toolchain and accepted providers on LEAN_PATH. The
output library must be an existing merged ImbalancedChen namespace, as
documented in the result report. This orchestration is not a Lean proof.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def run(command, cwd, log):
    start = time.monotonic()
    with log.open("w") as output:
        process = subprocess.run(command, cwd=cwd, stdout=output,
                                 stderr=subprocess.STDOUT, timeout=240)
    result = dict(exit_code=process.returncode,
                  seconds=round(time.monotonic() - start, 3),
                  log_sha256=digest(log))
    if process.returncode:
        raise RuntimeError(f"{command[0]} failed: {log.read_text()[-8000:]}")
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--output-lib", type=Path, required=True)
    parser.add_argument("--audit", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--physical-density-only", action="store_true",
                        help="verify the direct F075 density consumer using accepted wall providers")
    args = parser.parse_args()
    root, lib, audit, out = (p.resolve() for p in
                            [args.source_root, args.output_lib, args.audit, args.out])
    out.mkdir(parents=True, exist_ok=True)
    receipt = out / "receipt.json"
    receipt.unlink(missing_ok=True)
    lean, checker = shutil.which("lean"), shutil.which("leanchecker")
    if not lean or not checker:
        raise RuntimeError("pinned lean and leanchecker must be available")
    flags = ["-j1", "-M10000", "-DwarningAsError=true", "-DautoImplicit=false"]
    modules = ["P5OriginalStartsRoundingWalls", "P5OriginalRestorePickWalls",
               "P5OriginalRestoredTraceStability", "P5OriginalSourceBankRoundingLoss",
               "P5OriginalSourceBankRestoredCount"]
    if args.physical_density_only:
        modules = ["P5OriginalSourceBankPhysicalDensity"]
    results = []
    for module in modules:
        source = root / "ImbalancedChen" / (module + ".lean")
        olean = lib / "ImbalancedChen" / (module + ".olean")
        if olean.is_symlink():
            raise RuntimeError("refusing to overwrite a linked accepted provider")
        forbidden = re.findall(r"\b(?:axiom|sorry|admit|native_decide|unsafe)\b", source.read_text())
        if forbidden:
            raise RuntimeError("forbidden source token in " + module + ": " + repr(forbidden))
        compile_result = run([lean, *flags, "-o", str(olean),
                              str(source.relative_to(root))], root,
                             out / (module + ".compile.log"))
        replay_result = run([checker, "ImbalancedChen." + module], root,
                            out / (module + ".replay.log"))
        results.append(dict(module="ImbalancedChen." + module,
                            kind=("existing_wall_provider_extension"
                                  if module == "P5OriginalStartsRoundingWalls"
                                  else "new_f075_restored_rounding"),
                            source_sha256=digest(source), olean_sha256=digest(olean),
                            compile=compile_result, replay=replay_result))
        print(json.dumps(results[-1]), flush=True)
    audit_result = run([lean, *flags, str(audit)], root, out / "axioms.log")
    audit_text = (out / "axioms.log").read_text()
    expected = re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M)
    found = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                            audit_text, re.S))
    if set(found) != set(expected):
        raise RuntimeError("axiom audit did not cover every expected declaration")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, axioms in found.items():
        actual = {x.strip() for x in axioms.split(",") if x.strip()}
        if actual - allowed:
            raise RuntimeError("unexpected axioms for " + name + ": " + repr(actual))
    external = {}
    providers = ["P5OriginalStartsRoundedSupport", "AffinePrimeWallReserve",
                 "P5OriginalRestoreLevelCeiling", "P5OriginalRestoredRetainedSupport",
                 "PrimeHistoryLogCoordinates", "P5OriginalPolicyRoundedSupport",
                 "P5OriginalSourceBankRestoredSupport"]
    if args.physical_density_only:
        providers += ["P5OriginalStartsRoundingWalls", "P5OriginalRestorePickWalls",
                      "P5OriginalRestoredTraceStability", "P5OriginalSourceBankRoundingLoss"]
    for module in providers:
        path = lib / "ImbalancedChen" / (module + ".olean")
        external["ImbalancedChen." + module] = dict(
            olean_path=str(path.resolve()), olean_sha256=digest(path))
    report = dict(status="VERIFIED", modules=results,
                  audit=dict(**audit_result, declarations=expected,
                             axioms={k: [x.strip() for x in v.split(",")]
                                     for k, v in found.items()},
                             source_sha256=digest(audit)),
                  lean_version=subprocess.check_output([lean, "--version"], text=True).strip(),
                  lean_sha256=digest(Path(lean).resolve()),
                  leanchecker_sha256=digest(Path(checker).resolve()),
                  flags=flags, external_providers=external,
                  lean_path=os.environ.get("LEAN_PATH", ""))
    receipt.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(dict(status="VERIFIED", modules=len(results),
                         audited=len(expected), receipt_sha256=digest(receipt))), flush=True)


if __name__ == "__main__":
    main()
