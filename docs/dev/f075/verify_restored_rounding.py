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
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--physical-density-only", action="store_true",
                        help="verify the direct F075 density consumer using accepted wall providers")
    mode.add_argument("--certified-starts", action="store_true",
                      help="verify full-bank gain and actual same-rho classical-tail consumers")
    mode.add_argument("--smoothed-starts", action="store_true",
                      help="verify the explicit same-rho smooth tail and whole-box auxiliary reserves")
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
    if args.certified_starts:
        flags[1] = "-M14000"
        modules = ["P5PrimeDivisorMeanCorrection", "P5OriginalU5PhysicalSupport",
                   "P5OriginalU5ProjectionReserve", "P5OriginalU5ClassicalBV",
                   "P5OriginalStartsClassicalTail", "P5OriginalSourceBankCertifiedGain",
                   "P5OriginalSourceBankCertifiedCount"]
    if args.smoothed_starts:
        flags[1] = "-M14000"
        reused = root / "ImbalancedChen/P3BM001ResidueSubpower.lean"
        if digest(reused) != "f00e97ecc342967939b6fe75b0b6f9d024ef9310c0de2ba5b5e10af2bb0b0271":
            raise RuntimeError("the accepted B divisor supplier's exact source has changed")
        modules = [
            "P5OriginalPrimeEndpointDivisors", "P5OriginalPrimeEndpointLogPayment",
            "P2OriginalCompactPhysicalGateTransfer", "P2OriginalSelectedMaskPhysicalSquares",
            "P2OriginalSelectedIntegerPrefixSquares", "P2OriginalSelectedNativeSmallExtension",
            "P2OriginalPostFifthRoughSquares", "P2OriginalSelectedFifthRoughBudget",
            "P2OriginalLowerNestedBufferedStages", "P2OriginalPairSourceReceiver",
            "P5NativeLowerData", "CurrentChenUpsilon6LogDomain",
            "CurrentChenP5U6CausalLevelGeometry", "CurrentChenP5CausalPrimeCorrectionPayment",
            "P2OriginalSelectedPairNativeData", "P2OriginalPairBufferedRootProvenance",
            "P3OriginalU5PhysicalModulusCap", "P4BPrimorialDivisorEnvelope",
            "P5OriginalU5PrimitiveRecentering", "P5OriginalU5ProjectionBudget",
            "P5OriginalU5NormalizedClassical", "P5OriginalU5TailSingletonPP",
            "P5OriginalU5SelectedTailSupport", "P5OriginalU5SelectedEndpoint",
            "P3BM001ResidueSubpower", "P5OriginalU5SelectedLowerTrim", "P2OriginalLowerBoxAuxiliary",
            "P5OriginalStartsSmoothTail", "P5OriginalSourceBankSmoothedCount"]
    if args.certified_starts or args.smoothed_starts:
        final = lib / "ImbalancedChen/F073Auto/Final.olean"
        if digest(final) != "a51438ad2863a43175832c53e9f733cbfa48462d130d369ac07556f57670c179":
            raise RuntimeError("the accepted F073 Final provider has changed")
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
                            kind=("smoothed_starts_consumer_or_reused_supplier"
                                  if args.smoothed_starts else
                                  "certified_starts_consumer_or_direct_supplier"
                                  if args.certified_starts else
                                  "existing_wall_provider_extension"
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
    found.update({name: "" for name in re.findall(
        r"'([^']+)' does not depend on any axioms", audit_text)})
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
    if args.certified_starts:
        providers += ["F073Auto.Final", "P5OriginalSourceBankRoundingLoss",
                      "P5OriginalSourceBankPhysicalDensity", "P5OriginalSourceBankRestoredCount",
                      "P5OriginalRestoreSourceBank", "P5OriginalStartsCommonBetaCount",
                      "Part3PrimeAPDistribution", "SingletonPrimeProductTransportP5"]
    if args.smoothed_starts:
        providers += ["F073Auto.Final", "P5OriginalSourceBankCertifiedCount",
                      "P5OriginalSourceBankCertifiedGain", "P5OriginalStartsClassicalTail"]
        compiled = {"ImbalancedChen." + name for name in modules}
        for module in modules:
            source = root / "ImbalancedChen" / (module + ".lean")
            imports = re.findall(r"^import (ImbalancedChen\.\S+)$", source.read_text(), re.M)
            providers += [name.removeprefix("ImbalancedChen.") for name in imports
                          if name not in compiled]
        providers = sorted(set(providers))
    for module in providers:
        path = lib / "ImbalancedChen" / (module.replace(".", "/") + ".olean")
        external["ImbalancedChen." + module] = dict(
            olean_path=str(path.resolve()), olean_sha256=digest(path))
    if args.smoothed_starts:
        other_imports = set()
        for module in modules:
            source = root / "ImbalancedChen" / (module + ".lean")
            other_imports.update(name for name in re.findall(
                r"^(?:public )?import (\S+)$", source.read_text(), re.M)
                if not name.startswith("ImbalancedChen."))
        for name in sorted(other_imports):
            relative = Path(name.replace(".", "/") + ".olean")
            paths = [Path(base) / relative for base in
                     os.environ.get("LEAN_PATH", "").split(os.pathsep) if base]
            path = next((path for path in paths if path.is_file()), None)
            if path is None:
                raise RuntimeError("missing direct external provider " + name)
            external[name] = dict(olean_path=str(path.resolve()),
                                  olean_sha256=digest(path))
    report = dict(status="VERIFIED", modules=results,
                  audit=dict(**audit_result, declarations=expected,
                             axioms={k: [x.strip() for x in v.split(",") if x.strip()]
                                     for k, v in found.items()},
                             source_sha256=digest(audit)),
                  lean_version=subprocess.check_output([lean, "--version"], text=True).strip(),
                  lean_sha256=digest(Path(lean).resolve()),
                  leanchecker_sha256=digest(Path(checker).resolve()),
                  flags=flags, external_providers=external,
                  lean_path=os.environ.get("LEAN_PATH", ""),
                  evidence_boundary="Target strict compilation, selected dependency axiom audit, "
                      "and independent target-module leanchecker replay; imported providers are "
                      "reused by exact object hash. This is not a full transitive source rebuild "
                      "or a new certification of the F073 numeric DAG.")
    receipt.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(dict(status="VERIFIED", modules=len(results),
                         audited=len(expected), receipt_sha256=digest(receipt))), flush=True)


if __name__ == "__main__":
    main()
