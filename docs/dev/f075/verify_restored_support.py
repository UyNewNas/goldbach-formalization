#!/usr/bin/env python3
"""Compile and replay four new F075 modules and one synchronized provider.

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
    modules = ["P2LowerCanonicalRetainedTrace",
               "P5OriginalRestoreLevelCeiling", "P5OriginalRestoredRetainedSupport",
               "P5OriginalPolicyRoundedSupport", "P5OriginalSourceBankRestoredSupport"]
    results = []
    for module in modules:
        source = root / "ImbalancedChen" / (module + ".lean")
        olean = lib / "ImbalancedChen" / (module + ".olean")
        if olean.is_symlink():
            raise RuntimeError("refusing to overwrite a linked accepted provider")
        compile_result = run([lean, *flags, "-o", str(olean),
                              str(source.relative_to(root))], root,
                             out / (module + ".compile.log"))
        replay_result = run([checker, "ImbalancedChen." + module], root,
                            out / (module + ".replay.log"))
        results.append(dict(module="ImbalancedChen." + module,
                            kind=("existing_provider_compatibility_sync"
                                  if module == "P2LowerCanonicalRetainedTrace"
                                  else "new_f075_support"),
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
    for module in ["P5OriginalRestoreLayerSum", "P5OriginalStartsOwnCubeRestore",
                   "P5OriginalStartsRoundedSupport"]:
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
