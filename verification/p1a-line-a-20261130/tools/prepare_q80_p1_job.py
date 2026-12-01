"""Print a small resumable P1 job for one or two generated Q80 blocks."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re


MODULE_NAME = re.compile(r"^[A-Za-z0-9_]+$")


def certified_source(directory, module, sha):
    if not MODULE_NAME.fullmatch(module) or not re.fullmatch(r"[0-9a-f]{64}", sha):
        raise ValueError("unexpected generated module or hash")
    data = (directory / (module + ".lean")).read_bytes()
    if hashlib.sha256(data).hexdigest() != sha:
        raise ValueError(f"generated module {module} does not match its manifest")
    return base64.b64encode(gzip.compress(data, compresslevel=9, mtime=0)).decode()


def job_script(directory, entries, parallel):
    header = """set -euo pipefail
base=${Q80_LEAN_BASE:-/workspace/p1a-f037-q80-20261201}
q=${Q80_LEAN_PATH_DIR:-/workspace/p1a-line-a-20261130/changed-parent-range-next/a-density-20261201-c658-v2}
src="$base/row-numeric-resume"
mkdir -p "$src/ImbalancedChen"
export PATH="/workspace/toolchains/lean-4.33.0-rc1-linux/bin:$PATH"
export LEAN_PATH="$base/lib:$(cat "$q/lean-path.txt")"
df -h /workspace | tail -1

check_one() {
  local n="$1" sha="$2" decl="$3"
  local p="$src/ImbalancedChen/$n.lean"
  local obj="$base/lib/ImbalancedChen/$n.olean"
  echo "checking $n"
  printf '%s  %s\\n' "$sha" "$p" | sha256sum -c
  time lean -j1 -M13200 -DwarningAsError=true -DautoImplicit=false --root="$src" -o "$obj" "$p"
  sha256sum "$obj"
  time leanchecker --verbose "ImbalancedChen.$n"
  local audit="$src/Audit_$n.lean"
  printf 'import ImbalancedChen.%s\\n#print axioms ImbalancedChen.P1OriginalFourthQ80PrefixBlocks.%s\\n' "$n" "$decl" > "$audit"
  lean -j1 -DwarningAsError=true -DautoImplicit=false --root="$src" "$audit"
  echo "validated $n"
}
"""
    out = [header.rstrip()]
    for i, spec in enumerate(entries):
        n, sha = spec["module"], spec["source_sha256"]
        if not MODULE_NAME.fullmatch(spec["theorem"]):
            raise ValueError("unexpected generated theorem name")
        encoded = certified_source(directory, n, sha)
        out.append(f"""base64 -d <<'BLOCK{i}' | gzip -d > "$src/ImbalancedChen/{n}.lean"
{encoded}
BLOCK{i}""")
    if parallel:
        for i, spec in enumerate(entries):
            out.append(f"check_one {spec['module']} {spec['source_sha256']} {spec['theorem']} &")
            out.append(f"worker{i}=$!")
        out.append("status=0")
        for i in range(len(entries)):
            out.append(f'wait "$worker{i}" || status=$?')
        out.append('exit "$status"')
    else:
        for spec in entries:
            out.append(f"check_one {spec['module']} {spec['source_sha256']} {spec['theorem']}")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("directory", type=Path)
    p.add_argument("--begin", type=int)
    p.add_argument("--count", type=int, choices=(1, 2), default=1)
    p.add_argument("--parallel", action="store_true")
    p.add_argument("--assembly", action="store_true")
    args = p.parse_args()
    manifest = json.loads((args.directory / "manifest.json").read_bytes())
    blocks = manifest["blocks"]
    if args.assembly:
        highest = blocks[-1]["stop"]
        entries = [{
            "module": manifest["assembly"], "source_sha256": manifest["assembly_sha256"],
            "theorem": f"original_first{highest}_gain_le",
        }]
    else:
        for i, block in enumerate(blocks):
            if block["start"] == args.begin:
                entries = blocks[i:i + args.count]
                break
        else:
            raise ValueError("begin must name a block boundary in the manifest")
    print(job_script(args.directory, entries, args.parallel and len(entries) > 1), end="")
