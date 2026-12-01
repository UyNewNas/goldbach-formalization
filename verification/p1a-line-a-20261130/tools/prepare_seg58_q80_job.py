"""Print a bounded P1 job for specified checked manifest 58 Q80 leaves or joins."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re


MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
SHA = re.compile(r"[0-9a-f]{64}")
RANGE_NS = "ImbalancedChen.P1OriginalFourthManifest58Q80"
CORE = "P1OriginalFourthQ80ArchiveRanges"
BRIDGE = "P1OriginalFourthManifest58Q80Range"


def checked_source(path, expected=None):
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if expected is not None and expected != digest:
        raise ValueError(f"source differs from its manifest at {path}")
    return digest, base64.b64encode(gzip.compress(raw, compresslevel=9, mtime=0)).decode()


def module_entry(where, name, theorem, expected=None):
    if MODULE.fullmatch(name) is None:
        raise ValueError("invalid module identifier")
    if re.fullmatch(r"[A-Za-z][A-Za-z0-9_.]*", theorem) is None:
        raise ValueError("invalid theorem name")
    digest, encoded = checked_source(where / (name + ".lean"), expected)
    if SHA.fullmatch(digest) is None:
        raise ValueError("invalid source digest")
    return (name, theorem, digest, encoded)


def command(entries, parallel_names, export, save_cache, restore):
    header = """set -euo pipefail
ram=${SEG58_Q80_ROOT:-/tmp/p1a-q80-seg58-20261202}
qa=/workspace/p1a-f037-q80-20261201
blocks=/workspace/p1a-f037-blocks-20261201
q=/workspace/p1a-line-a-20261130/changed-parent-range-next/a-density-20261201-c658-v2
src="$ram/src"
cache="${SEG58_Q80_CACHE:-/workspace/p1a-f037-seg58-q80-cache-20261202}"
mkdir -p "$src/ImbalancedChen" "$ram/lib"
cp -asn "$qa/lib/." "$ram/lib/"
cp -asn "$blocks/lib/." "$ram/lib/"
export PATH="/workspace/toolchains/lean-4.33.0-rc1-linux/bin:$PATH"
export LEAN_PATH="$ram/lib:$(cat "$q/lean-path.txt")"
df -h "$ram" /workspace
"""
    check = """check_one() {
  local n="$1" thm="$2" sha="$3"
  local p="$src/ImbalancedChen/$n.lean"
  local obj="$ram/lib/ImbalancedChen/$n.olean"
  printf 'checking %s\\n' "$n"
  printf '%s  %s\\n' "$sha" "$p" | sha256sum -c
  time lean -j1 -M12600 -DwarningAsError=true -DautoImplicit=false --root="$src" -o "$obj" "$p"
  sha256sum "$obj"
  time leanchecker --verbose "ImbalancedChen.$n"
  printf 'import ImbalancedChen.%s\\n#print axioms %s\\n' "$n" "$thm" > "$src/Audit_$n.lean"
  local audit_log="$src/Audit_$n.log"
  lean -j1 -DwarningAsError=true -DautoImplicit=false --root="$src" "$src/Audit_$n.lean" > "$audit_log"
  cat "$audit_log"
  python3 - "$thm" "$audit_log" <<'CHECK_AXIOMS'
import pathlib, re, sys
theorem, path = sys.argv[1:]
text = pathlib.Path(path).read_text()
match = re.search("'" + re.escape(theorem) + r"' depends on axioms: \\[([^\\]]*)\\]", text)
if match is None:
    if f"'{theorem}' does not depend on any axioms" not in text:
        raise SystemExit("no audit result for expected exported theorem")
else:
    axioms = {value.strip() for value in match[1].split(",") if value.strip()}
    if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"unexpected dependencies for {theorem}: {sorted(axioms)}")
CHECK_AXIOMS
  printf 'validated %s\\n' "$n"
  if test "$save_cache" = 1; then
    mkdir -p "$cache"
    gzip -n -9 -c "$obj" > "$cache/$n.olean.gz.stage"
    mv "$cache/$n.olean.gz.stage" "$cache/$n.olean.gz"
    printf 'cached %s %s %s\\n' "$n" "$sha" "$(sha256sum "$obj" | cut -c1-64)"
    printf 'cache-bytes %s %s\\n' "$n" "$(wc -c < "$cache/$n.olean.gz")"
  fi
}
"""
    out = [header.rstrip(), f"save_cache={int(save_cache)}", check.rstrip()]
    if restore:
        for n, digest in restore:
            out.append(f'''obj="$ram/lib/ImbalancedChen/{n}.olean"
if ! test -f "$obj"; then
  gzip -d -c "$cache/{n}.olean.gz" > "$obj.stage"
  printf "%s  %s\\n" "{digest}" "$obj.stage" | sha256sum -c
  mv "$obj.stage" "$obj"
else
  printf "%s  %s\\n" "{digest}" "$obj" | sha256sum -c
fi''')
    for i, (name, _thm, digest, encoded) in enumerate(entries):
        out.append(f"""if ! test -f "$src/ImbalancedChen/{name}.lean"; then
  base64 -d <<'BLOCK{i}' | gzip -d > "$src/ImbalancedChen/{name}.lean"
{encoded}
BLOCK{i}
fi
printf '%s  %s\\n' '{digest}' "$src/ImbalancedChen/{name}.lean" | sha256sum -c""")
    workers = []
    for name, theorem, digest, _code in entries:
        if name in parallel_names:
            workers.append(f"worker{len(workers)}")
            out.append(f"check_one {name} {theorem} {digest} &")
            out.append(f"{workers[-1]}=$!")
        else:
            if workers:
                out.append("status=0")
                out += [f'wait "${worker}" || status=$?' for worker in workers]
                out.append('test "$status" -eq 0')
                workers.clear()
            out.append(f"check_one {name} {theorem} {digest}")
    if workers:
        out.append("status=0")
        out += [f'wait "${worker}" || status=$?' for worker in workers]
        out.append('test "$status" -eq 0')
    if export:
        for name, *_ in entries:
            obj = f'"$ram/lib/ImbalancedChen/{name}.olean"'
            out.append(f"""printf 'EXPORT %s ' {name}
sha256sum {obj} | cut -c1-64 | tr '\\n' ' '
gzip -n -9 -c {obj} | base64 -w0
printf '\\n'""")
    return "\n".join(out) + "\n"


def generate(args):
    manifest = json.loads((args.directory / "manifest.json").read_bytes())
    selected = []
    if args.core:
        selected.append(module_entry(args.core, CORE, "ImbalancedChen.P1OriginalFourthQ80ArchiveRanges.gain_le_of_admitted"))
        selected.append(module_entry(args.core, BRIDGE, "ImbalancedChen.P1OriginalFourthManifest58Q80Range.manifest58_subrange_exact_gain_le"))
    leaves = manifest["leaves"]
    parallel_names = set()
    if args.begin is not None:
        for i, leaf in enumerate(leaves):
            if leaf["start"] == args.begin:
                chosen = leaves[i:i + args.count]
                break
        else:
            raise ValueError("begin must name a generated leaf boundary")
        for leaf in chosen:
            name = leaf["module"]
            selected.append(module_entry(args.directory, name, f"{RANGE_NS}.{leaf['theorem']}", leaf["source_sha256"]))
            if args.parallel:
                parallel_names.add(name)
    if args.join:
        joins = {p["module"]: p for wave in manifest["joins"] for p in wave if "imports" in p}
        part = joins[args.join]
        selected.append(module_entry(args.directory, part["module"], f"{RANGE_NS}.{part['theorem']}", part["source_sha256"]))
    if args.assembly:
        last = manifest["assembly"]
        selected.append(module_entry(args.directory, last["module"], f"{RANGE_NS}.{last['theorem']}", last["source_sha256"]))
    if not selected:
        raise ValueError("choose at least one generated gate")
    restore = []
    if args.restore:
        for entry in json.loads(args.restore.read_bytes()):
            n, h = entry["module"], entry["olean_sha256"]
            if MODULE.fullmatch(n) is None or SHA.fullmatch(h) is None:
                raise ValueError("invalid restored object receipt")
            restore.append((n, h))
    print(command(selected, parallel_names, args.export, args.save_cache, restore), end="")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("directory", type=Path)
    p.add_argument("--core", type=Path)
    p.add_argument("--begin", type=int)
    p.add_argument("--count", type=int, choices=(1, 2), default=1)
    p.add_argument("--join")
    p.add_argument("--assembly", action="store_true")
    p.add_argument("--parallel", action="store_true")
    p.add_argument("--export", action="store_true")
    p.add_argument("--save-cache", action="store_true")
    p.add_argument("--restore", type=Path)
    generate(p.parse_args())
