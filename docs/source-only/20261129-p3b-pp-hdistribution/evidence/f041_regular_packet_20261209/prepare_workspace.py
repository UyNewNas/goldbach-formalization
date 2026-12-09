"""Prepare the bounded original regular-packet overlay; rebuild no dependency."""
import base64
import hashlib
import json
from pathlib import Path
import sys
import zlib

w = Path('/workspace/b-f041-regular-packet-20261209-r1')
parent = Path('/workspace/b-f041-holomorphic-trace-20261209-r1')
assert not w.exists(), 'Never overwrite an existing workspace'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
parent_path = parent / 'lean-path.txt'
assert sha(parent_path) == '0ac1746fef86b2259d6f26418f06e4156ac8b7437235706b3b556ff11e58708c'
payload = json.loads(zlib.decompress(base64.b64decode(sys.argv[1])))
for d in ['src/ImbalancedChen', 'lib/ImbalancedChen', 'logs']:
    (w / d).mkdir(parents=True, exist_ok=True)
for rel, content in payload.items():
    p = w / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(content.encode())
parent_roots = parent_path.read_text().strip().split(':')
aliases = 0
for root in parent_roots:
    directory = Path(root) / 'ImbalancedChen'
    if not directory.is_dir():
        continue
    for source in sorted(directory.rglob('*')):
        if not source.is_file():
            continue
        dest = w / 'lib/ImbalancedChen' / source.relative_to(directory)
        if dest.exists() or dest.is_symlink():
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.symlink_to(source.resolve())
        aliases += 1
bindings = json.loads((w / 'reuse-source-metadata.json').read_text())
for rec in bindings:
    obj = w / 'lib' / (rec['module'].replace('.', '/') + '.olean')
    assert obj.is_file()
    assert sha(obj) == rec['expected_object_sha256'], rec['module']
lean_path = str(w / 'lib') + ':' + parent_path.read_text().strip()
(w / 'lean-path.txt').write_text(lean_path + '\n')
setup = {
    'baseline_commit': '235fefcc2d50d7fd536f92e18cf7e179d010798d',
    'base': str(w), 'parent': str(parent), 'existing_aliases': aliases,
    'parent_lean_path_sha256': sha(parent_path),
    'restored_source_count': 0, 'old_dependency_rebuild_count': 0,
    'reused_bound_modules': len(bindings), 'old_sources_modified': False,
}
(w / 'setup-record.json').write_text(json.dumps(setup, indent=2) + '\n')
print(json.dumps(setup), flush=True)
