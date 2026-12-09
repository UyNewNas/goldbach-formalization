from pathlib import Path
import base64
import hashlib
import json
import subprocess
import tempfile

prior = Path('/workspace/f031-row15-d9-20261209.abgq2iw4')
identity_bytes = (prior / 'IMPORT_IDENTITY.json').read_bytes()
identity = json.loads(identity_bytes)
assert identity['count'] == len(identity['project_objects']) == 96
compiler = subprocess.check_output(['/opt/lean/bin/lean', '--version'], text=True).strip()
assert '4.33.0-rc1' in compiler and '62eed1db4d67327ec8120be05f1a1b0847d74561' in compiler
versions = {}
for name, expected in [('mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
                       ('goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
    actual = subprocess.check_output(['git', '-C', '/workspace/goldbach-line-a/.lake/packages/' + name,
                                      'rev-parse', 'HEAD'], text=True).strip()
    assert actual == expected
    versions[name] = actual

root = Path(tempfile.mkdtemp(prefix='f031-original-certificate-20261209.', dir='/workspace'))
for directory in ['src/ImbalancedChen', 'lib/ImbalancedChen', 'metrics', 'tools']:
    (root / directory).mkdir(parents=True)
objects = []
for item in identity['project_objects']:
    source = Path(item['resolved'])
    data = source.read_bytes()
    assert len(data) == item['bytes'] and hashlib.sha256(data).hexdigest() == item['sha256'], item['module']
    target = (root / 'lib' / Path(*item['module'].split('.'))).with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    target.symlink_to(source)
    objects.append({**item, 'path': str(target), 'new_this_round': False, 'prior_round_pin_match': True})
lean_path = [str(root / 'lib')] + identity['ordered_lean_path']
(root / 'lean-path.txt').write_text(':'.join(lean_path) + '\n')
(root / 'PRIOR_IMPORT_BINDING.json').write_text(json.dumps({
    'prior_workroot': str(prior), 'prior_import_identity_sha256': hashlib.sha256(identity_bytes).hexdigest(),
    'source_parent_commit': 'd0d4ac8af1244716b078fac1776f8f7dc5c00cba',
    'count': len(objects), 'objects': objects, 'old_objects_rebuilt': 0,
    'pin_mismatches': [], 'ordered_lean_path': lean_path,
}, indent=2) + '\n')
for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
             'tools/lean_cache.py', 'tools/lean_cache_imports.lean', 'run_modules.py']:
    (root / name).write_bytes((prior / name).read_bytes())

# SOURCE_PAYLOAD is set by the bounded upload wrapper. No accepted source is overwritten.
for name, value in SOURCE_PAYLOAD.items():
    target = root / 'src' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(base64.b64decode(value))
setup = {
    'workroot': str(root), 'prior_workroot': str(prior),
    'source_parent_commit': 'd0d4ac8af1244716b078fac1776f8f7dc5c00cba',
    'scope': 'F031 ORIGINAL Python certificate data; reused generic Lean acceptance and actual full fixedRows.drop18 consumer; finite premises explicit',
    'old_objects_verified': len(objects), 'old_objects_rebuilt': 0,
    'compiler': compiler, 'versions': versions,
    'sources': [{'path': name, 'sha256': hashlib.sha256(base64.b64decode(value)).hexdigest()}
                for name, value in SOURCE_PAYLOAD.items()],
}
(root / 'SETUP.json').write_text(json.dumps(setup, indent=2) + '\n')
print(json.dumps(setup))
