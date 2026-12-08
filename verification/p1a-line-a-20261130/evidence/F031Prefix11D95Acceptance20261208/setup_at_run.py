from pathlib import Path
import tempfile, json, hashlib, subprocess

prior = Path('/workspace/f031-row6-d95-20261208.btjh5dip')
parent = '3be03bbefd6ef7078d250ad3757e411ec1f7fece'
raw = (prior / 'IMPORT_IDENTITY.json').read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'b278c65f17d173230dc0845ea5873f3e96a0d28644a9d2ea2581255a0fc8df97'
imports = json.loads(raw)['project_objects']
assert len(imports) == 80 and len({x['module'] for x in imports}) == 80
manifest_raw = (prior / 'cache-bundle/manifest.json').read_bytes()
manifest_sha = hashlib.sha256(manifest_raw).hexdigest()
assert manifest_sha == 'fde30d123cd68086160e4e4ee25b176f14bf002eeebaaa4d3cb8c9cf9ef0dc01'
entries = {x['path']: x for x in json.loads(manifest_raw)['entries']}
compiler = subprocess.check_output(['/opt/lean/bin/lean', '--version'], text=True).strip()
assert 'version 4.33.0-rc1' in compiler and '62eed1db4d67327ec8120be05f1a1b0847d74561' in compiler
versions = {}
for package, expected in [('mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
                          ('goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
    directory = Path('/workspace/goldbach-line-a/.lake/packages') / package
    actual = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'], text=True).strip()
    assert actual == expected, (package, actual)
    versions[package + '_revision'] = actual
p = Path(tempfile.mkdtemp(prefix='f031-row10-d95-20261208.', dir='/workspace'))
for name in ['src/ImbalancedChen', 'lib/ImbalancedChen', 'metrics', 'tools']:
    (p / name).mkdir(parents=True)
objects = []
for item in imports:
    source = Path(item['resolved'])
    bb = source.read_bytes()
    assert len(bb) == item['bytes'] and hashlib.sha256(bb).hexdigest() == item['sha256'], item['module']
    dst = (p / 'lib' / Path(*item['module'].split('.'))).with_suffix('.olean')
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.symlink_to(source)
    objects.append({'module': item['module'], 'path': str(dst), 'resolved': str(source.resolve()),
                    'bytes': len(bb), 'sha256': item['sha256']})
binding = {'prior_workroot': str(prior), 'prior_import_identity_sha256': hashlib.sha256(raw).hexdigest(),
           'source_parent_commit': parent, 'count': len(objects),
           'bytes': sum(x['bytes'] for x in objects), 'objects': objects,
           'old_objects_rebuilt': 0, 'pin_mismatches': []}
(p / 'PRIOR_IMPORT_BINDING.json').write_text(json.dumps(binding, indent=2) + '\n')
old_paths = (prior / 'lean-path.txt').read_text().strip().split(':')
assert old_paths[0] == str(prior / 'lib')
(p / 'lean-path.txt').write_text(':'.join([str(p / 'lib')] + old_paths) + '\n')
expected_scripts = {
    'tools/lean_cache.py': '2b13fe9afbd64a12799e0a1dac8b7e501efdd95e0cea20bd72a5d0f719ac6cd5',
    'tools/lean_cache_imports.lean': '881ac1704a72e7ed24d3b433e4f7844f4863aebac1f2cd87b7809c63e443a087',
    'run_modules.py': 'e77a1ab799e159bfddb05c7d3638503eeb2f86409f46de6eb0bda2b5d43537df',
}
for name, expected in expected_scripts.items():
    data = (prior / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected == entries['project/' + name]['sha256']
    (p / name).write_bytes(data)
controls = []
for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
    data = (prior / name).read_bytes()
    h = hashlib.sha256(data).hexdigest()
    assert h == entries['project/' + name]['sha256']
    (p / name).write_bytes(data)
    controls.append({'name': name, 'bytes': len(data), 'sha256': h})
(p / 'CONTROL_IDENTITY.json').write_text(json.dumps({'prior_manifest_sha256': manifest_sha,
                                                   'controls': controls}, indent=2) + '\n')
setup = {'workroot': str(p), 'prior_workroot': str(prior), 'source_parent_commit': parent,
         'scope': 'A/F031 original source ID10 only, existing D95 point and original prefix11 plus11297 actual integrals',
         'prior_object_pins_matched': len(objects), 'prior_object_pin_mismatches': [],
         'prior_manifest_sha256': manifest_sha, 'old_objects_rebuilt': 0,
         'compiler': compiler, **versions, 'cache_tool_commit': 'aa43d92eeedb77234f4ab1a4be7aad9dab27341e'}
(p / 'SETUP.json').write_text(json.dumps(setup, indent=2) + '\n')
print(json.dumps(setup))
