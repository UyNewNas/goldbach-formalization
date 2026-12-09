from pathlib import Path
import tempfile, json, hashlib, subprocess

prior = Path('/workspace/f031-row54-d10-20261209.6p3ztwuj')
parent = 'c715653090fce5fc2d3caa6ef6f782e977aad35f'
raw = (prior / 'IMPORT_IDENTITY.json').read_bytes()
assert hashlib.sha256(raw).hexdigest() == 'f83da10c555496ea7b90367e729dc9b4a952623f25edf3558f6be697f57b2fcd'
imports = json.loads(raw)['project_objects']
assert len(imports) == 94 and len({x['module'] for x in imports}) == 94
manifest_raw = (prior / 'cache-bundle/manifest.json').read_bytes()
manifest_sha = hashlib.sha256(manifest_raw).hexdigest()
assert manifest_sha == '625fc885be082a600c542844bfce3466d3258425037f5a549d607aee272fd4b4'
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
p = Path(tempfile.mkdtemp(prefix='f031-row15-d9-20261209.', dir='/workspace'))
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
         'scope': 'A/F031 original source ID15 only, existing D9 and leaf0 outer rounding with fixed log and weighted-width comparison; prefix18 plus11290 actual integrals',
         'prior_object_pins_matched': len(objects), 'prior_object_pin_mismatches': [],
         'prior_manifest_sha256': manifest_sha, 'old_objects_rebuilt': 0,
         'compiler': compiler, **versions, 'cache_tool_commit': 'aa43d92eeedb77234f4ab1a4be7aad9dab27341e'}

# Reuse the already installed private-name elaborator; verify, do not rebuild.
existing_tooling = {'module': 'Batteries.Tactic.OpenPrivate', 'existing_tooling_rebuilt': False, 'local_scoped_names_only': True, 'new_exported_private_aliases': 0, 'files': [{'path': '/workspace/goldbach-line-a/.lake/packages/batteries/Batteries/Tactic/OpenPrivate.lean', 'bytes': 6967, 'sha256': 'a7258d60e4d27e4599bb1247dd742b01de5fd933e328a19d118e68af7e5ff4dc'}, {'path': '/workspace/goldbach-line-a/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean', 'bytes': 319872, 'sha256': '3d1255588048305e6d7e97e3578d0a8c3a4a9e679a4dc54d06077090ca267b21'}, {'path': '/workspace/goldbach-line-a/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean.hash', 'bytes': 16, 'sha256': '41d0127288e4e50e0a8629eb7d1f42fce74d1c8b01a64774838e84ed93a70472'}, {'path': '/workspace/goldbach-line-a/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean.private', 'bytes': 689216, 'sha256': '111abbc4fbd16f7512c198f158f3b78c14ec598535d42df429b1963a377b0fa2'}, {'path': '/workspace/goldbach-line-a/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean.private.hash', 'bytes': 16, 'sha256': 'c2b883c50498305babb8205a28c36cd96fb7cd9ba5ddfc6950e1048ecb694a7d'}, {'path': '/workspace/goldbach-line-a/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean.server', 'bytes': 7360, 'sha256': '0761f2cdcbda0e2e5f75575bbb5eacbc75ab0d23cb898a265d45d6c4591cdf59'}, {'path': '/workspace/goldbach-line-a/.lake/packages/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean.server.hash', 'bytes': 16, 'sha256': 'af2d29a72e9cf660b3f9a03f0c3ad4b776dfca4dbff49fe815c723567a150c21'}]}
for item in existing_tooling['files']:
    data = Path(item['path']).read_bytes()
    assert len(data) == item['bytes'] and hashlib.sha256(data).hexdigest() == item['sha256'], item['path']
(p / 'EXISTING_PRIVATE_TOOLING.json').write_text(json.dumps(existing_tooling, indent=2) + '\n')
(p / 'SETUP.json').write_text(json.dumps(setup, indent=2) + '\n')
print(json.dumps(setup))
