"""Create the bounded H trace overlay without replacing any parent object."""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import zlib

w = Path('/workspace/b-f041-holomorphic-trace-20261209-r1')
parent = Path('/workspace/b-f041-holomorphic-measure-20261209-r1')
assert not w.exists(), 'Never overwrite an existing workspace'
payload = json.loads(zlib.decompress(base64.b64decode(sys.argv[1])))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
parent_path = parent / 'lean-path.txt'
assert sha(parent_path) == '0e40524b52d929b47dd907cee33cce0f7d5130eb56441dd936ff3746f85f46d0'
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
bindings = json.loads((w / 'CACHE_RECOVERY_BINDINGS.json').read_text())
assert bindings['selected_count'] == 26 and not bindings['missing']
cache_records = []
for rec in bindings['selected']:
    rel = rec['module'].replace('.', '/')
    source = Path(rec['source'])
    raw = source.read_bytes()
    assert sha(source) == rec['source_sha256']
    assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == rec['source_git_blob']
    dest_source = w / 'src' / (rel + '.lean')
    assert not dest_source.exists()
    shutil.copyfile(source, dest_source)
    item = dict(rec)
    item['copied_source'] = str(dest_source.relative_to(w))
    item['objects'] = []
    for suffix in ['olean', 'ilean']:
        obj = Path(rec['object']).with_suffix('.' + suffix)
        if not obj.is_file():
            assert suffix != 'olean'
            continue
        if suffix == 'olean':
            assert sha(obj) == rec['object_sha256']
        target = w / 'lib' / (rel + '.' + suffix)
        assert not target.exists() and not target.is_symlink(), rec['module']
        shutil.copyfile(obj, target)
        item['objects'].append({'file': str(target.relative_to(w)), 'sha256': sha(target), 'size': target.stat().st_size})
    cache_records.append(item)
(w / 'historical-cache-records.json').write_text(json.dumps(cache_records, indent=2) + '\n')
restored = {
    'Part3OriginalPeterssonHighStrip': '708b8a4d0087779205ce0c0e02b3fa64d72379f8',
    'Part3OriginalHighStripFourierMass': 'e2dd76ce7d93a1b5fa7b59b4374a02f32898e610',
    'Part3OriginalHolomorphicBasisMass': 'd1703c256198dfa79ce155168b677f3367bc59c2',
    'Part3OriginalHolomorphicWeightSum': 'dd7f9b18027f53db3be1ccbed76398f29cce0f31',
}
for name, blob in restored.items():
    raw = (w / 'src/ImbalancedChen' / (name + '.lean')).read_bytes()
    assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == blob
    assert not (w / 'lib/ImbalancedChen' / (name + '.olean')).exists()
lean_path = str(w / 'lib') + ':' + parent_path.read_text().strip()
(w / 'lean-path.txt').write_text(lean_path + '\n')
setup = {
    'baseline_commit': '768f10dc36e35f867126a65f79ebd53581226883',
    'base': str(w), 'parent': str(parent), 'existing_aliases': aliases,
    'parent_lean_path_sha256': sha(parent_path),
    'restored_source_count': len(restored), 'restored_source_git_blobs': restored,
    'selected_historical_cache_count': len(cache_records),
    'selected_historical_cache_objects': sum(len(r['objects']) for r in cache_records),
    'historical_object_source_binding': 'historical-cache-records.json',
    'old_sources_modified': False,
}
(w / 'setup-record.json').write_text(json.dumps(setup, indent=2) + '\n')
print(json.dumps(setup), flush=True)
probe = '''import ImbalancedChen.Part3OriginalHolomorphicProjectionMarks
import ImbalancedChen.Part3OriginalPeterssonNormalizedOrbits
import ImbalancedChen.Part3ActualHighStripChartMeasure
import ImbalancedChen.Part3ActualHolomorphicPacketMeasure
#check ImbalancedChen.Part3.OriginalHolomorphicWeightSum20261112.basisTerm
#check ImbalancedChen.Part3.OriginalHolomorphicWeightSum20261112.holSpectrum
'''
(w / 'src/CacheImportCheck.lean').write_text(probe)
env = dict(os.environ, LEAN_PATH=lean_path)
command = ['/opt/lean/bin/lean', '-DElab.async=false', '-DwarningAsError=true', 'CacheImportCheck.lean']
begin = time.monotonic()
run = subprocess.run(command, cwd=w / 'src', env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
(w / 'logs/cache-import.log').write_bytes(run.stdout)
record = {'command': command, 'exit_code': run.returncode, 'elapsed_seconds': time.monotonic() - begin}
(w / 'cache-import-record.json').write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(record), flush=True)
print(run.stdout.decode(errors='replace')[-12000:], flush=True)
assert run.returncode == 0
for i, name in enumerate(restored, 1):
    tag = 'restore' + str(i)
    subprocess.run([sys.executable, str(w / 'compile_selected.py'), str(w), tag, 'ImbalancedChen.' + name], check=True)
    assert json.loads((w / (tag + '-records.json')).read_text())[0]['exit_code'] == 0
