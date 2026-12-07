from pathlib import Path
import base64
import hashlib
import io
import json
import tarfile
import zipfile

ROOT = Path('/workspace/scratch/4bafba5dd41d')
WORK = ROOT / 'work6'
metadata = json.loads((WORK / 'archive-metadata.json').read_text())
encoded = ''.join(p.read_text() for p in sorted((WORK / 'transfer').glob('[0-9][0-9][0-9]')))
data = base64.b64decode(''.join(encoded.split()), validate=True)
assert len(data) == metadata['bytes']
assert hashlib.sha256(data).hexdigest() == metadata['sha256']
archive = ROOT / 'delivery/f086-w-physical-family-W-20261207.zip'
archive.parent.mkdir(exist_ok=True)
archive.write_bytes(data)
download = WORK / 'downloaded'
download.mkdir(exist_ok=True)
with zipfile.ZipFile(io.BytesIO(data)) as zipped:
    assert all(not Path(name).is_absolute() and '..' not in Path(name).parts for name in zipped.namelist())
    zipped.extractall(download)
manifest_path = download / 'cache-bundle/manifest.json'
assert hashlib.sha256(manifest_path.read_bytes()).hexdigest() == metadata['manifest_sha256']
manifest = json.loads(manifest_path.read_text())
chunks = []
for row in manifest['chunks']:
    chunk = (download / 'cache-bundle' / row['path']).read_bytes()
    assert len(chunk) == row['size']
    assert hashlib.sha256(chunk).hexdigest() == row['sha256']
    chunks.append(chunk)
objects = download / 'objects'
objects.mkdir(exist_ok=True)
with tarfile.open(fileobj=io.BytesIO(b''.join(chunks)), mode='r:gz') as bundle:
    assert all(not Path(m.name).is_absolute() and '..' not in Path(m.name).parts and m.isfile()
               for m in bundle.getmembers())
    bundle.extractall(objects, filter='data')
for row in manifest['entries']:
    value = (objects / row['path']).read_bytes()
    assert len(value) == row['size'], row['path']
    assert hashlib.sha256(value).hexdigest() == row['sha256'], row['path']
assert len(manifest['entries']) == metadata['archived_files']
print(json.dumps({'archive': str(archive), 'bytes': len(data), 'sha256': metadata['sha256'],
                  'verified_entries': len(manifest['entries']), 'status': 'PASS'}, indent=2))
