import base64
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
import time
import zipfile

def pin(path):
    path = Path(path)
    h = hashlib.sha256()
    size = 0
    with path.open('rb') as f:
        for data in iter(lambda: f.read(1024 * 1024), b''):
            size += len(data)
            h.update(data)
    return dict(path=str(path), bytes=size, sha256=h.hexdigest())

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2,
                       allow_nan=False) + '\n').encode()

def main():
    assert len(sys.argv) == 3
    source = Path(sys.argv[1])
    assert pin(source)['sha256'] == sys.argv[2]
    spec = json.loads(source.read_bytes())
    assert spec['schema'] == 'p26_generic_e0002_byte_backup_input_v1'
    assert spec['scope']['accepted_project_union'] == 1659
    members = list(spec['members'])
    for path, name in [(source, 'control/INPUT.json'),
                       (Path(__file__), 'control/backup_raw.py')]:
        members.append(dict(source_pin=pin(path), roles=['backup-control'],
                            archive_name=name))
    names = [x['archive_name'] for x in members]
    paths = [x['source_pin']['path'] for x in members]
    assert len(names) == len(set(names)) and len(paths) == len(set(paths))
    assert all(not n.startswith('/') and '..' not in Path(n).parts for n in names)
    archive = Path(spec['archive_target'])
    target = archive.parent
    assert target == source.parent
    assert not archive.exists()
    manifest = dict(schema='p26_generic_e0002_raw_byte_manifest_v1',
                    status='INDEPENDENTLY_ACCEPTED_1659_RAW_FILES',
                    input=pin(source), backup_program=pin(__file__),
                    scope=spec['scope'], members=members,
                    payload_files=len(members),
                    payload_bytes=sum(x['source_pin']['bytes'] for x in members),
                    proof_executions=0, G_passes=0)
    manifest_raw = encoded(manifest)
    started = time.monotonic()
    with zipfile.ZipFile(archive, 'x', compression=zipfile.ZIP_DEFLATED,
                         compresslevel=6, allowZip64=True) as z:
        for item in members:
            p = item['source_pin']
            path = Path(p['path'])
            assert path.is_absolute() and '..' not in path.parts
            assert str(path).startswith(('/workspace/', '/opt/codex/'))
            fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
            with os.fdopen(fd, 'rb') as f:
                before = os.fstat(f.fileno())
                assert stat.S_ISREG(before.st_mode) and before.st_size == p['bytes']
                info = zipfile.ZipInfo(item['archive_name'], (2026, 11, 28, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.create_system = 3
                info.external_attr = (stat.S_IFREG | 0o600) << 16
                h = hashlib.sha256()
                size = 0
                with z.open(info, 'w', force_zip64=True) as out:
                    for block in iter(lambda: f.read(1024 * 1024), b''):
                        size += len(block)
                        assert size <= p['bytes']
                        h.update(block)
                        out.write(block)
                after = os.fstat(f.fileno())
                assert (before.st_dev, before.st_ino, before.st_size,
                        before.st_mtime_ns, before.st_ctime_ns) == (
                        after.st_dev, after.st_ino, after.st_size,
                        after.st_mtime_ns, after.st_ctime_ns)
                assert size == p['bytes'] and h.hexdigest() == p['sha256'], str(path)
        info = zipfile.ZipInfo('MANIFEST.json', (2026, 11, 28, 0, 0, 0))
        info.compress_type = zipfile.ZIP_DEFLATED
        info.create_system = 3
        info.external_attr = (stat.S_IFREG | 0o600) << 16
        z.writestr(info, manifest_raw)
    with archive.open('rb') as f:
        os.fsync(f.fileno())
    manifest_path = Path(spec['manifest_target'])
    with manifest_path.open('xb') as f:
        f.write(manifest_raw)
        f.flush()
        os.fsync(f.fileno())
    capsule = dict(schema='p26_generic_e0002_raw_capsule_v1',
                   status='RAW_BACKUP_CREATED_PENDING_INDEPENDENT_BYTE_QA',
                   scope=spec['scope'], archive=pin(archive),
                   manifest=pin(manifest_path), input=pin(source),
                   backup_program=pin(__file__),
                   payload_files=len(members), payload_bytes=manifest['payload_bytes'],
                   archive_entries=len(members)+1,
                   seconds=time.monotonic()-started, proof_executions=0, G_passes=0,
                   formal_acceptance_from_backup=False)
    capsule_path = Path(spec['capsule_target'])
    with capsule_path.open('xb') as f:
        f.write(encoded(capsule))
        f.flush()
        os.fsync(f.fileno())
    print(json.dumps(dict(status='RAW_BACKUP_CREATED', archive=capsule['archive'],
                          manifest=capsule['manifest'], capsule=pin(capsule_path),
                          payload_files=len(members), payload_bytes=manifest['payload_bytes'],
                          archive_entries=len(members)+1,
                          proof_executions=0, G_passes=0), allow_nan=False))

if __name__ == '__main__':
    main()
