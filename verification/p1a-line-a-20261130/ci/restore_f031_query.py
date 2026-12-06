from pathlib import Path, PurePosixPath
import hashlib
import io
import os
import shutil
import json
import sys
import tarfile

SOURCE = Path("verification/p1a-line-a-20261130/evidence")
OUT = Path(sys.argv[1])
OUT.mkdir(parents=True, exist_ok=False)
BASE = Path(sys.argv[2]).resolve(strict=True)
COMBINED = OUT / "lib"
# Lean resolves a top-level namespace from one search root. Supply all
# ordinary project facets and all replacement archive modules in that root.
# Never mutate the Lake tree or mix base facets with a replaced module.
def link_file(src, dst):
    os.symlink(os.path.abspath(src), dst)
shutil.copytree(BASE, COMBINED, copy_function=link_file, symlinks=False)
boundary = COMBINED / "ImbalancedChen/Certificates/RationalLogCertificate.olean"
assert boundary.is_file() and boundary.resolve() == (BASE / "ImbalancedChen/Certificates/RationalLogCertificate.olean").resolve(strict=True)

plans = [
    ("F031Primitive2DSoundness20261206", None, 4, 1499472, "afeadf6b0ac7f1f9a83201655aae273c02b9acd118a6b83e71c0d45f15c8d11f", "MANIFEST.json", "files", 49, 8),
    ("F031Q80PrimitiveFast20261206", None, 10, 4125922, "bdc28f52eec32bdbdf1eab3a1cfa92a10b58b5fe223a0dfe7f1322c80d35997e", "MANIFEST.json", "members", 92, 13),
    ("F031Q80PrimitiveFast20261206", "F031-fast-primitive-evaluator.tar.gz", 0, 178448, "53bbe3ae7acc6074b53f8ae4795d7232be6190a28fbef932e867aab2f82b85e7", "MANIFEST.json", "members", 18, 1),
    ("F031PrimitiveQuery20261206", "F031-primitive-query.tar.gz", 0, 209498, "df3d36d1b77837aadf213f7c729ed3f90df9c14c0e5f5cead29df2caab8cd32f", "QUERY_PUBLICATION.json", "files", 15, 2),
]
seen = {}
def sha(b):
    return hashlib.sha256(b).hexdigest()

for folder, name, slices, size, digest, manifest_name, key, count, objs in plans:
    p = SOURCE / folder
    raw = (p / name).read_bytes() if name else b"".join((p / f"archive-part-{i:03}.bin").read_bytes() for i in range(slices))
    assert len(raw) == size and sha(raw) == digest, (folder, name)
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        files = {}
        for m in archive.getmembers():
            k = PurePosixPath(m.name)
            assert not k.is_absolute() and ".." not in k.parts and (m.isdir() or m.isfile()), m.name
            if m.isfile():
                assert str(k) not in files, m.name
                files[str(k)] = archive.extractfile(m).read()
        manifest = json.loads(files.pop(manifest_name))[key]
        assert set(files) == set(manifest) and len(files) == count, (folder, set(files) ^ set(manifest))
        n = 0
        for k, data in files.items():
            spec = manifest[k]
            assert len(data) == spec["bytes"] and sha(data) == spec["sha256"], k
            if k.startswith("lib/") and k.endswith(".olean"):
                assert k not in seen, k
                seen[k] = sha(data)
                dest = OUT / k
                dest.parent.mkdir(parents=True, exist_ok=True)
                for ext in (".olean", ".olean.private", ".olean.server", ".ilean", ".ir"):
                    stale = dest.with_suffix(ext)
                    if stale.is_symlink():
                        stale.unlink()
                    else:
                        assert not stale.exists(), stale
                dest.write_bytes(data)
                assert not dest.is_symlink() and sha(dest.read_bytes()) == seen[k]
                n += 1
        assert n == objs, (folder, n)
assert len(seen) == 24
for module in ("P2OriginalCompactPrimitive2DFast", "P2OriginalCompactPrimitive2DQuery", "P2OriginalCompactPrimitive2DQueryTail"):
    assert f"lib/ImbalancedChen/{module}.olean" in seen
print(json.dumps({"scope": "archive integrity and same-root layout only; proof checks are separate", "base": str(BASE), "rational_log_dependency_sha256": sha(boundary.read_bytes()), "objects": seen}, indent=2))
