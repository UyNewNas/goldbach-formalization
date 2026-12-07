"""Verify or restore the P2 Lean cache from the Git backup branch."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import tarfile

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('--repo',type=Path,default=here)
p.add_argument('--index',type=Path,default=here/'INDEX.json')
p.add_argument('--into',type=Path)
p.add_argument('--archive',action='append',help='Default: all archive streams')
p.add_argument('--lean-path',metavar='CONTEXT')
args=p.parse_args()
index=json.loads(args.index.read_text())
if args.lean_path:
    if args.into is None: p.error('--lean-path requires --into')
    context=index['contexts'][args.lean_path]
    print(':'.join(str(args.into.resolve()/('fs'+x)) for x in context['lean_path']))
    raise SystemExit
dest=args.into.resolve() if args.into else None
if dest:
    dest.mkdir(parents=True,exist_ok=True)
    if any(dest.iterdir()): p.error('Use an empty destination for this restore')

seen={}
labels=args.archive or index['complete']
def feed(parts, pipe):
    with pipe:
        for e in parts:
            data=subprocess.check_output(['git','-C',str(args.repo),'cat-file','blob',e['git_blob']])
            if len(data)!=e['bytes'] or hashlib.sha256(data).hexdigest()!=e['sha256']:
                raise RuntimeError('Bad archive part '+e['name'])
            pipe.write(data)

def safe(s):
    a=PurePosixPath(s)
    if a.is_absolute() or '..' in a.parts or not (s.startswith('fs/workspace/') or s.startswith('metadata/')):
        raise RuntimeError('Unexpected archive path '+s)
    return a

for label in labels:
    object_meta=None
    proc=subprocess.Popen(['zstd','-d','-c'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    with ThreadPoolExecutor(1) as pool:
        writer=pool.submit(feed,index['parts'][label],proc.stdin)
        with tarfile.open(mode='r|',fileobj=proc.stdout) as tar:
            for member in tar:
                name=safe(member.name)
                path=dest/name if dest else None
                if path: path.parent.mkdir(parents=True,exist_ok=True)
                if member.islnk():
                    link=safe(member.linkname)
                    seen[member.name]=seen[str(link)]
                    if path: os.link(dest/link,path)
                elif member.isfile():
                    data=tar.extractfile(member)
                    if member.name==f'metadata/{label}-inventory.json':
                        manifest=data.read()
                        object_meta=json.loads(manifest)
                        seen[member.name]=hashlib.sha256(manifest).hexdigest()
                        if path: path.write_bytes(manifest)
                    else:
                        h=hashlib.sha256()
                        out=path.open('xb') if path else None
                        try:
                            while chunk:=data.read(1024*1024):
                                h.update(chunk)
                                if out: out.write(chunk)
                        finally:
                            if out: out.close()
                        seen[member.name]=h.hexdigest()
                else:
                    raise RuntimeError('Unexpected archive member type '+member.name)
        while proc.stdout.read(65536):
            pass
        writer.result()
    proc.stdout.close()
    if proc.wait()!=0: raise RuntimeError('Archive decompression failed')
    if object_meta is None: raise RuntimeError('Missing archive manifest')
    for e in object_meta['entries']:
        if seen.get(e['path'])!=e['sha256']:
            raise RuntimeError('Missing or changed file '+e['path'])
    print(label,len(object_meta['entries']),'checksums verified',flush=True)
