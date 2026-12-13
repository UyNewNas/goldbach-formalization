#!/usr/bin/env python3
"""Recover the historical selected parent index streams, not the raw witness.
Run from repository root beside audit_parent_projection.py. Both frozen
stream hashes must match. No method or priority label is inferred.
"""
import hashlib
import json
import sys
from pathlib import Path
from audit_parent_projection import audit, SOURCE

EXPECTED = [
    '9568ceccfc09fe89d6acf84c1b802840f9ca87ee864d18996267bb3d50bc88c6',
    '850d7c2b48a3fb022307cda55ad1f508adcbbca90b8fcbe60f0d3610179d6567',
]

def recover(geometry):
    ps = [set(map(tuple, p)) for p in geometry['projection_keys']]
    hits = [[], []]
    idx = 249900
    for x in range(48):
        for w in range(48):
            for z in range(w, 48):
                for y in range(z, 48):
                    for g in range(2):
                        if (x,y) in ps[g]:
                            hits[g].append(idx)
                    idx += 1
    hashes = [hashlib.sha256(''.join(f'{i}\n' for i in seq).encode('ascii')).hexdigest() for seq in hits]
    if idx != 1190700 or hashes != EXPECTED or list(map(len,hits)) != [34405,61956]:
        raise ValueError('historical stream mismatch')
    overlap = len(set(hits[0]) & set(hits[1]))
    union = len(set(hits[0]) | set(hits[1]))
    if overlap != 15724 or union != 80637:
        raise ValueError('parent index set mismatch')
    return {'status':'HISTORICAL_PARENT_INDEX_STREAM_HASH_MATCH',
            'source_git_blob':geometry['source_git_blob'],
            'enumeration':['x','w','z','y'], 'u11_start':249900,
            'n48_total':idx,'parent_counts':list(map(len,hits)),
            'shared_parents':overlap,'union_parents':union,
            'parent_index_stream_sha256':hashes,
            'method_priority_replay':'NOT_RUN','lean_kernel':'NOT_RUN'}

if __name__ == '__main__':
    print(json.dumps(recover(audit(Path(sys.argv[1]) if len(sys.argv)>1 else SOURCE)),indent=2))
