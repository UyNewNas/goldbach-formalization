#!/usr/bin/env python3
"""F096: replay raw parent method and priority exclusion, with frozen hashes.

Usage (from repository root):
  python verification/f096-additive/replay_original_parent_witness.py /path/to/numerical_bundle
No report is treated as a proof of an integral or count estimate.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import gzip
import json
import sys
from audit_parent_projection import audit, SOURCE

N48 = 'sharp-248-four-min-48.witness.json'
PRIORITY = 'four-min-priority40000-20261009.witness.json.gz'
HASHES = {
    N48: '4a7e02a9179da1016a69472ee1f439dc3caf9d06bd45f9e4d1a7e22162c0900d',
    PRIORITY: 'feed08120834005b73501be9947de7fec63a1da9a7b34b2c75da703e09520530',
}
STREAMS = [
    '9568ceccfc09fe89d6acf84c1b802840f9ca87ee864d18996267bb3d50bc88c6',
    '850d7c2b48a3fb022307cda55ad1f508adcbbca90b8fcbe60f0d3610179d6567',
]

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def digest(path):
    h = sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def replay_rows(rows, parents, projection_keys, expected_streams=STREAMS):
    require(len(rows) == 1190700, 'incorrect n48 row count')
    priority = [int(p[0]) for p in parents]
    require(len(priority) == len(set(priority)) == 40000, 'invalid priority index set')
    require(all(0 <= i < len(rows) for i in priority), 'out-of-range priority index')
    priority = set(priority)
    proj = [set(map(tuple, p)) for p in projection_keys]
    expected = [{(x,y,z,w) for x,y in p for z in range(y+1) for w in range(z+1)}
                for p in proj]
    seen = [set(), set()]
    hits = [[], []]
    methods = [Counter(), Counter()]
    for idx,row in enumerate(rows):
        if row[0] != 1:
            continue
        key = tuple(row[1:5])
        for i in range(2):
            if key[:2] not in proj[i]:
                continue
            require(key in expected[i], f'unexpected ordered parent {key}')
            require(key not in seen[i], f'duplicate parent {key}')
            require(row[5] == 0, f'non-switched parent at index {idx}')
            require(idx not in priority, f'priority parent overlap at {idx}')
            seen[i].add(key)
            hits[i].append(idx)
            methods[i][row[5]] += 1
    require(seen == expected, 'missing parent keys')
    streams = [sha256(''.join(f'{i}\n' for i in xs).encode('ascii')).hexdigest()
               for xs in hits]
    require(streams == list(expected_streams), 'historical parent index stream mismatch')
    require([len(x) for x in hits] == [34405, 61956], 'parent counts mismatch')
    require(len(set(hits[0]) | set(hits[1])) == 80637, 'union mismatch')
    return {'parent_counts': list(map(len, hits)),
            'union_parents': len(set(hits[0]) | set(hits[1])),
            'method_counts': [dict(m) for m in methods],
            'priority_overlap': [0,0], 'parent_stream_sha256': streams}

def main(bundle):
    geometry = audit(SOURCE)
    for name, expected in HASHES.items():
        require(digest(bundle/name) == expected, f'hash mismatch: {name}')
    with (bundle/N48).open(encoding='utf-8-sig') as f:
        w = json.load(f)
    require(w['n'] == 48, 'wrong n48 mesh')
    with gzip.open(bundle/PRIORITY, 'rt', encoding='utf-8') as f:
        p = json.load(f)
    result = replay_rows(w['rows'], p['parents'], geometry['projection_keys'])
    print(json.dumps({'status':'RAW_METHOD_PRIORITY_REPLAY_PASS',
                      'source_sha256':HASHES, **result,
                      'integral_enclosure':'NOT_CHECKED',
                      'lean_kernel':'NOT_RUN'}, indent=2))

if __name__ == '__main__':
    main(Path(sys.argv[1]))
