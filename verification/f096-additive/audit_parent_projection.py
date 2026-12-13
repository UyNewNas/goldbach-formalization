#!/usr/bin/env python3
"""F096.additive: exact geometry audit of the actual paired-v2 mask.
Run from repository root. This does NOT check saved method/priority labels,
nor establish any integral or arithmetic count bound.
"""
from pathlib import Path
from hashlib import sha1
import json
import re
import sys

SOURCE = Path('ImbalancedChen/Certificates/PairedV2FullMaskData.lean')
EXPECTED_BLOB = '7371a3b91c8739d0479681e023087800f4cde871'

def audit(path):
    raw = path.read_bytes()
    blob = sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    if blob != EXPECTED_BLOB:
        raise ValueError(f'Unexpected source blob: {blob}')
    first_u = [int(x) for x in re.search(r'!\[([\d,\s]+)\]', raw.decode()).group(1).split(',')]
    assert len(first_u) == 186
    L = 122880000
    a, h, d, mu = (L * 417 // 5000, L * 19 // 125, L * 59 // 250, L * 25 // 128)
    assert a*5000 == L*417 and h*125 == L*19 and d*250 == L*59 and mu*128 == L*25
    assert (d-mu)%512 == (h-a)%512 == (d-h)%48 == (h-a)%48 == 0
    dt, du, dx, dy = (d-mu)//512, (h-a)//512, (d-h)//48, (h-a)//48
    def overlaps(lo, hi, origin, step):
        return [k for k in range(48) if max(lo, origin+k*step) < min(hi, origin+(k+1)*step)]
    xproj = [overlaps(mu+i*dt, mu+(i+1)*dt,h,dx) for i in range(512)]
    yproj = [overlaps(a+j*du, a+(j+1)*du,a,dy) for j in range(512)]
    pairs = [set(),set()]
    projections = [set(),set()]
    mingap = [None,None]
    for i, start in enumerate(first_u,326):
        for j in range(start,512):
            t, u = mu+i*dt, a+j*du
            # Exact E0 residual test: 57/64 - (5/2)t - u <= 2a.
            group = int(57*(L//32)-5*t-2*u > 4*a)
            pairs[group].add((i,j))
            gap = t+u+3*a-153*(L//256)
            mingap[group] = gap if mingap[group] is None else min(mingap[group],gap)
            projections[group].update((x,y) for x in xproj[i] for y in yproj[j])
    def parent_keys(ps):
        return {(1,x,y,z,w) for x,y in ps for z in range(y+1) for w in range(z+1)}
    parents = [parent_keys(ps) for ps in projections]
    assert [len(p) for p in pairs] == [6091,11481]
    assert pairs[0].isdisjoint(pairs[1])
    assert [len(p) for p in projections] == [35,70]
    assert [len(p) for p in parents] == [34405,61956]
    assert len(projections[0]|projections[1]) == 88
    assert len(parents[0]|parents[1]) == 80637
    assert len(parents[0]&parents[1]) == 15724
    assert min(mingap)>0
    return {'source_git_blob':blob, 'scale':L,
            'pair_counts':[len(p) for p in pairs],
            'projection_counts':[len(p) for p in projections],
            'parent_counts':[len(p) for p in parents],
            'shared_projections':len(projections[0]&projections[1]),
            'shared_parents':len(parents[0]&parents[1]),
            'union_projections':len(projections[0]|projections[1]),
            'union_parents':len(parents[0]|parents[1]),
            'min_full_square_gap_numerators':mingap,
            'projection_keys':[sorted(p) for p in projections],
            'method_priority_replay':'NOT_RUN', 'lean_kernel':'NOT_RUN'}

if __name__ == '__main__':
    print(json.dumps(audit(Path(sys.argv[1]) if len(sys.argv)>1 else SOURCE), indent=2))
