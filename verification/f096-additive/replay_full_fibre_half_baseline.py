#!/usr/bin/env python3
"""F096: directed Q160 replay of the literal full-fibre half-baseline.
No float, old quadrature, sampled omega, or proof of arithmetic counts.
Run from the repository root. The mask identity is checked by git blob SHA.
"""
from pathlib import Path
from hashlib import sha1
import json
import re
import sys

SOURCE = Path("ImbalancedChen/Certificates/PairedV2FullMaskData.lean")
BLOB = "7371a3b91c8739d0479681e023087800f4cde871"
Q = 1 << 160
L = 122880000
a, h, mu, dt, du = 10248192, 18677760, 24000000, 9765, 16464

def ceil(n, d):
    assert d > 0
    return -((-n)//d)

def log_bounds(n, d):
    """96 positive atanh terms plus an explicit geometric tail."""
    assert n >= d > 0
    p, q = n-d, n+d
    pn, qn = p, q
    lo = hi = 0
    for j in range(96):
        den = (2*j+1)*qn
        lo += (2*Q*pn)//den
        hi += ceil(2*Q*pn, den)
        pn *= p*p
        qn *= q*q
    hi += ceil(2*Q*pn*q*q, 193*qn*(q*q-p*p))
    return lo, hi

def replay(raw):
    blob = sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    assert blob == BLOB
    first = list(map(int, re.search(r"!\[([\d,\s]+)\]", raw.decode()).group(1).split(",")))
    assert len(first) == 186
    assert a*5000 == L*417 and h*125 == L*19 and mu*128 == L*25
    assert dt*512 == L*59//250-mu and du*512 == h-a
    u = [a+j*du for j in range(513)]
    t = [mu+i*dt for i in range(513)]
    tl = [log_bounds(t[i+1],t[i]) for i in range(512)]
    ul = [log_bounds(x,a) for x in u]
    ur = [log_bounds(u[j+1],u[j]) for j in range(512)]
    bracket = []
    for j in range(512):
        lo = ur[j][0]*L//a + (ul[j+1][0]+2*Q)*L//u[j+1] - ceil((ul[j][1]+2*Q)*L,u[j])
        hi = ceil(ur[j][1]*L,a) + ceil((ul[j+1][1]+2*Q)*L,u[j+1]) - (ul[j][0]+2*Q)*L//u[j]
        bracket.append((lo,hi))
    sums = [[0,0],[0,0]]
    counts = [0,0]
    for i, start in enumerate(first,326):
        for j in range(start,512):
            g = int(57*(L//32)-5*t[i]-2*u[j] > 4*a)
            counts[g] += 1
            lo,hi = bracket[j]
            assert 0 <= lo <= hi and 0 <= tl[i][0] <= tl[i][1]
            # K/8 = 8452171/10000000; exactly one Chen factor.
            sums[g][0] += tl[i][0]*lo*8452171//(Q*10000000)
            sums[g][1] += ceil(tl[i][1]*hi*8452171,Q*10000000)
    assert counts == [6091,11481]
    assert all(sums[g][0]*10**9 > Q*k for g,k in enumerate([2095161,3799514]))
    return {"source_blob":blob,"counts":counts,"Q":str(Q),
            "endpoints_Q160":[list(map(str,p)) for p in sums],
            "strict_lower_pass":[True,True],
            "scope":"directed arithmetic of exact full-fibre primitive; not Lean or arithmetic count acceptance"}

if __name__ == "__main__":
    print(json.dumps(replay(Path(sys.argv[1] if len(sys.argv)>1 else SOURCE).read_bytes()),indent=2))
