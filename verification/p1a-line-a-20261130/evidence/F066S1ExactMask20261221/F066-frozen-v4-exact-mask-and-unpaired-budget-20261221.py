"""Exact independent V4 F066 coverage, unpaired scalar budget and ordinary U6 screen.
Usage: python3 check_f066.py /path/to/blueprint-1106-20261213-v4.zip
The embedded firstU source is the public Git blob 7371a3b91c8739d0479681e023087800f4cde871.
Standard library only; no network, build, or output file.
"""
import base64
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import sys
import zipfile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def enc(o):
    return json.dumps(o,separators=(",",":")).encode()

path = Path(sys.argv[1])
assert sha(path.read_bytes()) == "ca1f5bb0a6d0a08cad628eb6f9412048c9af8a740957db5f88ba97b4b5040f46"
prefix = "blueprint-1106-20261213-v4/"
with zipfile.ZipFile(path) as zf:
    raw = zf.read(prefix + "original/finite-construction-data.json")
    orig = zf.read(prefix + "blueprint.json")
assert sha(orig) == "ba8d53af1655a7066f77f851622c52b3fefacfd76800371057104ea30fc8003f"
assert sha(raw) == "45491a8bec6323dca8c6155c67debe0d436e677338a05dfa096bb8a86ee706dd"
np = json.loads(orig)["nodes"]
assert np["F066"]["deps"] == ["F066.split"] and np["F066.split"]["deps"] == ["F066.grid"]
ds = json.loads(raw)
mask = base64.b64decode("aW1wb3J0IEltYmFsYW5jZWRDaGVuLkNlcnRpZmljYXRlcy5QYWlyZWRWMkdsb2JhbEdlb21ldHJ5CmltcG9ydCBNYXRobGliLkRhdGEuRmludHlwZS5TaWdtYQoKLy0hCkxvc3NsZXNzIHN0cmlwIHJlcHJlc2VudGF0aW9uIG9mIGFsbCAxNzU3MiBhZG9wdGVkIHBhaXJlZC12MiBncmlkIHBhaXJzLgpTb3VyY2UgbWFudXNjcmlwdDogYmE2ZWMxMWQ4MDBlY2NjNTQ0MDY0OTA2MzE4OTVlMTc0ZGU4NTc2Ni4KU291cmNlIFNIQTI1NjogZjZkMzEzODZmOTNjZjc3ODg4ZWE0NzcxZmZhNTQ5YTFjZjYxZGNhNzAwYmFjNjE4ZmY3NjQ2NTY2YTAyZjliNy4KR2VuZXJhdGVkIGJ5IHZlcmlmaWNhdGlvbi9wYXJ0cy90YWtlb3Zlci1wMi9pbXBvcnRfZnVsbF9tYXNrLnB5LgpUaGUgc3RyZWFtIGlzIHNvcnRlZCBieSBhY3R1YWwgZ3JpZCBwYWlyLCBzbyBpdHMgb3JkZXIgZGlmZmVycyBmcm9tIHRoZQpvcmlnaW5hbCBFMC10aGVuLUUxIHdpdG5lc3MuIE5vIG51bWVyaWNhbCBlbmRwb2ludCBvciBzYXZlZCBmbG9vciBpcyB1c2VkLgotLwoKbmFtZXNwYWNlIEltYmFsYW5jZWRDaGVuLkNlcnRpZmljYXRlcy5QYWlyZWRWMi5GdWxsTWFzawoKZGVmIGZpcnN0VSA6IEZpbiAxODYg4oaSIOKElSA6PQogICFbNTExLCA1MTAsIDUwOSwgNTA4LCA1MDcsIDUwNiwgNTA1LCA1MDQsIDUwMywgNTAzLCA1MDIsIDUwMSwgNTAwLCA0OTksIDQ5OCwgNDk3LCA0OTYsIDQ5NSwgNDk0LCA0OTMsIDQ5MiwgNDkxLCA0OTAsIDQ4OSwgNDg4LCA0ODcsIDQ4NiwgNDg1LCA0ODQsIDQ4MywgNDgyLCA0ODAsIDQ3OSwgNDc4LCA0NzcsIDQ3NywgNDc2LCA0NzUsIDQ3NCwgNDczLCA0NzIsIDQ3MSwgNDcwLCA0NjksIDQ2OCwgNDY3LCA0NjYsIDQ2NCwgNDYzLCA0NjIsIDQ2MSwgNDYwLCA0NTksIDQ1OCwgNDU3LCA0NTYsIDQ1NSwgNDU0LCA0NTMsIDQ1MiwgNDUxLCA0NTAsIDQ0OSwgNDQ4LCA0NDcsIDQ0NiwgNDQ1LCA0NDQsIDQ0MywgNDQyLCA0NDEsIDQ0MCwgNDM5LCA0MzgsIDQzNywgNDM2LCA0MzUsIDQzNCwgNDMzLCA0MzIsIDQzMSwgNDMwLCA0MjksIDQyOCwgNDI3LCA0MjYsIDQyNSwgNDI0LCA0MjMsIDQyMiwgNDIxLCA0MjAsIDQxOSwgNDE4LCA0MTcsIDQxNiwgNDE1LCA0MTQsIDQxMiwgNDExLCA0MTAsIDQwOSwgNDA4LCA0MDcsIDQwNiwgNDA1LCA0MDQsIDQwMywgNDAyLCA0MDEsIDQwMCwgMzk5LCAzOTgsIDM5NywgMzk2LCAzOTUsIDM5NCwgMzkzLCAzOTIsIDM5MSwgMzkwLCAzODksIDM4OCwgMzg3LCAzODYsIDM4NSwgMzgzLCAzODIsIDM4MSwgMzgwLCAzNzksIDM3OCwgMzc3LCAzNzYsIDM3NSwgMzc0LCAzNzMsIDM3MiwgMzcxLCAzNzAsIDM2OSwgMzY4LCAzNjcsIDM2NSwgMzY1LCAzNjQsIDM2MywgMzYyLCAzNjAsIDM1OSwgMzU4LCAzNTcsIDM1NiwgMzU1LCAzNTQsIDM1MywgMzUyLCAzNTEsIDM1MCwgMzQ5LCAzNDgsIDM0NywgMzQ2LCAzNDQsIDM0MywgMzQyLCAzNDEsIDM0MCwgMzM5LCAzMzgsIDMzNywgMzM2LCAzMzUsIDMzNCwgMzMzLCAzMzIsIDMzMSwgMzMwLCAzMjksIDMyOCwgMzI3LCAzMjUsIDMyNCwgMzIzLCAzMjIsIDMyMV0KCmVuZCBJbWJhbGFuY2VkQ2hlbi5DZXJ0aWZpY2F0ZXMuUGFpcmVkVjIuRnVsbE1hc2sK", validate=True)
git = hashlib.sha1(b"blob " + str(len(mask)).encode() + b"\0" + mask).hexdigest()
assert git == "7371a3b91c8739d0479681e023087800f4cde871"
assert sha(mask) == "19bcfe8f9524fa93fbe3d8eb5f95653c40384655b3eab69f914211e63bdf2f5a"
first = list(map(int,re.search(r"!\[([0-9, ]+)\]",mask.decode())[1].split(",")))
assert len(first) == 186 and all(321 <= u < 512 for u in first)
historical = {(326+k,j) for k,s in enumerate(first) for j in range(s,512)}
G = ds["pair_grid"]
assert G["cells_each_axis"] == 512
t0,t1,u0,u1 = map(F,(G["t_left"],G["t_right"],G["u_left"],G["u_right"]))
assert (t0,t1,u0,u1) == tuple(map(F,("25/128","59/250","417/5000","19/125")))
dt,du = (t1-t0)/512,(u1-u0)/512
R2 = lambda i,j: F(57,64)-F(5,2)*(t0+i*dt)-(u0+j*du)-2*u0
P = ds["paired_rectangles"]
assert P["columns"][:4] == ["group","t_index","u_index","exact_Z"]
seen, counts, walls = set(),Counter(),Counter()
for group,i,j,z,*_ in P["rows"]:
    assert type(i) is type(j) is int and 0 <= i < 512 and 0 <= j < 512
    assert (i,j) not in seen
    seen.add((i,j))
    v = 12463616-16275*i-10976*j
    assert 81920000*R2(i,j) == v and 81920000*R2(i+1,j+1) == v-27251
    assert group == ("E0" if v <= 0 else "E1")
    counts["E0" if v <= 0 else "E1_cross" if v < 27251 else "E1_positive"] += 1
    walls["V=0"] += v == 0
    walls["V=27251"] += v == 27251
    ZZ = min(u0+j*du,F(3,13)*(1-(t0+(i+1)*dt)-(u0+(j+1)*du)))
    assert F(z) == ZZ > u0 and 1-(t0+(i+1)*dt)-(u0+(j+1)*du)-2*ZZ >= F(7,3)*ZZ
    if v >= 27251:
        assert 2 <= (R2(i+1,j+1)+2*u0)/u0 <= (R2(i,j)+2*u0)/u0 <= F(9,4)
assert seen == historical and len(seen) == 17572 and len({i for i,j in seen}) == 186
assert counts == {"E0":6091,"E1_cross":227,"E1_positive":11254} and not any(walls.values())
old_stream = "".join(f"{i},{j}\n" for i,j in sorted(seen)).encode()
assert sha(old_stream) == "21ba5e515eddbe60c973647db8bedc352f44af93300d0c043149f2de73810204"
print("F066_EXACT_MASK_PASS",len(seen),dict(counts),dict(walls),"firstU_hash",sha(enc(first)),"old_sorted_stream_hash",sha(old_stream))

bounds, terms = ds["scalar_bounds"], ds["lower_root_bounds"]
C11 = sum(F(t["endpoint"])*t["weight"] for t in terms.values())/4
ax, ints = ds["lower_auxiliary_bounds"], ds["lower_integral_bounds"]
supp = (F(ax["ordinary_start_change_lower"])-F(ax["removed_H248_upper"])+
        sum(3*F(ints[f"I{j}_a"])+F(ints[f"I{j}_h"]) for j in [3,4,5])+
        F(ax["restoration_L2_lower"]))/4
tbl = F(ax["table_gain248_to312"])+F(ax["table_gain312_to430"])
Psub = F(ds["priority_subdivision_gain_lower"])
fb = F(ax["feedback_original_slope"])*(F("6.7619")-F(ds["parameters"]["K"]))
crop = F(2095161+3799514-2372094,10**9)
inc = F(bounds["paired_raw_increment"])
B = F(bounds["lower_density_reserve"])-inc/8
assert B == F(bounds["lower_realization_reserve"])-inc/8
base = F(bounds["lower_raw_endpoint"])-inc
U = C11+supp+tbl-2*B
assert C11+supp+tbl+Psub+fb+crop > base
z = F(1,7)
lu = sum(2*z**(2*j+1)/F(2*j+1) for j in range(4))+2*z**9/(9*(1-z*z))
c1,k1 = F(391,200),F(3380883,500000)
assert U > c1 and c1-k1*lu > F("0.0097") and k1<F(ds["parameters"]["K_anchor"])
print("UNPAIRED_SCALAR_CONDITIONAL_PASS","C11",C11,"net",U,"gap_to_c1",U-c1,"logU",lu,"margin",c1-k1*lu,"P_omitted",Psub,"K_feedback_omitted",fb)
print("MANUSCRIPT_BASE_SCALAR_DOWNWARD_SLACK",C11+supp+tbl+Psub+fb+crop-base)

@lru_cache(maxsize=None)
def log_enclosure(v, jmax=8):
    # log(v) at v >= 1, by positive atanh series and geometric tail.
    assert v >= 1
    x = (v-1)/(v+1)
    lo = 2*sum(x**(2*j+1)/F(2*j+1) for j in range(jmax))
    return lo, lo+2*x**(2*jmax+1)/((2*jmax+1)*(1-x*x))

def u6_bound(cells):
    # x small factor (a,h), y large factor (h,d), wall x+y=1/2-2a.
    # Kernel 4 log(s-1)/(a*s*x*y), s=(1/2-x-y)/a.
    # At 2 <= s <= 1323/417 < 7/2, log(s-1)<1 and s/(s-1)>1;
    # hence log(s-1)/s strictly increases with s, and kernel decreases
    # in x and y. Upper sum keeps full boxes crossing the product wall.
    a,h,d = map(F,("417/5000","19/125","59/250"))
    gate = F(1,2)-2*a
    dx,dy = (h-a)/cells,(d-h)/cells
    A, scale = dx*dy, 2**64
    low = high = 0
    valid = crossing = 0
    for i in range(cells):
        x0,x1 = a+i*dx,a+(i+1)*dx
        for j in range(cells):
            y0,y1 = h+j*dy,h+(j+1)*dy
            if x0+y0 >= gate:
                continue
            slo=(F(1,2)-x0-y0)/a
            _, hh = log_enclosure(slo-1)
            upper = 4*A*hh*scale/(a*slo*x0*y0)
            high += -(-upper.numerator//upper.denominator)
            if x1+y1 <= gate:
                valid += 1
                shi=(F(1,2)-x1-y1)/a
                ll,_=log_enclosure(shi-1)
                lower = 4*A*ll*scale/(a*shi*x1*y1)
                low += lower.numerator//lower.denominator
            else:
                crossing += 1
    return F(low,scale),F(high,scale),valid,crossing
lo,hi,k0,kx = u6_bound(96)
L6 = F(terms["L6"]["endpoint"])
print("U6_ORDINARY_DIRECTED_SCREEN",lo,hi,"interior",k0,"cross",kx,"adopted_L6",L6)
print("U6_SUBSTITUTION_BUDGET",(U+(lo-L6)/4),(U+(hi-L6)/4),
      "min_needed_for_c1",L6-4*(U-c1))
