"""F023.round.rev1: independent finite fixed-cap diagnostic, not full87 tag identity.
N=10^20, lambda=299/500, tau=1/100. All comparisons are exact integer powers.
The carrier is the five listed primes; not the full manuscript carrier.
"""
from itertools import combinations
from math import prod, isqrt
import json
N=10**20
P=(997,397,137,131,43)

def prime(p):
    return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def label(p):
    # N^(k/100)=10^(k/5); the half-open bin is checked with fifth powers.
    k=0
    while 10**(k+1)<=p**5: k+=1
    assert 10**k<=p**5<10**(k+1)
    return k
def words(ps):
    return [w for r in range(len(ps)+1) for w in combinations(ps,r)]
def raw(w):
    # (prod(w[:j])*w[j]^3)^25 < 10^299 iff the j+1 odd cube passes.
    return all((prod(w[:j])*w[j]**3)**25<10**299 for j in range(0,len(w),2))
def sign(w): return (-1)**len(w)
assert all(prime(p) and N%p and p**24<10**95 for p in P) # z=N^(19/96)=10^(95/24)
W=words(P)
def labels(w): return tuple(label(p) for p in w)
def cell(w): return [u for u in W if labels(w)==labels(u)] # constant tag, independent of fine word

def rounded(w):
    L=cell(w); assert L
    return any(map(raw,L)) if sign(w)>0 else all(map(raw,L))
parent=(997,397,137)
child=parent+(43,)
parent_witness=(997,397,131)
child_witness=parent_witness+(43,)
assert not raw(parent) and raw(parent_witness) and not raw(child) and raw(child_witness)
assert labels(parent)==labels(parent_witness) and labels(child)==labels(child_witness)
assert not rounded(parent) and rounded(child)
assert all(sign(w)*int(raw(w))<=sign(w)*int(rounded(w)) for w in W)
# At n=product(child), each divisor word is unique and corresponds to a subset.
D=words(child)
raw_sum=sum(sign(w)*int(raw(w)) for w in D)
rounded_sum=sum(sign(w)*int(rounded(w)) for w in D)
# Incorrectly replace rounded set by its prefix-closed pruning (a different coefficient).
pruned=lambda w: all(rounded(w[:j]) for j in range(len(w)+1))
pruned_sum=sum(sign(w)*int(pruned(w)) for w in D)
assert (raw_sum,rounded_sum,pruned_sum)==(0,1,0)
res={'scope':'finite fixed-cap diagnostic with constant tag; not exact original fourth archive or full87', 'N':N,'cap':'299/500','fine_width':'1/100','primes':P,'n':prod(child),'labels':{p:label(p) for p in P},'parent':parent,'child':child,'parent_admitted_witness':parent_witness,'child_admitted_witness':child_witness,'parent_cell':[{'word':u,'raw':raw(u)} for u in cell(parent)],'child_cell':[{'word':u,'raw':raw(u)} for u in cell(child)],'raw_sum':raw_sum,'rounded_sum':rounded_sum,'incorrectly_pruned_sum':pruned_sum,'all_32_coefficients_dominate':True,'divisor_word_rows':[{'word':w,'raw_coefficient':sign(w)*int(raw(w)),'rounded_coefficient':sign(w)*int(rounded(w))} for w in D]}
print(json.dumps(res,indent=2))
