from pathlib import Path
from functools import lru_cache
import json, re, time
start=time.monotonic()
D=13977600; d=17472; w=139776; Q=1<<80; QL=1<<112
old=Path('ImbalancedChen/P5OriginalRestoreScalar128.lean').read_text()
oldcodes=[int(n) for n in re.findall(r'⟨(\d+),',old)]
assert len(oldcodes)==128
last=max(oldcodes)
def upper(s,n): return min(8353800,6988800+8736*(s+n),12448800-26208*s)
@lru_cache(None)
def log(a,b):
    z=a-2*b
    assert 0<z and 3*z<a
    return sum(2*QL*z**e//(e*a**e) for e in range(1,16,2))
@lru_cache(None)
def poly(x):
    return sum(c*max(x-i*w,0)**4 for i,c in enumerate((1,-3,3,-2,3,-3,1)))
rows=[]
for i in range(last//2097152,121):
  for j in range(38,i):
    if d*(i+1+3*(j+1))>=7768800: continue
    for k in range(37,j):
      U=max(7768800,8353800-6552*k,upper(i,1),upper(j,1),upper(k,1),
            upper(i+j,2),upper(i+k,2),upper(j+k,2),upper(i+j+k,3))
      for l in range(36,k):
        code=2097152*i+16384*j+128*k+l
        if code<=last: continue
        x=(i,j,k,l); h=tuple(z+1 for z in x)
        full=d*max(2*h[0],h[0]+2*h[1],h[0]+h[1]+2*h[2],h[0]+h[1]+h[2]+2*h[3])
        cap=0
        for m in range(8,16):
          ids=[p for p in range(4) if m>>p&1]
          s=sum(x[p] for p in ids); n=len(ids)
          c=min(6988800+8736*s,11468800-15232*(s+n),12448800-26208*(s+n))-1
          if c<=U or c<=full: continue
          rem=0; G=0
          for p in range(4):
            if not (m>>p&1):
              G=max(G,d*(s+n+rem+2*h[p])); rem+=h[p]
          if c>G: cap=max(cap,c)
        if not cap: continue
        A=d*(i+j+k+3*l); a0=max(A,U+1); a1=min(A+6*d,cap-1)
        if a1<=a0: continue
        B=w*(l+1); P=(i+1)*(j+1)*(k+1)*(l+1)**2
        floor=0; prev=poly(8*(a0-A))
        for s in range(1,9):
          e=8*a0+s*(a1-a0); p=poly(e-8*A); v=p-prev; prev=p
          a=2*B+8*cap-e
          floor+=800*B*log(a,B)*Q*v//(18*w**4*a*QL*P)
        if floor: rows.append((code,cap,a0,a1,floor,U))
# Strongest 512 strictly later codes, no overlap. The cache only contains
# keys consumed by these actual boxes.
chosen=sorted(sorted(rows,key=lambda r:(-r[4],r[0]))[:512])
assert len(chosen)==512 and last<chosen[0][0]
logs={}; cdfs={}
for code,c,a0,a1,fl,u in chosen:
    i=code//2097152; j=code//16384%128; k=code//128%128; l=code%128
    A=d*(i+j+k+3*l); B=w*(l+1)
    for s in range(9):
        e=8*a0+s*(a1-a0)
        x=e-8*A; cdfs[x]=poly(x)
        if s:
            a=2*B+8*c-e; logs[(a,B)]=log(a,B)
def keystr(k):
    return f'({k[0]},{k[1]})' if isinstance(k,tuple) else str(k)
def tree(kvs,level=0):
    if not kvs:return '.empty'
    if len(kvs)==1:
        k,v=kvs[0]
        return f'.leaf {keystr(k)} {v}'
    m=len(kvs)//2
    return f'.split {keystr(kvs[m][0])}\n  ({tree(kvs[:m],level+1)})\n  ({tree(kvs[m:],level+1)})'
total=sum(r[4] for r in chosen)
oldtotal=26938512760482003441
s=['import ImbalancedChen.P5OriginalRestoreCache',
   'import ImbalancedChen.P5OriginalRestoreScalar128','',
   '/-! A disjoint 512-row witness from strictly later grid codes.',
   'The two shared tables are verified once; each row checks its original',
   'gates and the exact integer floor against cached values. -/',
   'namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope','',
   'set_option maxRecDepth 50000','set_option maxHeartbeats 120000000','',
   'def cached512Logs : RestoreLogCache :=',tree(sorted(logs.items())),'',
   'def cached512CDF : RestoreCDFCache :=',tree(sorted(cdfs.items())),'',
   'theorem cached512Logs_check : cached512Logs.check logCacheValue = true := by decide +kernel',
   'theorem cached512CDF_check : cached512CDF.check polyUnits = true := by decide +kernel','']
for n in range(4):
    chunk=chosen[128*n:128*(n+1)]
    s += [f'def cached512Rows{n} : List (PreparedRestore × ℤ) :=',
          '  ['+',\n    '.join(f'(⟨{code},{c},{a0},{a1},{fl}⟩,{u})' for code,c,a0,a1,fl,u in chunk)+']','',
          f'theorem cached512Rows{n}_check : cached512Rows{n}.all (cachedPreparedCheck cached512Logs cached512CDF) = true := by decide +kernel','']
s+=['def cached512Rows : List (PreparedRestore × ℤ) :=',
    '  cached512Rows0 ++ cached512Rows1 ++ cached512Rows2 ++ cached512Rows3','',
    'theorem cached512Rows_check : cached512Rows.all (cachedPreparedCheck cached512Logs cached512CDF) = true := by',
    '  simp only [cached512Rows,List.all_append,cached512Rows0_check,cached512Rows1_check,',
    '    cached512Rows2_check,cached512Rows3_check,Bool.and_self]','',
    f'theorem cached512_value : preparedTotal (scalarPreparedRows cached512Rows) = {total} := by decide +kernel','',
    'theorem cached512_codes_check : sparseRestoreCheck',
    '    (preparedCodes (scalarPreparedRows scalar128) ++ preparedCodes (scalarPreparedRows cached512Rows)) = true := by decide +kernel','',
    f'theorem cached640_bound : {oldtotal+total} ≤ sourceRestoreTotal := by',
    '  have hc : sparseRestoreCheck (preparedCodes (scalarPreparedRows scalar128)) = true ∧',
    '      (scalarPreparedRows scalar128).all preparedCheck = true := by',
    '    simpa only [preparedBankCheck,Bool.and_eq_true] using scalarBankCheck_sound scalar128 scalar128_check',
    '  have hold := preparedTotal_eq_sparse _ hc.2',
    '  have hnew := cachedPreparedTotal_le_sparse cached512Logs cached512CDF',
    '    cached512Logs_check cached512CDF_check cached512Rows cached512Rows_check',
    '  calc',
    f'    {oldtotal+total} = {oldtotal} + {total} := by decide',
    '    _ = preparedTotal (scalarPreparedRows scalar128) +',
    '        preparedTotal (scalarPreparedRows cached512Rows) := by rw [scalar128_value,cached512_value]',
    '    _ ≤ sparseRestoreFloor (preparedCodes (scalarPreparedRows scalar128)) +',
    '        sparseRestoreFloor (preparedCodes (scalarPreparedRows cached512Rows)) :=',
    '      Nat.add_le_add (le_of_eq hold) hnew',
    '    _ = sparseRestoreFloor (preparedCodes (scalarPreparedRows scalar128) ++',
    '        preparedCodes (scalarPreparedRows cached512Rows)) := (sparseRestoreFloor_append _ _).symm',
    '    _ ≤ sourceRestoreTotal := sparseRestoreFloor_le _ cached512_codes_check','',
    'end ImbalancedChen.P5OriginalRestoreThirdEnvelope','']
p=Path('ImbalancedChen/P5OriginalRestoreCached512.lean')
p.write_text('\n'.join(s))
print(json.dumps(dict(candidates=len(rows),selected=len(chosen),old_max=last,new_min=chosen[0][0],new_max=chosen[-1][0],logs=len(logs),cdfs=len(cdfs),layer_count=8*len(chosen),total=str(total),combined=str(oldtotal+total),source_bytes=p.stat().st_size,seconds=round(time.monotonic()-start,3))))

