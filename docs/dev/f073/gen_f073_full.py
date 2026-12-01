#!/usr/bin/env python3
"""F073 canonical integer archive and Lean proof-module generator.

Run from the repository root. Exact Python arithmetic only prepares witnesses;
all acceptance is by the generated Lean checks, never by this program.
"""
from pathlib import Path
from functools import lru_cache
import argparse, hashlib, json, re, time

ap=argparse.ArgumentParser()
ap.add_argument('--root',type=Path,default=Path('.'))
ap.add_argument('--out',type=Path,default=Path('f073-auto'))
ap.add_argument('--chunk-size',type=int,choices=[512,1024,2048,4096],default=2048)
ap.add_argument('--log-size',type=int,default=2048)
ap.add_argument('--shape-size',type=int,default=256)
ap.add_argument('--shape-proof-leaves',type=int,default=32)
ap.add_argument('--legacy-shape-prefix',type=int,default=5)
ap.add_argument('--row-proof-size',type=int,default=128)
args=ap.parse_args()
root=args.root.resolve(); out=args.out.resolve()
src=out/'src'/'ImbalancedChen'/'F073Auto'
src.mkdir(parents=True,exist_ok=True)
start=time.monotonic()
D=13977600; d=17472; w=139776; Q=1<<80; QL=1<<112
TARGET=5900940623085383187303
OLD=113139963634326591112
def readrows(name):
    s=(root/'ImbalancedChen'/name).read_text()
    return [tuple(map(int,m)) for m in re.findall(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩',s)]
old1=readrows('P5OriginalRestoreScalar128.lean')
old2=readrows('P5OriginalRestoreCached512.lean')
assert len(old1)==128 and len(old2)==512
old={r[0]:r[4] for r in old1+old2}
assert len(old)==640 and sum(old.values())==OLD
oldlogsrc=(root/'ImbalancedChen/P5OriginalRestoreCached512.lean').read_text()
oldlogs={(int(a),int(b)):int(v) for a,b,v in re.findall(r'\.leaf \((\d+),(\d+)\) (\d+)',oldlogsrc)}
assert len(oldlogs)==1529
def upper(s,n):
    return min(8353800,6988800+8736*(s+n),12448800-26208*s)
@lru_cache(None)
def poly(x):
    return sum(c*max(x-i*w,0)**4 for i,c in enumerate((1,-3,3,-2,3,-3,1)))
@lru_cache(None)
def log(a,b):
    z=a-2*b
    assert 0<z and 3*z<a
    return sum(2*QL*z**e//(e*a**e) for e in range(1,16,2))
@lru_cache(None)
def pre(s):
    b,g,x,h=s
    return tuple(800*b*log(2*b+g-j*h,b)*Q*(poly(x+j*h)-poly(x+(j-1)*h))//
                 (18*w**4*(2*b+g-j*h)*QL) for j in range(1,9))
rows=[]; cdfargs=set(); shapeorder={}; logorder={}
for i in range(39,121):
  for j in range(38,i):
    if d*(i+1+3*(j+1))>=7768800:continue
    for k in range(37,j):
      U=max(7768800,8353800-6552*k,upper(i,1),upper(j,1),upper(k,1),
            upper(i+j,2),upper(i+k,2),upper(j+k,2),upper(i+j+k,3))
      for l in range(36,k):
        x=(i,j,k,l); hi=tuple(z+1 for z in x)
        full=d*max(2*hi[0],hi[0]+2*hi[1],hi[0]+hi[1]+2*hi[2],sum(hi[:3])+2*hi[3])
        cap=0; mask=0
        for m in range(8,16):
          ids=[p for p in range(4) if m>>p&1]; s=sum(x[p] for p in ids); n=len(ids)
          c=min(6988800+8736*s,11468800-15232*(s+n),12448800-26208*(s+n))-1
          if c<=U or c<=full:continue
          rem=0;G=0
          for p in range(4):
            if not(m>>p&1):
              G=max(G,d*(s+n+rem+2*hi[p]));rem+=hi[p]
          if c>G and c>cap:cap=c;mask=m
        if not cap:continue
        A=d*(i+j+k+3*l);a0=max(A,U+1);a1=min(A+6*d,cap-1)
        if a1<=a0:continue
        code=2097152*i+16384*j+128*k+l
        shape=(w*(l+1),8*(cap-a0),8*(a0-A),a1-a0)
        P=hi[0]*hi[1]*hi[2]*hi[3]**2
        fl=sum(q//P for q in pre(shape))
        if code in old:assert fl==old[code]
        rows.append(dict(code=code,mask=mask,cap=cap,a0=a0,a1=a1,fl=fl,U=U,shape=shape,P=P))
        shapeorder.setdefault(shape,len(shapeorder))
        b,g,x,h=shape
        for q in range(9):
            cdfargs.add(x+q*h)
            if q:logorder.setdefault((2*b+g-q*h,b),len(logorder))
codes=[r['code'] for r in rows]
assert len(codes)==98668 and codes==sorted(set(codes))
assert set(old)<=set(codes)
assert len(shapeorder)==11743 and len(logorder)==43157 and len(cdfargs)==555
assert sum(r['fl'] for r in rows)==TARGET
assert set(oldlogs)<=set(logorder) and all(log(*k)==v for k,v in oldlogs.items())
remain=set(codes)-set(old)
assert len(remain)==98028
cdfsrc=(root/'ImbalancedChen/P5OriginalRestoreGlobalCDF.lean').read_text()
cdftab={int(x):int(y) for x,y in re.findall(r'\.leaf (-?\d+) (-?\d+)',cdfsrc)}
assert cdftab=={x:poly(x) for x in cdfargs}
# First-use ordering is deterministic, but a log key belongs to exactly one shard.
# The already kernel-certified legacy 1529 keys are imported, not rechecked.
newkeys=[k for k in logorder if k not in oldlogs]
logshards=[sorted(oldlogs)]
logshards += [sorted(newkeys[i:i+args.log_size]) for i in range(0,len(newkeys),args.log_size)]
logidx={k:i for i,ks in enumerate(logshards) for k in ks}
assert len(logidx)==43157 and sum(map(len,logshards))==43157
# Shape shards similarly follow first use in the full rank-ordered archive.
ss=list(shapeorder)
shapeshards=[sorted(ss[i:i+args.shape_size]) for i in range(0,len(ss),args.shape_size)]
shapeidx={s:i for i,ks in enumerate(shapeshards) for s in ks}
plan={}
NS='ImbalancedChen.P5OriginalRestoreThirdEnvelope'
PREFIX='ImbalancedChen.F073Auto.'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def write(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    if not path.exists() or path.read_text()!=data:
        tmp=path.with_suffix(path.suffix+'.tmp')
        tmp.write_text(data);tmp.replace(path)
def keystr(k):
    if isinstance(k,tuple):
        return ('(' if len(k)==2 else '⟨')+','.join(map(str,k))+(')' if len(k)==2 else '⟩')
    return str(k)
def valstr(v):
    return '!['+','.join(map(str,v))+']' if isinstance(v,tuple) else str(v)
def tree(kvs):
    if not kvs:return '.empty'
    if len(kvs)==1:
        k,v=kvs[0];return f'.leaf {keystr(k)} {valstr(v)}'
    m=len(kvs)//2
    return f'.split {keystr(kvs[m][0])}\n  ({tree(kvs[:m])})\n  ({tree(kvs[m:])})'
def write_module(name,imports,body,audits,kind,**extra):
    actual=sorted(set(imports))
    lines=['import '+i for i in actual]+['','namespace '+NS,'',
        'set_option maxRecDepth 100000','set_option maxHeartbeats 400000000','']
    lines+=body+['','end '+NS,'']
    if audits: lines+=['open '+NS]+['#print axioms '+a for a in audits]+['']
    p=src/(name+'.lean')
    write(p,'\n'.join(lines))
    plan[name]=dict(deps=[i[len(PREFIX):] for i in actual if i.startswith(PREFIX)],
        externals=[i for i in actual if not i.startswith(PREFIX)],
        sha256=sha(p),kind=kind,audits=len(audits),**extra)
def name_log(i):return 'f073Log%03d'%i
def mod_log(i):return PREFIX+'Log%03d'%i
def name_shape(i):return 'f073Shape%03d'%i
def mod_shape(i):return PREFIX+'Shape%03d'%i
def list_sound(name,ls,typ,goal,proofs):
    s=[f'def {name} : List {typ} := [{",".join(ls)}]','',
       f'theorem {name}_sound : ∀ C ∈ {name}, {goal} := by',
       '  intro C h',
       f'  simp only [{name},List.mem_cons,List.not_mem_nil,or_false] at h']
    if len(ls)==1:s+=['  subst C',f'  exact {proofs[0]}']
    else:s+=['  rcases h with '+' | '.join(['rfl']*len(ls))]+['  · exact '+p for p in proofs]
    return s+['']
for i,ks in enumerate(logshards):
    name=name_log(i)
    if i==0:
        body=[f'def {name} : RestoreLogCache := cached512Logs','',
              f'theorem {name}_check : {name}.check logCacheValue = true := cached512Logs_check']
        imports=['ImbalancedChen.P5OriginalRestoreCached512']
    else:
        body=[f'def {name} : RestoreLogCache :=',tree([(k,log(*k)) for k in ks]),'',
              f'theorem {name}_check : {name}.check logCacheValue = true := by decide +kernel']
        imports=['ImbalancedChen.P5OriginalRestoreCache']
    write_module('Log%03d'%i,imports,body,[name+'_check'],'log',keys=len(ks),legacy=(i==0))
for i,ks in enumerate(shapeshards):
    need=sorted({logidx[(2*b+g-j*h,b)] for b,g,x,h in ks for j in range(1,9)})
    name=name_shape(i); lname=name+'Logs'
    imports=['ImbalancedChen.P5OriginalRestoreSharded','ImbalancedChen.P5OriginalRestoreGlobalCDF']+[mod_log(k) for k in need]
    body=list_sound(lname,[name_log(k) for k in need],'RestoreLogCache','C.check logCacheValue = true',[name_log(k)+'_check' for k in need])
    if i<args.legacy_shape_prefix:
        body += [f'def {name} : RestoreShapeCache :=',tree([(s,pre(s)) for s in ks]),'',
          f'theorem {name}_check : {name}.check (shardedShapeValue {lname} globalRestoreCDF) = true := by decide +kernel','',
          f'theorem {name}_sound : ShapeCacheSound {name} :=',
          f'  shapeCacheSound_of_shards {lname} globalRestoreCDF {name}',
          f'    {lname}_sound globalRestoreCDF_check {name}_check']
    else:
        # Each subtree proof checks each leaf exactly once. Assembly uses
        # the previously proved check theorem, not a large kernel reduction.
        parts=[]
        def split_tree(keys):
            if len(keys)<=args.shape_proof_leaves:
                sub=name+'Tree%03d'%len(parts);parts.append(sub)
                body.extend([f'def {sub} : RestoreShapeCache :=',tree([(s,pre(s)) for s in keys]),'',
                    f'theorem {sub}_check : {sub}.check (shardedShapeValue {lname} globalRestoreCDF) = true := by decide +kernel',''])
                return sub
            m=len(keys)//2
            l=split_tree(keys[:m]);r=split_tree(keys[m:])
            return f'.split {keystr(keys[m])} ({l}) ({r})'
        combined=split_tree(ks)
        body += [f'def {name} : RestoreShapeCache :=',combined,'',
            f'theorem {name}_check : {name}.check (shardedShapeValue {lname} globalRestoreCDF) = true := by',
            '  simp only ['+name+',RestoreCache.check,'+','.join(n+'_check' for n in parts)+',Bool.and_self]','',
            f'theorem {name}_sound : ShapeCacheSound {name} :=',
            f'  shapeCacheSound_of_shards {lname} globalRestoreCDF {name}',
            f'    {lname}_sound globalRestoreCDF_check {name}_check']
    write_module('Shape%03d'%i,imports,body,[name+'_check',name+'_sound'],'shape',keys=len(ks))
def emit_block_body(name,rs,lo):
    hi=rs[-1]['code']; oldrows=[r for r in rs if r['code'] in old]
    nr=[r for r in rs if r['code'] in remain]
    need=sorted({shapeidx[r['shape']] for r in nr})
    local={g:i for i,g in enumerate(need)}
    cn=name+'Caches'; codesn=name+'Codes'; oldn=name+'Old'; rn=name+'Rows'
    imports=['ImbalancedChen.P5OriginalRestoreSharded']+[mod_shape(k) for k in need]
    if need:
        body=list_sound(cn,[name_shape(k) for k in need],'RestoreShapeCache','ShapeCacheSound C',[name_shape(k)+'_sound' for k in need])
    else:
        body=[f'def {cn} : List RestoreShapeCache := []',
              f'theorem {cn}_sound : ∀ C ∈ {cn}, ShapeCacheSound C := by simp [{cn}]','']
    body += [f'def {codesn} : List ℕ := [{",".join(str(r["code"]) for r in rs)}]','',
             f'def {oldn} : List ℕ := [{",".join(str(r["code"]) for r in oldrows)}]','',
             f'def {rn} : List IndexedRestoreRow := [',
             ',\n'.join('  ((⟨%d,%d,%d,%d,%d⟩,%d),%d)'%(r['code'],r['cap'],r['a0'],r['a1'],r['fl'],r['U'],local[shapeidx[r['shape']]]) for r in nr),
             ']','',
             f'theorem {name}_range : restoreRangeCheck {lo} {hi} {codesn} = true := by decide +kernel',
             f'theorem {name}_partition : restorePartitionCheck {codesn} {oldn}',
             f'    (preparedCodes (scalarPreparedRows (indexedRows {rn}))) = true := by decide +kernel',
             f'theorem {name}_check : {rn}.all (indexedRowCheck {cn}) = true := by decide +kernel','',
             f'def {name} : RestoreBatch {lo} {hi} :=',
             f'  makeIndexedRestoreBatch {cn} {cn}_sound {codesn} {oldn} {rn}',
             f'    {name}_range {name}_partition {name}_check','',
             f'theorem {name}_value : {name}.value = {sum(r["fl"] for r in nr)} := by',
             f'  change preparedTotal (scalarPreparedRows (indexedRows {rn})) = _',
             '  decide +kernel',
             f'theorem {name}_old : {name}.oldCodes = {oldn} := rfl']
    return imports,body,[name+'_range',name+'_partition',name+'_check',name+'_value',name+'_old',name],dict(
      rows=len(rs),new_rows=len(nr),old_rows=len(oldrows),lo=lo,hi=hi,value=str(sum(r['fl'] for r in nr)))
def join_parts(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return '('+join_parts(names[:m])+').append ('+join_parts(names[m:])+')'
def emit_block(mod,name,rs,lo,kind):
    imports=set();body=[];audits=[];names=[];meta=[]
    for pos in range(0,len(rs),args.row_proof_size):
        pn=name+'Part%03d'%len(names)
        imp,bb,aa,mm=emit_block_body(pn,rs[pos:pos+args.row_proof_size],
            rs[pos-1]['code'] if pos else lo)
        imports.update(imp);body+=bb+[''];audits+=aa;names.append(pn);meta.append(mm)
    hi=rs[-1]['code'];total=sum(int(m['value']) for m in meta)
    old=name+'Old'
    body += [f'def {old} : List ℕ := '+' ++ '.join(n+'Old' for n in names),'',
             f'def {name} : RestoreBatch {lo} {hi} :=', '  '+join_parts(names),'',
             f'theorem {name}_value : {name}.value = {total} := by',
             '  simp only ['+name+',RestoreBatch.append_value,'+','.join(n+'_value' for n in names)+']','',
             f'theorem {name}_old : {name}.oldCodes = {old} := by',
             '  simp only ['+name+','+old+',RestoreBatch.append_oldCodes,List.append_assoc,'+','.join(n+'_old' for n in names)+']']
    write_module(mod,imports,body,audits+[name+'_value',name+'_old',name],kind,
        rows=len(rs),new_rows=sum(m['new_rows'] for m in meta),old_rows=sum(m['old_rows'] for m in meta),
        lo=lo,hi=hi,value=str(total))

benches=[]
for n in (512,1024,2048,4096):
    mod='Bench%d'%n
    emit_block(mod,'f073Bench%d'%n,rows[:n],0,'benchmark')
    benches.append(mod)
blocks=[]
for pos in range(0,len(rows),args.chunk_size):
    idx=len(blocks); mod='Block%03d'%idx;name='f073Block%03d'%idx
    if pos==0:
        # The benchmark on the selected canonical first interval is
        # precisely the first production block. Import its proof.
        bn='f073Bench%d'%args.chunk_size; bm='Bench%d'%args.chunk_size
        hi=rows[args.chunk_size-1]['code']
        body=[f'def {name} : RestoreBatch 0 {hi} := {bn}',
              f'theorem {name}_value : {name}.value = {plan[bm]["value"]} := {bn}_value',
              f'theorem {name}_old : {name}.oldCodes = {bn}Old := {bn}_old']
        m=plan[bm]
        write_module(mod,[PREFIX+bm],body,[name+'_value',name+'_old',name],'block',
          rows=m['rows'],new_rows=m['new_rows'],old_rows=m['old_rows'],lo=m['lo'],hi=m['hi'],value=m['value'])
    else:
        emit_block(mod,name,rows[pos:pos+args.chunk_size],rows[pos-1]['code'],'block')
    blocks.append((mod,name))
def join(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return '('+join(names[:m])+').append ('+join(names[m:])+')'
# Assemble only checked batch proofs, not an unverified computed total.
bns=[n for _,n in blocks]
body=[f'def f073FullBatch : RestoreBatch 0 {codes[-1]} :=', '  '+join(bns),'',
      f'theorem f073FullBatch_value : f073FullBatch.value = {TARGET-OLD} := by',
      '  simp only [f073FullBatch,RestoreBatch.append_value,'+','.join(n+'_value' for n in bns)+']','',
      'def f073OldCodes : List ℕ := preparedCodes (scalarPreparedRows scalar128) ++',
      '  preparedCodes (scalarPreparedRows cached512Rows)','',
      'theorem f073FullBatch_old : f073FullBatch.oldCodes = f073OldCodes := by',
      '  simp only [f073FullBatch,RestoreBatch.append_oldCodes,'+','.join(n+'_old' for n in bns)+']',
      '  decide +kernel','',
      f'theorem f073OldValue_bound : {OLD} ≤ sparseRestoreFloor f073OldCodes := by',
      '  have hc : sparseRestoreCheck (preparedCodes (scalarPreparedRows scalar128)) = true ∧',
      '      (scalarPreparedRows scalar128).all preparedCheck = true := by',
      '    simpa only [preparedBankCheck,Bool.and_eq_true] using scalarBankCheck_sound scalar128 scalar128_check',
      '  have h128 := preparedTotal_eq_sparse _ hc.2',
      '  have h512 := cachedPreparedTotal_le_sparse cached512Logs cached512CDF',
      '    cached512Logs_check cached512CDF_check cached512Rows cached512Rows_check',
      '  rw [scalar128_value] at h128',
      '  rw [cached512_value] at h512',
      '  rw [f073OldCodes,sparseRestoreFloor_append]',
      '  exact Nat.add_le_add (le_of_eq h128) h512','',
      f'theorem sourceRestoreTotal_bound : {TARGET} ≤ sourceRestoreTotal := by',
      f'  have hold : {OLD} ≤ sparseRestoreFloor f073FullBatch.oldCodes := by',
      '    rw [f073FullBatch_old]',
      '    exact f073OldValue_bound',
      '  have h := f073FullBatch.finish _ hold',
      '  rw [f073FullBatch_value] at h',
      '  exact h','',
      'noncomputable section',
      'open scoped BigOperators',
      'open MeasureTheory',
      f'theorem sourceRestoreIntegral_bound : ({TARGET}:ℝ)/2^80 ≤',
      '    ∑ box ∈ sourceBank, ∫ t in m800Region box (qA0 box) (qA1 box),',
      '      restoreKernel (restoreCap box) t := by',
      '  have h : ('+str(TARGET)+':ℝ) ≤ (sourceRestoreTotal:ℝ) := by exact_mod_cast sourceRestoreTotal_bound',
      '  exact (div_le_div_of_nonneg_right h (by positivity)).trans sourceRestoreTotal_sound',
      'end']
write_module('Final',['ImbalancedChen.P5OriginalRestoreCached512']+[PREFIX+m for m,_ in blocks],body,
   ['f073FullBatch_value','f073FullBatch_old','f073OldValue_bound','sourceRestoreTotal_bound','sourceRestoreIntegral_bound'],'final')
# Canonical row IDs are ordinal 1..98668 plus stable packed grid code.
# Exact data are exported independently of the selected batch size.
write(out/'ids.tsv','row_id\tcode\tlegacy\n'+'\n'.join(f'{i+1}\t{c}\t{int(c in old)}' for i,c in enumerate(codes))+'\n')
write(out/'remaining_ids.txt','\n'.join(map(str,sorted(remain)))+'\n')
write(out/'archive.tsv','row_id\tcode\tmask\tcap\ta0\ta1\tu3\tP\tshape_id\tshape_shard\tfloor\tlegacy\n'+'\n'.join(
  '\t'.join(map(str,(i+1,r['code'],r['mask'],r['cap'],r['a0'],r['a1'],r['U'],r['P'],shapeorder[r['shape']],shapeidx[r['shape']],r['fl'],int(r['code'] in old)))) for i,r in enumerate(rows))+'\n')
write(out/'log.tsv','a\tb\tL\tshard\n'+'\n'.join(f'{a}\t{b}\t{log(a,b)}\t{logidx[(a,b)]}' for a,b in sorted(logorder))+'\n')
write(out/'cdf.tsv','x\tT\n'+'\n'.join(f'{x}\t{poly(x)}' for x in sorted(cdfargs))+'\n')
write(out/'shape.tsv','shape_id\tb\tgap\tx\tstep\tshard\tq0\tq1\tq2\tq3\tq4\tq5\tq6\tq7\n'+'\n'.join(
  '\t'.join(map(str,(shapeorder[s],*s,shapeidx[s],*pre(s)))) for s in ss)+'\n')
data=['ids.tsv','remaining_ids.txt','archive.tsv','log.tsv','cdf.tsv','shape.tsv']
meta=dict(rows=len(rows),old_rows=len(old),remaining_rows=len(remain),log_pairs=len(logidx),
  already_checked_log_pairs=len(oldlogs),new_log_pairs=len(newkeys),cdf_args=len(cdfargs),shapes=len(ss),
  integer_target=str(TARGET),old_value=str(OLD),remaining_value=str(TARGET-OLD),
  log_shards=len(logshards),shape_shards=len(shapeshards),chunk_size=args.chunk_size,
  blocks=len(blocks),shape_proof_leaves=args.shape_proof_leaves,legacy_shape_prefix=args.legacy_shape_prefix,row_proof_size=args.row_proof_size,data={p:sha(out/p) for p in data},
  providers={p:sha(root/'ImbalancedChen'/p) for p in (
      'P5OriginalRestoreScalar128.lean','P5OriginalRestoreCached512.lean',
      'P5OriginalRestoreGlobalCDF.lean','P5OriginalRestoreSharded.lean',
      'P5OriginalRestoreBatch.lean','P5OriginalRestoreShape.lean')})
write(out/'manifest.json',json.dumps(meta,indent=2,sort_keys=True)+'\n')
write(out/'plan.json',json.dumps(dict(modules=plan,benchmarks=benches,final='Final'),indent=2,sort_keys=True)+'\n')
print(json.dumps(dict(meta,elapsed_seconds=round(time.monotonic()-start,3)),indent=2),flush=True)

