"""Generate candidate data for the exact F031 source recurrence.
All values are untrusted hints. Each Lean theorem checks the original integer
recurrence and connects to the certified preceding and delayed source rows.
Usage: python3 generate_packed_blocks.py START_BLOCK END_BLOCK
Range is half-open; use consecutive groups of four blocks."""
from pathlib import Path
import sys
G=16384
Q=2**80
B=256
GROUP=4
INITIAL=(0,0,Q,Q)
NS='ImbalancedChen.P2OriginalCompactQ80CertifiedNodes'
BASE='P2OriginalCompactQ80NodeBlockCertificate'
def up(n,d):return -((-n)//d)
def traplo(j,x,y):return (x*G//(j-1)+y*G//j)//(2*G)
def traphi(j,x,y):return up(up(x*G,j-1)+up(y*G,j),2*G)
def table(last):
    t=[INITIAL]*(2*G+1)
    for i in range(2*G+1,last+1):
        j=i-G
        p,l,r=t[i-1],t[j-1],t[j]
        lo=traplo(j,l[2],r[2]);hi=traphi(j,l[3],r[3])
        t.append((max(p[0],p[0]+lo-up(Q,6*G**3)),p[1]+hi,
          Q if i<=3*G else p[2]+traplo(j,l[0],r[0]),
          Q if i<=3*G else p[3]+traphi(j,l[1],r[1])+up(Q,12*G**3)))
    return t
def lit(v):return '⟨'+','.join(map(str,v))+'⟩'
def pack(vs):
    packed=0
    for v in reversed(vs):
        assert len(v)==4 and all(0<=x<2**96 for x in v)
        packed=(packed<<384)+sum(x<<(96*k) for k,x in enumerate(v))
    return '0x'+format(packed,'x')
def module(start,end):return f'P2OriginalCompactQ80NodeBlocks{start:04d}To{end-1:04d}'
def generate(start,end):
    assert 0<=start<end<=640 and start%GROUP==0 and end%GROUP==0
    t=table(2*G+B*end)
    for first in range(start,end,GROUP):
        last=first+GROUP
        name=module(first,last)
        imp=BASE if first==0 else module(first-GROUP,first)
        src=[f'import ImbalancedChen.{imp}','',
          '/-! Original Q80 integer rows; every block is checked by kernel reduction,',
          'then bound to the actual source recurrence. The hex integers are storage',
          'only, not trusted arithmetic results. -/',f'namespace {NS}','',
          'open P2OriginalCompactQ80EncloserSourceOnly',f'open {BASE}','']
        for k in range(first,last):
            s=2*G+1+k*B;e=s+B-1;bn=f'b{k:04d}'
            p=lit(t[s-1]);l=lit(t[s-G-1])
            if k<G//B:
                delay=f'(List.replicate {B} initialNode)'
                hd=f'(rows_replicate_initial {s-G} {B} (by decide))'
                hl=f'(completedNode_initial {s-G-1} (by decide))'
            else:
                prev=k-G//B
                delay=f'b{prev:04d}';hd=f'b{prev:04d}_sound'
                hl=f'b{prev-1:04d}_last' if prev else f'(completedNode_initial {s-G-1} (by decide))'
            hp=f'b{k-1:04d}_last' if k else f'(completedNode_initial {s-1} (by decide))'
            src += [f'def {bn} : List Node := unpackRows {B} {pack(t[s:e+1])}','',
                'set_option maxRecDepth 12000 in','set_option maxHeartbeats 2000000 in',
                f'theorem {bn}_check : checkChain {s} {p} {l} {delay} {bn} = true := by rfl','',
                f'theorem {bn}_sound : Rows {s} {bn} :=',
                f'  checkChain_sound {s} {p} {l} {delay} {bn}',
                f'    (by decide) {hp} {hl} {hd} {bn}_check','',
                'set_option maxRecDepth 12000 in',
                f'theorem {bn}_last : completedNode {e} = {lit(t[e])} :=',
                f'  rows_at {s} {bn} {bn}_sound {B-1} {lit(t[e])} (by rfl)','']
        src += [f'theorem sourceTable_{e} : sourceTable {e} = {lit(t[e])} :=',
           f'  (sourceTable_of_completed {e} (by decide)).trans {bn}_last','',
           f'end {NS}','']
        path=Path('ImbalancedChen')/(name+'.lean')
        if path.exists():raise FileExistsError(path)
        path.write_text('\n'.join(src))
        print(name,first,last,s-(GROUP-1)*B,e,flush=True)
if __name__=='__main__':generate(int(sys.argv[1]),int(sys.argv[2]))
