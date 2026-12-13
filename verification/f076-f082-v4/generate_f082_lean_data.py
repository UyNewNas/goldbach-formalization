"""Generate literal Lean data from the exact V4 frozen input, without changing weights or indexes.
Usage: python generate_f082_lean_data.py <V4 directory> <output Lean file>
Data export only; not a Lean certificate replay.
"""
import hashlib, json, sys
from pathlib import Path
from fractions import Fraction
from collections import Counter

def need(p, why):
    if not p: raise ValueError(why)

def main(root, output):
    raw=(root/'original/finite-construction-data.json').read_bytes()
    cert=(root/'short_certificate.json').read_bytes()
    need(hashlib.sha256(raw).hexdigest()=='45491a8bec6323dca8c6155c67debe0d436e677338a05dfa096bb8a86ee706dd','data pin')
    need(hashlib.sha256(cert).hexdigest()=='557f337e2027731099c19e347ea05629e28d8e3695b63685418253cb8dab34b5','certificate pin')
    d=json.loads(raw); q=json.loads(cert); Q=2**80
    logs=list(map(int,d['buchstab_log_weight_lower_integers']))
    need(len(logs)==200 and min(logs)>=0,'logs')
    acts=d['actions']; need(Counter(a['type'] for a in acts)=={'one_step':70,'two_step':36},'action counts')
    need(len(acts)==106 and sum(len(a['h_weights'])+len(a['H_weights']) for a in acts)==11760,'weights')
    points=shared=0
    for a in acts:
        p=list(map(Fraction,a['parameters'])); s=p[0]
        need(2<=s<=3 and s<p[1]<=5,'plateau')
        need(a['divisor']==(1 if a['type']=='one_step' else 5),'divisor')
        need(a['targets']==[i for i in range(200) if 1+Fraction(i+1,50)<=s],'targets')
        for (j,m),v in zip(a['point_terms'],p[1:3],strict=True):
            need(0<=j<200 and m>0 and 1+Fraction(j,50)<=v<=1+Fraction(j+1,50),'point index')
            points+=1; shared+=int(v in (1+Fraction(j,50),1+Fraction(j+1,50)) and 1<v<5)
        for key in ('H_weights','h_weights'):
            need(all(0<=j<200 and int(w)>=0 for j,w in a[key]),'weight index/sign')
        need(sum(int(w) for key in ('H_weights','h_weights') for j,w in a[key])+Q*sum(m for j,m in a['point_terms'])<=12*Q*a['divisor'],'row mass')
    need((points,shared)==(142,91),'point counts')
    def ints(x): return ', '.join(str(int(i)) for i in x)
    def pairs(x): return '['+', '.join(f'({j}, {int(w)})' for j,w in x)+']'
    lines=['import ImbalancedChen.F082V4Transition','', '/-! Literal frozen V4 payload, generated without numerical approximation.','Data SHA256: '+hashlib.sha256(raw).hexdigest(),'Short certificate SHA256: '+hashlib.sha256(cert).hexdigest(),'This file contains data, not the analytic licences or kernel replay. -/','namespace ImbalancedChen.F082V4.Frozen','set_option maxRecDepth 100000','def logData : Array ℕ := #['+ints(logs)+']','def logs (i : Fin 200) : ℕ := logData[i.val]!','']
    for i,a in enumerate(acts):
        lines.extend([f'def action{i:03d} : Action where',f'  base := {int(a["integer_base"])}',f'  divisor := {a["divisor"]}',f'  points := {pairs(a["point_terms"])}',f'  lowerWeights := {pairs(a["h_weights"])}',f'  upperWeights := {pairs(a["H_weights"])}',f'  targets := [{ints(a["targets"])}]',''])
    lines.append('def bank : List Action := ['+', '.join(f'action{i:03d}' for i in range(106))+']')
    def table(name,vec):
        need(len(vec)==400 and all(0<=int(z)<=Q for z in vec),'vector '+name)
        lines.extend([f'def {name}H : Array ℤ := #['+ints(vec[:200])+']',f'def {name}h : Array ℤ := #['+ints(vec[200:])+']',f'def {name} : Table := fun upper i => if upper then {name}H[i.val]! else {name}h[i.val]!',''])
    for k,t in d['defect_tables'].items():
        if k in ('248','312','430'): table('archive'+k,t['H']+t['h'])
    for k,v in q['vectors'].items(): table('checkpoint'+k,v)
    lines.extend(['end ImbalancedChen.F082V4.Frozen',''])
    output.write_text('\n'.join(lines),encoding='utf-8')
    print('PASS literal export: 106 actions, 11760 weights, 142 point reads (91 shared), 200 log weights, 10 vectors of 400 entries')
    print('Lean source SHA256',hashlib.sha256(output.read_bytes()).hexdigest())
if __name__=='__main__': main(Path(sys.argv[1]),Path(sys.argv[2]))
