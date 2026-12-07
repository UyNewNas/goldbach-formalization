import sys,hashlib,json,importlib.util
from pathlib import Path
d,s=map(Path,sys.argv[1:3])
width=int(sys.argv[3]); blocks=int(sys.argv[4]); start_block=int(sys.argv[5]); start_grid=int(sys.argv[6])
spec=importlib.util.spec_from_file_location('original',s)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
P=m.Primitive()
header='''import ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows
open ImbalancedChen.P2HistoricSieveTableSemantics
open ImbalancedChen.P2OriginalCompactPrimitive2DFast
open ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows
namespace F031CheckedRows
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
'''
records=[]
for b in range(start_block,start_block+blocks):
    i=start_grid+(b-start_block)*width; n=32768+i; k=width; end=n+k
    name=f'Block{b:04d}'
    prev='(fun _ => initial)' if b==0 else f'reader{b-1:04d}'
    prior='initial_prefix' if b==0 else f'prefix{b-1:04d}'
    pa=f'({P.lo[n]},{P.hi[n]})'
    pb=f'({P.lo[end]},{P.hi[end]})'
    priorprim='(show fastPrimitive 0 = (0,0) by rfl)' if b==0 else f'primitive{b-1:04d}'
    values=[[getattr(P.t,f)[j] for f in ('ll','lh','hl','hh')] for j in range(n+1,end+1)]
    body='def rows%04d : Array HistoricNode := #[\n'%b+',\n'.join('  ⟨'+','.join(map(str,v))+'⟩' for v in values)+'\n]\n'
    body+=f'def reader{b:04d} : Reader := extendRows {n} {prev} rows{b:04d}\n'
    body+=f'theorem check{b:04d} : BlockOK {n} {prev} rows{b:04d} := by decide +kernel\n'
    body+=f'theorem prefix{b:04d} : PrefixOK {end} reader{b:04d} :=\n  extendRows_sound {n} {prev} rows{b:04d} {prior} check{b:04d} (by decide)\n'
    body+=f'theorem run{b:04d} : runFrom reader{b:04d} {k} {i} {pa} = {pb} := by decide +kernel\n'
    body+=f'theorem primitive{b:04d} : fastPrimitive {i+k} = {pb} :=\n  (primitive_block_sound reader{b:04d} {i} {k} (by decide) prefix{b:04d} {pa} {priorprim}).trans run{b:04d}\n'
    body+=f'#print axioms prefix{b:04d}\n#print axioms primitive{b:04d}\n'
    source=(header if b==0 else f'import {name[:-4]}{b-1:04d}\nopen ImbalancedChen.P2HistoricSieveTableSemantics\nopen ImbalancedChen.P2OriginalCompactPrimitive2DFast\nopen ImbalancedChen.P2OriginalCompactPrimitive2DCheckedRows\nnamespace F031CheckedRows\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n')+body+'end F031CheckedRows\n'
    path=d/'src'/f'{name}.lean';path.write_text(source)
    records.append({'module':name,'first_node':n+1,'last_node':end,'first_grid_interval':i,'last_grid_interval':i+k-1,'start_primitive':[str(P.lo[n]),str(P.hi[n])],'end_primitive':[str(P.lo[end]),str(P.hi[end])],'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'row_count':k})
(d/'BLOCK_INPUTS.json').write_text(json.dumps({'source_sha256':hashlib.sha256(s.read_bytes()).hexdigest(),'width':width,'blocks':records},indent=2)+'\n')
print(json.dumps(records))
