"""Exact literal arrays for a representative batch; no recurrence evaluation."""
import gzip,json,pathlib
p=pathlib.Path('/workspace/f031-v31-allchunk-emitter.BZAVmK')
r=pathlib.Path('/workspace/f031-atomic-blueprint-20261210')
def records(f):
 with gzip.open(f,'rt') as h: yield from map(json.loads,h)
d=next(x for x in records('/workspace/f031-v31-block443-provider-probe.biVhI1/GLOBAL_BATCH_EXACT_DEMANDS.jsonl.gz') if (x['chunk'],x['batch'])==(11304,0))
tb=sorted(int(k) for k in d['table_owners'] if k!='initial')
ab=sorted(map(int,d['prefix_owners']))
ti={32769+128*b+k for b in tb for k in range(128)}
ai={128*b+k for b in ab for k in range(129)}
T={x['i']:x['value'] for x in records(r/'F031_D04_TABLE_NODES.jsonl.gz') if x['i'] in ti}
A={x['n']:x['value'] for x in records(r/'F031_D04_PREFIX_VALUES.jsonl.gz') if x['n'] in ai}
assert set(T)==ti and set(A)==ai
s=['import CompactGuardedCatalog','import V31Batch11304_000','open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open F031V31','namespace F031V31CompactGuardedPilot']
for b in tb:
 s += [f'def T{b:04} : Array HistoricNode := #[',',\n'.join('  ⟨'+', '.join(T[32769+128*b+k])+'⟩' for k in range(128)),']']
for b in ab:
 s += [f'def A{b:04} : Array Pair := #[',',\n'.join('  ('+', '.join(A[128*b+k])+')' for k in range(129)),']']
s += ['def ct : ℕ → Array HistoricNode',*[f'  | {b} => T{b:04}' for b in tb],'  | _ => #[]','def ca : ℕ → Array Pair',*[f'  | {b} => A{b:04}' for b in ab],'  | _ => #[]',
 'theorem actualT : F031V31Batch11304_000.tableValues.all (tableKeyGuarded ct)=true := by decide +kernel',
 'theorem actualA : F031V31Batch11304_000.prefixValues.all (prefixKeyGuarded ca)=true := by decide +kernel',
 'theorem actualTBound : ∀ e ∈ F031V31Batch11304_000.tableValues, e.1 ≤ 196608 ∧ tileReader ct e.1=e.2 :=',
 '  tableCatalogGuarded_sound ct _ actualT',
 'theorem actualABound (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary ca b) :',
 '    ∀ e ∈ F031V31Batch11304_000.prefixValues, e.1 ≤ 163840 ∧ prefixReader ca e.1=e.2 :=',
 '  prefixCatalogGuarded_sound ca hJoin _ actualA',
 'end F031V31CompactGuardedPilot',
 *['#print axioms F031V31CompactGuardedPilot.'+n for n in ['actualT','actualA','actualTBound','actualABound']]]
(p/'src/CompactGuardedPilot.lean').write_text('\n'.join(s)+'\n')
print('actual tiles',tb,ab,'keys',d['counts'])
