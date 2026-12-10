#!/usr/bin/env python3
"""F031 V3.1 historical binding design generator. Does not compile or run production.
Inputs are recovered theorem RHS, not computed recurrence values.
Run against the three pinned JSON files. All outputs are UNCOMPILED drafts.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

PINS = {
    'HISTORICAL_TILES_72_74_EXACT_INPUTS.json': '80edc412d409971908ce84940a2ffae0e83400fa',
    'HISTORICAL_TILES_75_98_EXACT_INPUTS.json': '03a4f347f0a474f9a79459d8bc44f4d59b65688d',
    'HISTORICAL_27_TILE_RECEIPT_INDEX.json': '5ee22993968e06dd2c4939ee2faaff237027fb83',
}
def load(root, name):
    b = (root / name).read_bytes()
    if hashlib.sha1(f'blob {len(b)}\0'.encode() + b).hexdigest() != PINS[name]:
        raise ValueError('wrong input blob: ' + name)
    return json.loads(b)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    x, y, index = [load(a.inputs, n) for n in PINS]
    rows = x['rows'] + y['rows']
    if len(rows) != 3456 or [r['i'] for r in rows] != list(range(41985,45441)):
        raise ValueError('non-contiguous source records')
    sources = {r['module']: r for r in index['rows']}
    for r in rows:
        s = sources[r['module']]
        if not s['first'] <= r['i'] <= s['last'] or len(r['v']) != 4 or any(
            not isinstance(v, str) or re.fullmatch(r'-?\d+', v) is None for v in r['v']):
            raise ValueError('invalid exact source literal or provider')
    if a.out.exists():
        raise FileExistsError('use a new draft directory; no overwrites')
    a.out.mkdir(parents=True)
    manifest = []
    def emit(name, lines, targets, suppliers):
        content = '\n'.join(lines) + '\n'
        (a.out / (name+'.lean')).write_text(content, encoding='utf-8')
        manifest.append({'module':name, 'sha256':hashlib.sha256(content.encode()).hexdigest(),
                         'targets':targets, 'suppliers':suppliers,'status':'UNCOMPILED'})
    for b in range(72,99):
        rs = rows[(b-72)*128:(b-71)*128]
        tag = f'{b:04d}'
        name = 'HistoricalBind'+tag
        ns = 'F031V31.HistoricalBind'+tag
        providers = list(dict.fromkeys(r['module'] for r in rs))
        # Last module imports its original predecessors; explicit imports
        # preserve dependency identity even if restored archive layout differs.
        lines = ['import HistoricalTileBinding'] + ['import '+m for m in providers]
        lines += ['/-! UNCOMPILED historical proof-binding design. No recurrence replay. -/',
                  'open ImbalancedChen',
                  'open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast',
                  'open F031V31', 'namespace '+ns,
                  'def rows : Array HistoricNode := #[']
        lines += ['  ⟨'+', '.join(r['v'])+'⟩'+(',' if k<127 else '') for k,r in enumerate(rs)]
        lines += [']',f'theorem actual (k : ℕ) (hk : k < 128) :',
                  f'    lookup tableArray (idx {b} k)=lookup rows k := by',
                  '  interval_cases k']
        lines += [f"  · exact F031V3Construction.table_{r['i']}" for r in rs]
        lines += ['end '+ns,'#print axioms '+ns+'.actual']
        emit(name, lines,[ns+'.actual'],providers)
    # The first 72 arrays are original accepted data. Later arrays are exact
    # original theorem RHS, not generated values. The global candidate is
    # still required to agree with this one history selector.
    name = 'Historical99Assembly'
    lines = ['import Historical72Adapter']+[
        f'import HistoricalBind{b:04d}' for b in range(72,99)]
    lines += ['/-! UNCOMPILED. No production verification. -/',
        'open ImbalancedChen',
        'open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast',
        'namespace F031V31',
        'def historicalLaterTiles : ℕ → Array HistoricNode']
    lines += [f'  | {b} => HistoricalBind{b:04d}.rows' for b in range(72,99)]
    lines += ['  | _ => #[]',
        'def historical99Tiles (b : ℕ) : Array HistoricNode :=',
        '  if b < 72 then historical72Tiles b else historicalLaterTiles b',
        'theorem historical99_all (b : ℕ) (hb : b < 99) :',
        '    HistoricalTile historical99Tiles b := by',
        '  intro k hk',
        '  by_cases h : b < 72',
        '  · simpa only [historical99Tiles,if_pos h] using historical72_all b h k hk',
        '  · have hlo : 72 ≤ b := by omega',
        '    interval_cases b']
    lines += [f'    · exact HistoricalBind{b:04d}.actual k hk' for b in range(72,99)]
    lines += [
        'theorem historical99_transport (tiles : ℕ → Array HistoricNode)',
        '    (h : ∀ b, b < 99 → tiles b=historical99Tiles b) :',
        '    ∀ i, i ≤ 45440 → lookup tableArray i=tileReader tiles i := by',
        '  apply history_cut_agree tiles',
        '  intro b hb k hk',
        '  rw [h b hb]',
        '  exact historical99_all b hb k hk',
        'end F031V31',
        '#print axioms F031V31.historical99_all',
        '#print axioms F031V31.historical99_transport']
    emit(name,lines,['F031V31.historical99_all','F031V31.historical99_transport'],
         ['Historical72Adapter']+[f'HistoricalBind{b:04d}' for b in range(72,99)])
    (a.out/'DESIGN_GENERATION_MANIFEST.json').write_text(json.dumps({
        'status':'UNCOMPILED_HISTORICAL_BINDING_DESIGN','production_allowed':False,
        'inputs':PINS,'reused_value_theorems':3456,'new_recurrence_theorems':0,
        'modules':manifest},indent=2)+'\n')
    print('DESIGN_ONLY: 27 tile adapters + 1 assembly; no kernel validation performed')
if __name__ == '__main__':
    main()
