import json,hashlib,collections,itertools,math
from pathlib import Path
from fractions import Fraction
base=Path('/workspace'); screen=json.loads((base/'p1a-g16-top16-20261203/evidence/S1_G16_CANDIDATE_SCREEN.json').read_text()); sel=collections.defaultdict(list)
for r in screen['selected_rows']:sel[r['cell']].append((r['row_id'],int(r['q96_floor'])))
assert len({(c,i) for c,rs in sel.items() for i,_ in rs})==2579
out=[]
for c, rs in sorted(sel.items()):
 p=base/'goldbach-research'/f'eighth-prefix-family-20261009-cell-{c:02d}.witness.json'; raw=p.read_bytes(); sha=hashlib.sha256(raw).hexdigest(); pin=next(x for x in screen['per_cell'] if x['cell']==c); assert sha==pin['sha256']; d=json.loads(raw); root=frozenset(range(len(d['vertices']))); facets=[frozenset(f) for f in d['facet_vertices']]; faces={frozenset(f['vertices']):f for f in d['face_ledger']}; byid={r['simplex_id']:r for r in d['simplices']}; pruned=collections.defaultdict(set); visited=set(); rows=[]
 for idx,q in rs:
  r=byid[idx]; assert int(r['jensen_floor_Q96'])==q; row=tuple(r['vertex_ids']); assert len(row)==9 and len(set(row))==9; rows.append(row); face=root; tail=row
  while len(face)>1:
   f=faces[face]; pivot=f['pivot']; assert pivot in face and pivot==max(face) and tail[0]==pivot; tail=tail[1:]; assert tail; children=[frozenset(ch) for ch in f['facet_sets'] if pivot not in ch and set(tail)<=set(ch)]; assert len(children)==1; child=children[0]; assert child<=face and pivot not in child and any(face&g==child for g in facets); pruned[face].add(child); visited.add(face); face=child
  assert tuple(face)==tail; visited.add(face)
 assert len(rows)==len(set(rows)); checks=0
 for f,chs in pruned.items():
  for a,b in itertools.permutations(chs,2):assert not a<=b; checks+=1
 from functools import lru_cache
 @lru_cache(None)
 def pull(f):
  if len(f)==1:return [tuple(f)]
  return [(faces[f]['pivot'],)+r for ch in pruned[f] for r in pull(ch)]
 actual=pull(root); assert set(rows)<=set(actual)
 out.append({'cell':c,'witness_sha256':sha,'selected_rows':len(rows),'selected_numerator':str(sum(q for _,q in rs)),'unique_visited_faces':len(visited),'retained_face_edges':sum(map(len,pruned.values())),'local_ordered_antichain_checks':checks,'naive_unordered_row_pairs':math.comb(len(rows),2),'pruned_pull_rows':len(actual),'pruned_pull_distinct':len(set(actual)),'extra_rows_not_counted':len(set(actual)-set(rows))})
num=sum(int(x['selected_numerator']) for x in out); assert num==int(screen['candidate_numerator']); threshold=Fraction(screen['threshold_fraction']); assert Fraction(num,2**96)>threshold
print(json.dumps({'status':'EXTERNAL_EXACT_SOURCE_SCREEN_ONLY','baseline':'0402b41ba16ffc9fb6a98739225b61e08f6843aa','cells':out,'selected_rows':sum(x['selected_rows'] for x in out),'selected_numerator':str(num),'threshold':str(threshold),'strict_margin':str(Fraction(num,2**96)-threshold),'naive_unordered_pairs':sum(x['naive_unordered_row_pairs'] for x in out),'local_ordered_antichain_checks':sum(x['local_ordered_antichain_checks'] for x in out),'unique_visited_faces':sum(x['unique_visited_faces'] for x in out),'retained_face_edges':sum(x['retained_face_edges'] for x in out),'not_verified':'No Lean instantiation of Shape, support geometry or 2579-row integration. Existing conditional threshold not an accepted physical budget.'},indent=2))
