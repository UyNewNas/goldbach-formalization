import json,hashlib,pathlib
root=pathlib.Path('/workspace/f031-atomic-blueprint-20261210')
p=pathlib.Path('/workspace/f031-slava-fallback-20261206/primitive-2d-screen-20261206/trial2.json')
m=pathlib.Path('/workspace/f031-concrete-partition-20261208.ucf4n151/SOURCE_MAP.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf'
assert hashlib.sha256(m.read_bytes()).hexdigest()=='a3e0840b052055a7514cb3f6b959f8e21976f00f389069114145e5c1dcb1335d'
data=json.loads(p.read_text())['leaves']; ids=[i for c in json.loads(m.read_text())['chunk_details'] for i in c['source_row_ids_dfs']]
assert sorted(ids)==list(range(11308))
assert ids[:18]==[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54,15]
rows=[]
for i in range(18,11308):
 k=ids[i]; x0,x1,y0,y1,u,n=data[k]
 rows.append(dict(id=f'F031.R.{i:05}',dfs=i,source_index=k,xy=[x0,x1,y0,y1],den=805306368000,upper_Q80=str(u),stored_piece_count=n,status='CENSUS_ONLY',construction_ready=False))
assert sum(int(r['upper_Q80']) for r in rows)==144428569432343675334761
assert sum(r['stored_piece_count'] for r in rows)==91161
(root/'F031_REMAINDER_ROW_CENSUS.jsonl').write_text(''.join(json.dumps(r,separators=(',',':'))+'\n' for r in rows))
print('ROWS',len(rows),'SUM',sum(int(r['upper_Q80']) for r in rows),'PIECE_COUNT',sum(r['stored_piece_count'] for r in rows))
for f in sorted(root.glob('*')): print(hashlib.sha256(f.read_bytes()).hexdigest(),f)
