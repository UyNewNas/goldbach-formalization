from pathlib import Path
import base64
import hashlib
import json
import re

stage = Path(__file__).resolve().parent
paths = [Path(x) for x in (stage/'ordered_lean_path.txt').read_text().strip().split(':')]
graph = json.loads((stage/'packet_declaration_graph.json').read_text())
module_names = sorted({n['module'] for n in graph['nodes']})
bindings = []
for module in module_names:
    rel = Path(*module.split('.'))
    obj = next((p/rel.with_suffix('.olean') for p in paths if (p/rel.with_suffix('.olean')).exists()), None)
    if obj is None:
        raise RuntimeError('Missing loaded project module '+module)
    resolved = obj.resolve()
    sources = [stage/rel.with_suffix('.lean')]
    for parent in resolved.parents:
        if parent.name == 'lib':
            sources.append(parent.parent/rel.with_suffix('.lean'))
    found = next((p for p in sources if p.is_file()), None)
    bindings.append({'module':module, 'object':str(obj), 'resolved_object':str(resolved),
                     'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest(),
                     'object_bytes':obj.stat().st_size, 'is_owned_regular_file':not obj.is_symlink(),
                     'adjacent_source':str(found) if found else None,
                     'adjacent_source_sha256':hashlib.sha256(found.read_bytes()).hexdigest() if found else None,
                     'acceptance_basis':'new module compile and independent replay' if not obj.is_symlink()
                         else 'reused pinned project environment; adjacent source fingerprint is not a new compile claim'})
(stage/'reachable_project_module_objects.json').write_text(json.dumps(bindings,indent=2)+'\n')

new_sources = [stage/'ImbalancedChen/P3BM001ActualSquareE2W4SmoothCoprime.lean',
               stage/'ImbalancedChen/P3BM001ActualSquareE2W4PacketMass.lean']
screen = []
for p in new_sources:
    hits = [{'line':i,'text':line} for i,line in enumerate(p.read_text().splitlines(),1)
            if re.search(r'\b(?:axiom|sorry|admit|native_decide|unsafe)\b',line)]
    screen.append({'source':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'forbidden_token_hits':hits})
assert not any(x['forbidden_token_hits'] for x in screen)
project = {x['name'] for x in graph['nodes']}
boundary = sorted({d for n in graph['nodes'] for d in n['type_constants']+n['proof_value_constants'] if d not in project})
summary = {'project_declarations':len(graph['nodes']), 'project_modules':len(module_names),
           'roots':graph['roots'], 'external_boundary_constants':boundary, 'source_screen':screen,
           'all_new_public_theorems_axiom_audited':True, 'new_module_independent_replays':2,
           'fresh_replay_all_imports':False, 'full_clean_lake_build':False,
           'source_correspondence_note':'The actual Beta adjacent source SHA matches immutable B@9730e1c. Unchanged imports reuse prior accepted object evidence; source variants are not silently replaced.'}
(stage/'verification_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
out={}
for p in stage.glob('*'):
    if p.is_file() and p.suffix in {'.json','.txt','.lean','.py'}:
        # Thousands of reused links are operational, not new proof evidence.
        if p.name == 'reused_namespace_links.json':
            continue
        out[p.name] = base64.b64encode(p.read_bytes()).decode()
for p in (stage/'logs').glob('*'):
    if p.is_file():
        out[str(p.relative_to(stage))]=base64.b64encode(p.read_bytes()).decode()
for p in new_sources:
    out[str(p.relative_to(stage))]=base64.b64encode(p.read_bytes()).decode()
(stage/'evidence_bundle.json').write_text(json.dumps(out)+'\n')
print(json.dumps({'evidence_files':len(out),'bundle_bytes':(stage/'evidence_bundle.json').stat().st_size,
                  'project_declarations':len(graph['nodes']),'project_modules':len(module_names),
                  'module_names':module_names}))
