"""Collect fresh targeted receipts, actual declaration edges and object identities."""
from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess

ROOT = Path('/workspace/p1a-s1-upper-20261202')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
MODULES = ['P2StageOneUpperBudget', 'P1Full87OriginalFourthTaggedDensity',
           'P4AStageOneRetainedEighthDensity']

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def reports(text):
    result = []
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S):
        axioms = sorted({x.strip() for x in body.split(',') if x.strip()})
        assert set(axioms) <= ALLOWED, (name, axioms)
        result.append({'declaration': name, 'axioms': axioms})
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        result.append({'declaration': name, 'axioms': []})
    return result

def main():
    context = json.loads((ROOT/'CONTEXT.json').read_text())
    accepted = []
    for name in MODULES:
        rec = json.loads((ROOT/(name+'.validation.json')).read_text())
        src = (ROOT/'src/ImbalancedChen'/(name+'.lean')).read_bytes()
        assert sha(src) == rec['source_sha256']
        assert all(rec[p]['exit_code'] == 0 for p in ['normal', 'kernel'])
        logs = {p: Path(rec[p]['log']).read_text() for p in ['normal', 'kernel']}
        assert all(sha(Path(rec[p]['log']).read_bytes()) == rec[p]['log_sha256']
                   for p in ['normal', 'kernel'])
        axes = reports(logs['normal'])
        expected = len(re.findall(rb'^#print axioms ', src, re.M))
        assert len(axes) == expected
        accepted.append({**rec, 'source_git_blob_sha': blob(src),
                         'axiom_reports': axes, 'logs': logs})
    audit_rec = json.loads((ROOT/'declaration-dag-audit.validation.json').read_text())
    assert audit_rec['exit_code'] == 0
    audit_log = (ROOT/'logs/declaration-dag-audit.log').read_text()
    assert sha((ROOT/'logs/declaration-dag-audit.log').read_bytes()) == audit_rec['log_sha256']
    audit_axes = reports(audit_log)
    assert len(audit_axes) == 5
    graph = json.loads((ROOT/'declaration-dag.json').read_text())
    nodes = {n['name']: n for n in graph['nodes']}
    assert len(nodes) == graph['project_node_count']
    assert not [n for n in nodes.values() if n['kind'] == 'axiom']

    def closure(starts):
        seen = set()
        todo = list(starts)
        while todo:
            name = todo.pop()
            if name in seen or name not in nodes:
                continue
            seen.add(name)
            n = nodes[name]
            todo.extend(n['type_edges']+n['value_edges'])
        return sorted(seen)

    roots = []
    for name in graph['roots']:
        n = nodes[name]
        tc, vc = closure(n['type_edges']), closure(n['value_edges'])
        all_nodes = sorted(set(tc+vc+[name]))
        modules = sorted({nodes[x]['module'] for x in all_nodes})
        roots.append({'root': name, 'type_reachable_project_constants': tc,
                      'value_reachable_project_constants': vc, 'modules': modules,
                      'g19_named_modules': [m for m in modules if re.search('G19|Saving19', m)],
                      'numeric_or_aggregate_candidates': [m for m in modules if re.search(
                          'G19Prod|Saving19.*(Floor|Certificate|Original28918)|Saved86|ArchivedIntegralRows', m)]})
    used_modules = sorted({n['module'] for n in nodes.values()})
    objects = []
    for mod in used_modules:
        p = ROOT/'lib'/Path(mod.replace('.', '/')+'.olean')
        assert p.exists(), (mod, str(p))
        real = p.resolve()
        obj = {'module': mod, 'olean_path': str(p), 'resolved_olean': str(real),
               'olean_sha256': sha(real.read_bytes()), 'olean_bytes': real.stat().st_size}
        raw = str(real)
        if '/.lake/build/lib/lean/' in raw:
            a, b = raw.split('/.lake/build/lib/lean/', 1)
            source = Path(a)/Path(b).with_suffix('.lean')
        elif '/lib/' in raw:
            a, b = raw.rsplit('/lib/', 1)
            source = Path(a)/'src'/Path(b).with_suffix('.lean')
        else:
            source = None
        obj['inferred_adjacent_source'] = str(source) if source else None
        obj['adjacent_source_exists'] = bool(source and source.exists())
        if source and source.exists():
            data = source.read_bytes()
            obj.update(source_sha256=sha(data), source_git_blob_sha=blob(data),
                       source_bytes=len(data))
        objects.append(obj)
    lean_version = subprocess.run([context['lean'], '--version'], text=True,
                                  capture_output=True, check=True).stdout.strip()
    mathlib_head = subprocess.run(['git','-C','/workspace/blue-member-build/.lake/packages/mathlib',
                                  'rev-parse','HEAD'], text=True, capture_output=True, check=True).stdout.strip()
    assert '4.33.0-rc1' in lean_version
    assert mathlib_head == 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'
    result = {'schema': 's1-upper-budget-and-retained-eighth-v1',
              'source_baseline': context['source_head'], 'lean_version': lean_version,
              'mathlib_commit': mathlib_head, 'fresh_whole_branch_build': False,
              'context': context, 'accepted_modules': accepted,
              'declaration_audit': {**audit_rec, 'axiom_reports': audit_axes, 'log': audit_log},
              'declaration_dag_sha256': sha((ROOT/'declaration-dag.json').read_bytes()),
              'project_declaration_count': len(nodes), 'module_objects': objects,
              'root_dependency_summaries': roots,
              'evidence_limit': 'Fresh normal/kernel checks for the three listed modules; transitive project objects are reused and fingerprinted, not all rebuilt.'}
    data = (json.dumps(result, ensure_ascii=False, indent=2)+'\n').encode()
    (ROOT/'validation-full.json').write_bytes(data)
    (ROOT/'validation-full.json.gz').write_bytes(gzip.compress(data, mtime=0))
    dag = (ROOT/'declaration-dag.json').read_bytes()
    (ROOT/'declaration-dag.json.gz').write_bytes(gzip.compress(dag, mtime=0))
    short = {'accepted_modules': len(accepted),
             'new_module_axiom_reports': sum(len(x['axiom_reports']) for x in accepted),
             'additional_audit_reports': len(audit_axes), 'project_nodes': len(nodes),
             'project_modules': len(objects),
             'missing_adjacent_sources': [x['module'] for x in objects if not x['adjacent_source_exists']],
             'root_summaries': [{k:v for k,v in x.items() if k not in [
                 'type_reachable_project_constants','value_reachable_project_constants','modules']}
                               for x in roots],
             'artifacts': []}
    for n in ['validation-full.json.gz','declaration-dag.json.gz']:
        b = (ROOT/n).read_bytes()
        short['artifacts'].append({'name': n, 'bytes': len(b), 'sha256': sha(b)})
    (ROOT/'validation-summary.json').write_text(json.dumps(short,indent=2)+'\n')
    print(json.dumps(short,indent=2), flush=True)

if __name__ == '__main__':
    main()
