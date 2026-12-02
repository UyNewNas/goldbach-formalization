"""Collect exact G16 bridge checks, declaration dependencies and source provenance."""
from pathlib import Path
import base64
import gzip
import hashlib
import json
import os
import re
import subprocess
import tarfile
import time

ROOT = Path('/workspace/p1a-g16-integral-20261202')
ALLOWED = {'Classical.choice', 'propext', 'Quot.sound'}
DONOR = Path('/workspace/p1a-line-a-20261130/fourteen-tuple-prepared/P2OriginalFourteenSignedTrimPayment-attempt-00001/INPUT_PINS.json')

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

def fp(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': sha(data),
            'git_blob_sha': blob(data)}

def axioms(text):
    result = []
    for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S):
        ax = sorted({x.strip() for x in body.split(',') if x.strip()})
        assert set(ax) <= ALLOWED, (name, ax)
        result.append({'declaration': name, 'axioms': ax})
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        result.append({'declaration': name, 'axioms': []})
    return result

def main():
    context = json.loads((ROOT/'CONTEXT.json').read_text())
    manifest = json.loads((ROOT/'build-manifest.json').read_text())
    assert len(manifest) == len({row['module'] for row in manifest}) == 18
    assert {kind: sum(row['kind'] == kind for row in manifest)
            for kind in {row['kind'] for row in manifest}} == {
                'RESTORE_MISSING_ACCEPTED_OBJECT': 16,
                'ORIGINAL_SOURCE_BINDING_FIRST_ACCEPTANCE': 1,
                'NEW_EXACT_ORIGINAL_INTEGRAL_BRIDGE': 1}
    accepted = []
    for entry in manifest:
        name = entry['module'].split('.')[-1]
        rec = json.loads((ROOT/(name+'.validation.json')).read_text())
        assert rec['module'] == entry['module'] and rec['kind'] == entry['kind'], name
        assert rec['source'] == entry['source'], name
        assert rec['source_baseline'] == context['source_head'], name
        source = Path(rec['source']['path'])
        assert fp(source) == rec['source'], name
        assert all(rec[p]['exit_code'] == 0 for p in ['normal', 'kernel']), name
        if 'prior_receipt' in entry:
            saved = fp(ROOT/'prior-receipts'/(name+'.json'))
            assert all(saved[key] == entry['prior_receipt'][key]
                       for key in ['bytes', 'sha256', 'git_blob_sha']), name
        logs = {}
        for phase in ['normal', 'kernel']:
            path = Path(rec[phase]['log']['path'])
            assert fp(path) == rec[phase]['log']
            logs[phase] = path.read_text()
        assert fp(Path(rec['object']['path'])) == rec['object']
        axes = axioms(logs['normal'])
        assert len(axes) == len(re.findall(rb'^#print axioms ', source.read_bytes(), re.M))
        accepted.append({**rec, 'axiom_reports': axes, 'logs': logs})
    assert len(accepted) == 18
    env = os.environ.copy()
    env['LEAN_PATH'] = ':'.join(context['LEAN_PATH'])
    command = [context['lean'], '-DwarningAsError=true', str(ROOT/'DeclarationDagAudit.lean')]
    log = ROOT/'logs/declaration-dag-audit.log'
    start = time.monotonic()
    timed_out = False
    with log.open('wb') as stream:
        try:
            p = subprocess.run(command, cwd=ROOT/'src', env=env, stdout=stream,
                               stderr=subprocess.STDOUT, timeout=240)
            code = p.returncode
        except subprocess.TimeoutExpired:
            code, timed_out = 124, True
    audit_rec = {'command': command, 'exit_code': code,
                 'timeout_seconds': 240, 'timed_out': timed_out,
                 'seconds': time.monotonic()-start, 'log': fp(log),
                 'audit_source': fp(ROOT/'DeclarationDagAudit.lean')}
    (ROOT/'declaration-dag-audit.validation.json').write_text(json.dumps(audit_rec,indent=2)+'\n')
    if code:
        print(log.read_text()[-18000:], flush=True)
        raise SystemExit(code if code > 0 else 1)
    audit_axes = axioms(log.read_text())
    expected_axes = re.findall(r'^#print axioms (\S+)\s*$',
                               (ROOT/'DeclarationDagAudit.lean').read_text(), re.M)
    assert len(expected_axes) == len(set(expected_axes)) == 7
    assert sorted(row['declaration'] for row in audit_axes) == sorted(expected_axes)
    graph = json.loads((ROOT/'declaration-dag.json').read_text())
    assert graph['roots'] == [
        'ImbalancedChen.P2OriginalSaving16Full87Integral.original_cell_integral_eq_full87',
        'ImbalancedChen.P2OriginalSaving16Full87Integral.original_region_integral_eq_full87_sum']
    assert set(graph['roots']) <= set(expected_axes)
    nodes = {n['name']: n for n in graph['nodes']}
    assert len(nodes) == len(graph['nodes']) == graph['project_node_count']
    assert not [x for x in nodes.values() if x['kind'] == 'axiom']

    def closure(starts):
        todo, seen = list(starts), set()
        while todo:
            name = todo.pop()
            if name in seen or name not in nodes:
                continue
            seen.add(name)
            row = nodes[name]
            todo.extend(row['type_edges']+row['value_edges'])
        return sorted(seen)

    roots = []
    for name in graph['roots']:
        root = nodes[name]
        tc, vc = closure(root['type_edges']), closure(root['value_edges'])
        used = sorted({nodes[n]['module'] for n in set(tc+vc+[name])})
        roots.append({'root': name, 'type_reachable_project_constants': tc,
                      'value_reachable_project_constants': vc, 'modules': used,
                      'g19_named_modules': [m for m in used if re.search('G19|Saving19',m)],
                      'numeric_archive_modules': [m for m in used if re.search(
                          'G19Prod|Original28918|Saving16OriginalArchive|Saving16OwnedIntegral|ArchivedIntegralRows',m)]})
    donor_bytes = DONOR.read_bytes()
    assert {'path': str(DONOR), 'bytes': len(donor_bytes),
            'sha256': sha(donor_bytes), 'git_blob_sha': blob(donor_bytes)} == context['donor_manifest']
    donor = json.loads(donor_bytes)['source_context']
    donor_snapshot = ROOT/'prior-receipts/DONOR_INPUT_PINS.json'
    donor_snapshot.write_bytes(donor_bytes)
    fresh = {r['module']: r for r in accepted}
    objects = []
    for module in sorted({n['module'] for n in nodes.values()}):
        selected = ROOT/'lib'/Path(module.replace('.', '/')+'.olean')
        assert selected.is_file(), module
        actual = selected.resolve()
        row = {'module': module, 'selected_olean': str(selected),
               'object': fp(actual), 'source_binding_basis': None}
        source = None
        if module in fresh:
            rec = fresh[module]
            assert rec['object']['sha256'] == row['object']['sha256']
            source = Path(rec['source']['path'])
            row['source_binding_basis'] = 'FRESH_NORMAL_AND_KERNEL_RECEIPT'
        elif module in donor and any(
                obj['fingerprint']['sha256'] == row['object']['sha256']
                for obj in donor[module]['objects']):
            pin = donor[module]['source']
            source = Path(pin['path'])
            if source.is_file():
                assert sha(source.read_bytes()) == pin['sha256']
                row['source_binding_basis'] = 'MATCHED_ACCEPTED_DONOR_OBJECT_AND_SOURCE'
            else:
                source = None
        if source is None:
            path = str(actual)
            if '/.lake/build/lib/lean/' in path:
                a, b = path.split('/.lake/build/lib/lean/', 1)
                candidate = Path(a)/Path(b).with_suffix('.lean')
            elif '/lib/' in path:
                a, b = path.rsplit('/lib/',1)
                candidate = Path(a)/'src'/Path(b).with_suffix('.lean')
            else:
                candidate = None
            if candidate and candidate.is_file():
                source = candidate
                row['source_binding_basis'] = 'ADJACENT_SOURCE_BYTES_RECORDED_REUSED_OBJECT'
        if source:
            row['source'] = {**fp(source), 'git_blob_sha': blob(source.read_bytes())}
        else:
            row['source'] = None
        objects.append(row)
    lean_version = subprocess.run([context['lean'],'--version'],capture_output=True,text=True,check=True).stdout.strip()
    mathlib = subprocess.run(['git','-C','/workspace/blue-member-build/.lake/packages/mathlib','rev-parse','HEAD'],capture_output=True,text=True,check=True).stdout.strip()
    assert '4.33.0-rc1' in lean_version
    assert mathlib == 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'
    result = {'schema': 'original-g16-full87-integral-identity-v1',
              'source_baseline': context['source_head'], 'lean_version': lean_version,
              'mathlib_commit': mathlib, 'fresh_whole_branch_build': False,
              'context': context, 'build_manifest': manifest, 'accepted_modules': accepted,
              'donor_manifest_snapshot': fp(donor_snapshot),
              'declaration_audit': {**audit_rec,'axiom_reports':audit_axes,'log_text':log.read_text()},
              'module_objects': objects, 'root_dependency_summaries': roots,
              'project_declaration_count': len(nodes),
              'source_correspondence_status': 'PENDING_PINNED_REPOSITORY_COMPARISON',
              'counts': {'new_integral_bridge_theorems': 2, 'original_formula_closures': 0,
                         'stage_one_formula_closures': 0, 'numerical_certificate_rows': 0,
                         'source_row_equalities': 14*96, 'source_row_coordinate_equalities': 14*96*9},
              'limit': 'Fresh normal and independent kernel for 18 listed modules. Sixteen restore accepted proofs whose objects were missing; one original source binding and one new bridge. Unchanged transitive objects are reused and fingerprinted, not all rebuilt.'}
    data = (json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode()
    (ROOT/'validation-full.json').write_bytes(data)
    (ROOT/'validation-full.json.gz').write_bytes(gzip.compress(data,mtime=0))
    graph_bytes = (ROOT/'declaration-dag.json').read_bytes()
    (ROOT/'declaration-dag.json.gz').write_bytes(gzip.compress(graph_bytes,mtime=0))
    summary = {'source_baseline':context['source_head'],'accepted_modules':len(accepted),
               'new_target_normal':accepted[-1]['normal'],'new_target_kernel':accepted[-1]['kernel'],
               'audit_axiom_reports':len(audit_axes),'project_declarations':len(nodes),
               'project_modules':len(objects), 'missing_sources':[r['module'] for r in objects if r['source'] is None],
               'roots':[{k:v for k,v in r.items() if k not in ['modules','type_reachable_project_constants','value_reachable_project_constants']} for r in roots],
               'counts':result['counts']}
    (ROOT/'validation-summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n')
    names = ['validation-full.json.gz','validation-summary.json','declaration-dag.json.gz',
             'declaration-dag-audit.validation.json','build-manifest.json','CONTEXT.json',
             'prepare_and_run.py','collect_validation.py','DeclarationDagAudit.lean']
    names += [str(p.relative_to(ROOT)) for rel in ['src','prior-receipts','logs','failed-attempts']
              for p in sorted((ROOT/rel).rglob('*')) if p.is_file()]
    names += [p.name for p in sorted(ROOT.glob('*.validation.json')) if p.name not in names]
    with tarfile.open(ROOT/'evidence-transfer.tar.gz','w:gz') as archive:
        for name in names:
            archive.add(ROOT/name,arcname=name,recursive=False)
    print(json.dumps({**summary,'transfer':fp(ROOT/'evidence-transfer.tar.gz')},ensure_ascii=False,indent=2),flush=True)

if __name__ == '__main__':
    main()
