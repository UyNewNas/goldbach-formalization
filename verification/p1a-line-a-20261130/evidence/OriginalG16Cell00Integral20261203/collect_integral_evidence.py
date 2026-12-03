#!/usr/bin/env python3
"""Pin the actual cell00 integral declaration closure and its selected files.

This reads existing builds and receipts. It does not run or accept a proof.
Historical source/object evidence is kept distinct from fresh verification.
"""
from pathlib import Path
import gzip
import hashlib
import json
import re

ROOT = Path('/workspace/p1a-g16-cell00-integral-20261203')
OLD_NUM = Path('/workspace/p1a-g16-cell00-20261203')
OLD_GEO = Path('/workspace/p1a-g16-integral-20261202')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def fingerprint(path):
    path = Path(path)
    data = path.read_bytes()
    return {'path': str(path), 'realpath': str(path.resolve()), 'bytes': len(data),
            'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha': hashlib.sha1(b'blob ' + str(len(data)).encode()
                                         + b'\0' + data).hexdigest()}


def same_pin(observed, expected):
    return bool(expected.get('sha256')) and all(
        key not in expected or observed[key] == expected[key]
        for key in ('bytes', 'sha256', 'git_blob_sha'))


def read(path):
    return json.loads(Path(path).read_text())


def main():
    ctx = read(ROOT / 'CONTEXT.json')
    graph = read(ROOT / 'evidence/declaration-dag.json')
    nodes = {node['name']: node for node in graph['nodes']}
    assert len(nodes) == graph['project_node_count']
    assert set(graph['roots']) <= nodes.keys()
    assert not [n for n in nodes.values() if n['kind'] == 'axiom']
    external = {n['name']: n['module'] for n in graph['external_constants']}
    assert all(e in nodes or e in external for n in nodes.values()
               for e in n['type_edges'] + n['value_edges'])
    modules = sorted({node['module'] for node in nodes.values()})
    audit = read(ROOT / 'evidence/DECLARATION_AUDIT.json')
    assert audit['exit_code'] == 0
    assert fingerprint(ROOT / 'DeclarationDagAudit.lean')['sha256'] == audit['source_sha256']
    log = Path(audit['log']).read_text()
    axioms = {name: sorted(set(x.strip() for x in body.split(',') if x.strip()))
              for name, body in re.findall(
                  r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S)}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
        axioms[name] = []
    assert all(r in axioms and set(axioms[r]) <= ALLOWED for r in graph['roots'])

    candidates = {}
    inputs = []

    def add(module, obj, source, basis, evidence):
        candidates.setdefault(module, []).append(
            {'object': obj, 'source': source, 'basis': basis, 'evidence': evidence})

    num_path = OLD_NUM / 'evidence/FINAL_SOURCE_BINDING.json'
    num = read(num_path)
    assert not num['unresolved_modules']
    inputs.append(fingerprint(num_path))
    for b in num['bindings']:
        assert b['status'] == 'MATCHED'
        add(b['module'], b['object'], b['source'],
            'REUSED_PRIOR_CELL00_SOURCE_OBJECT_BINDING', str(num_path))

    geo_path = OLD_GEO / 'validation-full.json'
    geo = read(geo_path)
    inputs.append(fingerprint(geo_path))
    for b in geo['accepted_modules']:
        assert b['normal']['exit_code'] == 0 and b['kernel']['exit_code'] == 0
        add(b['module'], b['object'], b['source'],
            'REUSED_PRIOR_NORMAL_KERNEL_SOURCE_OBJECT', str(geo_path))
    for b in geo['module_objects']:
        if b.get('source'):
            add(b['module'], b['object'], b['source'],
                'REUSED_PRIOR_PINNED_CONTEXT:' + b['source_binding_basis'], str(geo_path))

    donor_path = Path(ctx['donor_manifest']['path'])
    donor_pin = fingerprint(donor_path)
    assert same_pin(donor_pin, ctx['donor_manifest'])
    inputs.append(donor_pin)
    for module, b in read(donor_path)['source_context'].items():
        module = module if module.startswith('ImbalancedChen.') else 'ImbalancedChen.' + module
        for obj in b.get('objects', []):
            obj = obj.get('fingerprint', obj)
            if str(obj.get('path', '')).endswith('.olean') and b.get('source'):
                add(module, obj, b['source'], 'REUSED_PINNED_DONOR_CONTEXT', str(donor_path))

    jensen_path = Path('/workspace/p1a-line-a-20261130/saving16-endpoint-prepared/'
                       'jensen/attempt-00001/INPUT_CONTEXT.json.gz')
    jensen_pin = fingerprint(jensen_path)
    assert jensen_pin['sha256'] == 'b180613f8a36ea6a5237382f1b3d234e3fa87d82b91fb0c2c22002056a350549'
    assert jensen_pin['git_blob_sha'] == '0ae6507e168fdd334c5e5910bd0b4b0d58374ae8'
    inputs.append(jensen_pin)
    jensen = json.loads(gzip.decompress(jensen_path.read_bytes()))
    pins = {p['path']: p for p in jensen['pins']}
    used_jensen = []
    for module in modules:
        entry = jensen['modules'].get(module)
        if not entry or entry['source'] not in pins:
            continue
        source = pins[entry['source']]
        suffix = '/' + module.replace('.', '/') + '.olean'
        for obj in jensen['pins']:
            if obj['path'].endswith(suffix):
                add(module, obj, source, 'REUSED_PINNED_JENSEN_INPUT_CONTEXT', str(jensen_path))
                used_jensen.append({'module': module, 'source': source, 'object': obj})
    (ROOT / 'evidence/JENSEN_CONTEXT_REUSED_ENTRIES.json').write_text(json.dumps(
        {'input_context': jensen_pin, 'entries': used_jensen,
         'scope': 'Pinned historical input provenance; no fresh dependency replay claimed.'},
        indent=2) + '\n')

    direct_path = ROOT / 'reference/DirectRowIntegral-VALIDATION_RESULTS.json'
    direct = read(direct_path)
    assert direct['exit_code'] == 0 and direct['normal'] == direct['leanchecker'] == 'PASS'
    direct_source = fingerprint(ROOT / 'reference/P2OriginalSaving19DirectRowIntegral.lean')
    assert direct_source['sha256'] == direct['source_sha256']
    assert direct_source['git_blob_sha'] == '6f8326063e19835a6f601ce11c8e5af879b6e78a'
    assert fingerprint(direct_path)['git_blob_sha'] == 'a1b68fe3f518aafa8d3f5e8b8eca22bcaf9058fe'
    inputs.append(fingerprint(direct_path))
    add('ImbalancedChen.P2OriginalSaving19DirectRowIntegral',
        {'sha256': direct['olean_sha256']}, direct_source,
        'REUSED_PINNED_NORMAL_KERNEL_RECEIPT', str(direct_path))

    fresh = {}
    receipts = sorted((ROOT / 'evidence').glob('VALIDATION_ATTEMPT*.json'),
                      key=lambda p: int(re.search(r'ATTEMPT(\d+)', p.name).group(1)))
    for path in receipts:
        data = read(path)
        if not data:
            continue
        module = 'ImbalancedChen.' + data[0]['module']
        fresh[module] = {'phases': data, 'receipt': fingerprint(path)}

    bindings = []
    for module in modules:
        relative = module.replace('.', '/')
        selected = next((Path(p) / (relative + '.olean') for p in ctx['LEAN_PATH']
                         if (Path(p) / (relative + '.olean')).is_file()), None)
        assert selected is not None, module
        obj = fingerprint(selected)
        record = {'module': module, 'selected_object': str(selected), 'object': obj,
                  'status': 'UNRESOLVED', 'errors': []}
        if module in fresh:
            f = fresh[module]
            phases = f['phases']
            source = fingerprint(ROOT / 'src' / (relative + '.lean'))
            assert [p['phase'] for p in phases] == ['normal', 'kernel'], module
            assert all(p['exit_code'] == 0 and p['source_sha256'] == source['sha256']
                       and p['object_sha256'] == obj['sha256'] for p in phases), module
            assert not selected.is_symlink(), module
            assert phases[0]['argv'][phases[0]['argv'].index('-o') + 1] == str(selected)
            assert module in phases[1]['argv']
            record.update(source=source, status='MATCHED', basis='FRESH_NORMAL_AND_KERNEL',
                          evidence=f, logs=[fingerprint(p['log']) for p in phases])
        else:
            matches = [c for c in candidates.get(module, []) if same_pin(obj, c['object'])]
            for c in matches:
                source_path = Path(c['source']['path'])
                if source_path.is_file():
                    observed = fingerprint(source_path)
                    if same_pin(observed, c['source']):
                        record.update(source=observed, status='MATCHED', basis=c['basis'],
                                      evidence=c['evidence'])
                        break
            if record['status'] != 'MATCHED':
                record['errors'] = ['NO_EXISTING_SOURCE_AND_OBJECT_PIN_MATCH']
                record['matching_object_candidates'] = matches
        bindings.append(record)

    repo_checks = read(ROOT / 'reference/REPOSITORY_SOURCE_CHECKS.json')
    by_module = {r['module']: r for r in repo_checks}
    for b in bindings:
        if b['status'] != 'MATCHED':
            continue
        if b['basis'] == 'FRESH_NORMAL_AND_KERNEL':
            b['repository_path'] = ('verification/p1a-line-a-20261130/sources/'
                                    + b['module'].replace('.', '/') + '.lean')
            b['publication_required'] = True
        else:
            check = by_module[b['module']]
            assert not check.get('error')
            assert check['actual_blob'] == b['source']['git_blob_sha'], b['module']
            b['repository_path'] = check['path']
            b['repository_source_commit'] = ctx['base_commit']
            b['publication_required'] = False

    def closure(starts):
        pending, seen = list(starts), set()
        while pending:
            name = pending.pop()
            if name in seen or name not in nodes:
                continue
            seen.add(name)
            pending.extend(nodes[name]['type_edges'] + nodes[name]['value_edges'])
        return sorted(seen)

    unresolved = [b['module'] for b in bindings if b['status'] != 'MATCHED']
    roots = []
    for root in graph['roots']:
        tc = closure(nodes[root]['type_edges'])
        vc = closure(nodes[root]['value_edges'])
        used = sorted({nodes[n]['module'] for n in set(tc + vc + [root])})
        roots.append({'root': root, 'type_reachable_count': len(tc),
                      'value_reachable_count': len(vc), 'modules': used,
                      'axioms': axioms[root],
                      'unresolved_modules': sorted(set(used) & set(unresolved))})

    g19_names = sorted(n for n in nodes if '.P2OriginalSaving19' in n)
    report = {'schema': 'original-g16-cell00-integral-evidence-v1',
              'baseline': ctx['base_commit'], 'fresh_whole_branch_build': False,
              'status': 'ALL_ACTUAL_ROOT_SOURCES_MATCHED' if not unresolved else 'PARTIAL',
              'context': fingerprint(ROOT / 'CONTEXT.json'), 'inputs': inputs,
              'declaration_audit': audit, 'graph': fingerprint(ROOT / 'evidence/declaration-dag.json'),
              'module_count': len(modules), 'project_declaration_count': len(nodes),
              'bindings': bindings, 'roots': roots, 'unresolved_modules': unresolved,
              'used_g19_declarations': g19_names,
              'nonneutral_g19_constants': [n for n in g19_names if n.split('.')[-1]
                  in {'gap', 'factors', 'PhysicalRows', 'conservativeDensity',
                      'comparisonCap', 'newCap', 'comparisonQ', 'newQ',
                      'floor_le_simplex_integral'}],
              'external_origin_modules': sorted(set(external.values())),
              'original_parsed_archive_binding': 'OPEN',
              'new_closed_original_F_formulas': 0, 'new_closed_S1_formulas': 0,
              'actual_cell00_integral_rows': 8, 'cell00_floor_numerator': 13236428172062120,
              'full_G16_endpoint': 'OPEN'}
    target = ROOT / 'evidence/SOURCE_OBJECT_AUDIT.json'
    target.write_text(json.dumps(report, indent=2) + '\n')
    (ROOT / 'evidence/SOURCE_OBJECT_AUDIT.json.gz').write_bytes(
        gzip.compress(target.read_bytes(), mtime=0))
    summary = {k: report[k] for k in ('status', 'module_count', 'project_declaration_count',
                                    'unresolved_modules', 'actual_cell00_integral_rows')}
    summary['bindings'] = [{k: b.get(k) for k in ('module', 'status', 'basis', 'source')}
                           for b in bindings]
    (ROOT / 'evidence/source-object-summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary, ensure_ascii=False), flush=True)


if __name__ == '__main__':
    main()
