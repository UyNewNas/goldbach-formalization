"""Compare actual used-object source fingerprints with the pinned repository trees."""
from pathlib import Path
import collections
import gzip
import hashlib
import json

BASE = Path(__file__).resolve().parent
PUB = BASE/'publication' if (BASE/'publication').is_dir() else BASE

def main():
    validation = json.loads(gzip.decompress((PUB/'validation-full.json.gz').read_bytes()))
    if (PUB/'source-locks-used.json').exists():
        locks = json.loads((PUB/'source-locks-used.json').read_text())
        locked_main = {x['main_path']:x['main_blob'] for x in locks['modules'] if x['main_blob']}
        locked_overlay = {x['verification_path']:x['verification_blob']
                          for x in locks['modules'] if x['verification_blob']}
    else:
        locks = json.loads((BASE/'source-locks.json').read_text())
        locked_main = {x['path']: x['sha'] for x in locks['main']}
        locked_main.update({x['path']: x['sha'] for x in json.loads((BASE/'data-source-locks.json').read_text())})
        locked_overlay = {x['path']: x['sha'] for x in locks['overlay']}
    recovered = {x['module']: x for x in json.loads((PUB/'recovered-source-identities.json').read_text())}
    bound = []
    used_locks = []
    for obj in validation['module_objects']:
        mod = obj['module']
        rel = mod.replace('.', '/')+'.lean'
        overlay = 'verification/p1a-line-a-20261130/sources/'+rel
        actual = obj.get('source_git_blob_sha')
        extra = recovered.get(mod)
        status = ''
        if not actual and extra:
            actual = extra['git_blob_sha']
            if not extra['adjacent_to_actual_object']:
                status = 'CURRENT_SOURCE_FOUND_OBJECT_BINDING_UNRESOLVED'
        if not status:
            if mod in ['ImbalancedChen.P2StageOneUpperBudget', 'ImbalancedChen.P4AStageOneRetainedEighthDensity']:
                status = 'FRESH_NEW_SOURCE'
            elif actual and actual == locked_main.get(rel):
                status = 'CURRENT_MAIN_SOURCE_MATCH'
            elif actual and actual == locked_overlay.get(overlay):
                status = 'PINNED_VERIFICATION_SOURCE_MATCH'
            elif not actual:
                status = 'SOURCE_UNAVAILABLE'
            elif rel not in locked_main and overlay not in locked_overlay:
                status = 'GENERATED_SOURCE_NOT_IN_PINNED_TREES'
            else:
                status = 'CACHE_SOURCE_DIFFERS_FROM_PINNED_TREES'
        bound.append({**obj, 'recovered_source': extra, 'binding_status': status,
                      'source_git_blob_sha_used_for_comparison': actual,
                      'current_main_blob': locked_main.get(rel),
                      'current_verification_blob': locked_overlay.get(overlay)})
        used_locks.append({'module': mod, 'main_path': rel, 'main_blob': locked_main.get(rel),
                           'verification_path': overlay, 'verification_blob': locked_overlay.get(overlay)})
    by_module = {x['module']: x for x in bound}
    good = {'FRESH_NEW_SOURCE', 'CURRENT_MAIN_SOURCE_MATCH', 'PINNED_VERIFICATION_SOURCE_MATCH'}
    roots = []
    for r in validation['root_dependency_summaries']:
        bad = [m for m in r['modules'] if by_module[m]['binding_status'] not in good]
        roots.append({'root': r['root'], 'project_module_count': len(r['modules']),
                      'type_reachable_project_constants': len(r['type_reachable_project_constants']),
                      'value_reachable_project_constants': len(r['value_reachable_project_constants']),
                      'source_correspondence': 'MATCHED_PINNED_SOURCES' if not bad else 'PARTIAL_NOT_CURRENT_SOURCE_CLOSED',
                      'unreconciled_modules': bad,
                      'g19_named_modules': r['g19_named_modules'],
                      'g19_numeric_or_aggregate_candidates': r['numeric_or_aggregate_candidates']})
    result = {'source_baseline': locks['commit'], 'project_module_count': len(bound),
              'counts': dict(collections.Counter(x['binding_status'] for x in bound)),
              'roots': roots, 'modules': bound,
              'status': 'PARTIAL_FOR_FULL_TAGGED_CONSUMER',
              'limit': 'Source-byte correspondence and actual object hashes are recorded. A matching adjacent source is not a claim that every reused module was rebuilt in this session.'}
    data = (json.dumps(result, ensure_ascii=False, indent=2)+'\n').encode()
    (PUB/'source-binding.json').write_bytes(data)
    (PUB/'source-binding.json.gz').write_bytes(gzip.compress(data, mtime=0))
    (PUB/'source-locks-used.json').write_text(json.dumps({'commit': locks['commit'], 'modules': used_locks},indent=2)+'\n')
    summary = {k:v for k,v in result.items() if k != 'modules'}
    (PUB/'source-binding-summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n')
    if (BASE/'dependency-review/cache').is_dir():
        variants = {p.name:p.read_bytes().decode('utf-8')
                    for p in sorted((BASE/'dependency-review/cache').glob('*.lean'))}
        (PUB/'cache-source-variants.json.gz').write_bytes(gzip.compress(json.dumps(variants,ensure_ascii=False).encode(),mtime=0))
    print(json.dumps({'counts':result['counts'],'roots':[{'root':r['root'],'modules':r['project_module_count'],
        'source_correspondence':r['source_correspondence'],'unreconciled_count':len(r['unreconciled_modules'])}
        for r in roots]},ensure_ascii=False,indent=2))

if __name__ == '__main__':
    main()
