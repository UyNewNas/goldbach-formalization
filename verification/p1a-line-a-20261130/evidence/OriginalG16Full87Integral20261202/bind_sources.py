#!/usr/bin/env python3
"""Bind the G16 collector's actual sources to pinned paths or checked fresh bytes.

Local-only: no compiler, Git command, network request, or source mutation.
Exit 0 means complete correspondence (possibly pending publication of fresh
sources); exit 2 means reports were written with PARTIAL correspondence.
Invalid evidence or a fresh-source byte mismatch aborts before any report write.
Neither successful binding nor publication is a mathematical closure claim.
"""
from pathlib import Path
from collections import Counter
import argparse
import gzip
import hashlib
import json
import re
import sys


BASE = Path(__file__).resolve().parent
BASELINE = 'ffa1886656a1bd9f47dde64fdddccabf60fbe898'
OVERLAY = 'verification/p1a-line-a-20261130/sources/'
EXPECTED_KINDS = {
    'RESTORE_MISSING_ACCEPTED_OBJECT': 16,
    'ORIGINAL_SOURCE_BINDING_FIRST_ACCEPTANCE': 1,
    'NEW_EXACT_ORIGINAL_INTEGRAL_BRIDGE': 1,
}
EXPECTED_ROOTS = {
    'ImbalancedChen.P2OriginalSaving16Full87Integral.original_cell_integral_eq_full87',
    'ImbalancedChen.P2OriginalSaving16Full87Integral.original_region_integral_eq_full87_sum',
}
MAIN_MATCH = 'CURRENT_MAIN_SOURCE_MATCH'
OVERLAY_MATCH = 'PINNED_VERIFICATION_SOURCE_MATCH'
FRESH_MATCH = 'FRESH_SOURCE_BYTES_CHECKED_PUBLICATION_REQUIRED'
GOOD = {MAIN_MATCH, OVERLAY_MATCH, FRESH_MATCH}
FP_KEYS = ('bytes', 'sha256', 'git_blob_sha')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fingerprint(data):
    return {
        'bytes': len(data),
        'sha256': hashlib.sha256(data).hexdigest(),
        'git_blob_sha': hashlib.sha1(
            b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest(),
    }


def checked_fingerprint(value, label):
    require(isinstance(value, dict), f'{label}: missing fingerprint')
    require(isinstance(value.get('bytes'), int) and value['bytes'] >= 0,
            f'{label}: invalid byte count')
    for key, length in [('sha256', 64), ('git_blob_sha', 40)]:
        require(isinstance(value.get(key), str) and
                re.fullmatch('[0-9a-f]{' + str(length) + '}', value[key]),
                f'{label}: invalid {key}')
    return {key: value[key] for key in FP_KEYS}


def module_path(module):
    require(isinstance(module, str) and module, 'missing module name')
    parts = module.split('.')
    require(all(part and '/' not in part and '\\' not in part and
                not any(c.isspace() for c in part) for part in parts),
            f'unsafe module name: {module!r}')
    return '/'.join(parts) + '.lean'


def indexed(rows, label):
    require(isinstance(rows, list), f'{label}: expected list')
    result = {}
    for row in rows:
        require(isinstance(row, dict), f'{label}: invalid row')
        module = row.get('module')
        module_path(module)
        require(module not in result, f'{label}: duplicate {module}')
        result[module] = row
    return result


def load_json(path):
    raw = path.read_bytes()
    payload = gzip.decompress(raw) if path.suffix == '.gz' else raw
    return json.loads(payload), {'path': str(path), **fingerprint(raw)}


def lock_map(rows, label):
    require(isinstance(rows, list), f'{label}: expected list')
    result = {}
    for row in rows:
        path, sha = row.get('path'), row.get('sha')
        require(isinstance(path, str) and not path.startswith('/') and
                '..' not in path.split('/') and path.endswith('.lean'),
                f'{label}: invalid repository path {path!r}')
        require(isinstance(sha, str) and re.fullmatch('[0-9a-f]{40}', sha),
                f'{label}: invalid blob for {path}')
        require(path not in result or result[path] == sha,
                f'{label}: conflicting blobs for {path}')
        result[path] = sha
    return result


def correspondence(rows):
    if any(row['binding_status'] not in GOOD for row in rows):
        return 'PARTIAL_NOT_SOURCE_CLOSED'
    if any(row['binding_status'] == FRESH_MATCH for row in rows):
        return 'MATCHED_PINNED_AND_CHECKED_FRESH_SOURCES_PENDING_PUBLICATION'
    return 'MATCHED_PINNED_SOURCES'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--evidence', type=Path, default=BASE / 'evidence')
    parser.add_argument('--locks', type=Path,
                        default=BASE.parent / 's1-main-a/source-locks.json')
    parser.add_argument('--data-locks', type=Path,
                        default=BASE.parent / 's1-main-a/data-source-locks.json')
    parser.add_argument('--output', type=Path,
                        help='Defaults to the evidence directory.')
    args = parser.parse_args()
    evidence = args.evidence.resolve()
    output = (args.output or evidence).resolve()
    validation_path = evidence / 'validation-full.json.gz'
    if not validation_path.is_file():
        validation_path = evidence / 'validation-full.json'
    validation, validation_pin = load_json(validation_path)
    locks, locks_pin = load_json(args.locks.resolve())
    data_locks, data_pin = load_json(args.data_locks.resolve())
    require(validation['schema'] == 'original-g16-full87-integral-identity-v1',
            'unexpected collector schema')
    require(validation['source_baseline'] == BASELINE and
            validation['context']['source_head'] == BASELINE,
            'collector baseline differs from the actual reviewed HEAD')
    require(validation['declaration_audit']['exit_code'] == 0,
            'declaration DAG audit did not succeed')
    manifest = indexed(validation['build_manifest'], 'build manifest')
    accepted = indexed(validation['accepted_modules'], 'accepted modules')
    objects = indexed(validation['module_objects'], 'module objects')
    require(set(manifest) == set(accepted) and len(accepted) == 18,
            'expected the same 18 fresh targets in manifest and receipts')
    require(dict(Counter(row['kind'] for row in manifest.values())) == EXPECTED_KINDS,
            'unexpected restoration/binding/bridge target counts')
    main_locks = lock_map(locks['main'], 'main locks')
    for path, sha in lock_map(data_locks, 'data locks').items():
        require(path not in main_locks or main_locks[path] == sha,
                f'data/main lock conflict: {path}')
        main_locks[path] = sha
    overlay_locks = lock_map(locks['overlay'], 'overlay locks')

    fresh_checks = {}
    for module, rec in sorted(accepted.items()):
        entry = manifest[module]
        require(rec['kind'] == entry['kind'] and rec['source'] == entry['source'],
                f'{module}: accepted source differs from build manifest')
        require(rec['source_baseline'] == BASELINE,
                f'{module}: incorrect receipt baseline')
        require(all(rec[phase]['exit_code'] == 0 for phase in ('normal', 'kernel')),
                f'{module}: normal or independent kernel check failed')
        rel = module_path(module)
        local_source = evidence / 'src' / rel
        require(str(rec['source']['path']).endswith('/src/' + rel),
                f'{module}: receipt source is not the canonical module path')
        require(local_source.is_file(), f'{module}: extracted fresh source absent')
        require(local_source.resolve().is_relative_to((evidence / 'src').resolve()),
                f'{module}: extracted fresh source escapes evidence/src')
        expected = checked_fingerprint(rec['source'], module + ' fresh source')
        actual = fingerprint(local_source.read_bytes())
        require(actual == expected, f'{module}: extracted fresh source bytes mismatch')
        checked_fingerprint(rec['object'], module + ' fresh object')
        if module in objects:
            obj = objects[module]
            require(obj['source_binding_basis'] == 'FRESH_NORMAL_AND_KERNEL_RECEIPT',
                    f'{module}: fresh object lacks fresh source binding basis')
            require(checked_fingerprint(obj['source'], module) == expected,
                    f'{module}: actual DAG object has different source')
            require(checked_fingerprint(obj['object'], module) ==
                    checked_fingerprint(rec['object'], module),
                    f'{module}: actual DAG object differs from accepted object')
        fresh_checks[module] = {
            'module': module, 'kind': rec['kind'], 'evidence_path': 'src/' + rel,
            'local_source': str(local_source), 'recorded_source': rec['source'],
            'checked_bytes': actual, 'normal_exit_code': rec['normal']['exit_code'],
            'kernel_exit_code': rec['kernel']['exit_code'],
            'in_declaration_closure': module in objects,
        }

    # Resolve only the module's exact repository paths. Never guess by basename
    # or borrow a blob from another path to conceal a reused-source mismatch.
    def bind(module, obj):
        rel = module_path(module)
        overlay = OVERLAY + rel
        source = obj.get('source')
        actual = None if source is None else checked_fingerprint(source, module)['git_blob_sha']
        fresh = module in accepted
        pending = False
        if actual is not None and actual == main_locks.get(rel):
            status, path = MAIN_MATCH, rel
        elif actual is not None and actual == overlay_locks.get(overlay):
            status, path = OVERLAY_MATCH, overlay
        elif fresh:
            require(actual == fresh_checks[module]['checked_bytes']['git_blob_sha'],
                    f'{module}: fresh publication source mismatch')
            status, path, pending = FRESH_MATCH, overlay, True
        elif actual is None:
            status, path = 'SOURCE_UNAVAILABLE', None
        elif rel not in main_locks and overlay not in overlay_locks:
            status, path = 'REUSED_SOURCE_NOT_IN_PINNED_PATHS', None
        else:
            status, path = 'REUSED_SOURCE_DIFFERS_FROM_PINNED_PATHS', None
        return {
            **obj, 'fresh': fresh, 'binding_status': status,
            'source_git_blob_sha_used_for_comparison': actual,
            'current_main_path': rel, 'current_main_blob': main_locks.get(rel),
            'current_verification_path': overlay,
            'current_verification_blob': overlay_locks.get(overlay),
            'repository_source': None if path is None else {
                'path': path, 'git_blob_sha': actual,
                'commit': None if pending else BASELINE,
                'publication_required': pending,
                'replaces_baseline_blob': overlay_locks.get(overlay) if pending else None,
            },
            'fresh_source_check': fresh_checks.get(module),
        }

    bound = []
    for module, obj in sorted(objects.items()):
        checked_fingerprint(obj['object'], module + ' used object')
        require((obj['source_binding_basis'] == 'FRESH_NORMAL_AND_KERNEL_RECEIPT') ==
                (module in accepted), f'{module}: inconsistent fresh membership')
        bound.append(bind(module, obj))
    by_module = {row['module']: row for row in bound}
    fresh_bindings = []
    for module, rec in sorted(accepted.items()):
        fresh_bindings.append(by_module.get(module) or bind(module, {
            'module': module, 'source': rec['source'], 'object': rec['object'],
            'source_binding_basis': 'FRESH_NORMAL_AND_KERNEL_RECEIPT',
            'outside_declaration_closure': True,
        }))
    all_bindings = {row['module']: row for row in bound + fresh_bindings}
    root_rows = validation['root_dependency_summaries']
    require(len(root_rows) == 2 and {r['root'] for r in root_rows} == EXPECTED_ROOTS,
            'unexpected integral roots')
    roots = []
    root_union = set()
    for root in root_rows:
        modules = root['modules']
        require(len(modules) == len(set(modules)) and set(modules) <= set(by_module),
                f"{root['root']}: duplicate or unrecorded dependency module")
        root_union.update(modules)
        selected = [by_module[m] for m in modules]
        bad = [row for row in selected if row['binding_status'] not in GOOD]
        pending = [row for row in selected if row['binding_status'] == FRESH_MATCH]
        roots.append({
            'root': root['root'], 'project_module_count': len(modules),
            'type_reachable_project_constants': len(root['type_reachable_project_constants']),
            'value_reachable_project_constants': len(root['value_reachable_project_constants']),
            'modules': modules, 'source_correspondence': correspondence(selected),
            'unreconciled_modules': [row['module'] for row in bad],
            'unreconciled_details': [{k: row[k] for k in (
                'module', 'binding_status', 'source_git_blob_sha_used_for_comparison',
                'current_main_blob', 'current_verification_blob')} for row in bad],
            'fresh_publication_modules': [row['module'] for row in pending],
            'g19_named_modules': root['g19_named_modules'],
            'numeric_archive_modules': root['numeric_archive_modules'],
        })
    require(root_union == set(by_module), 'module inventory is not the union of the two roots')

    publications = [
        {'module': row['module'], **row['repository_source'],
         'evidence_path': row['fresh_source_check']['evidence_path'],
         'source_sha256': row['source']['sha256'], 'source_bytes': row['source']['bytes']}
        for row in fresh_bindings if row['binding_status'] == FRESH_MATCH
    ]
    status = correspondence(bound)
    limit = (
        'Exact recorded source blobs are compared at the module-specific main/overlay paths. '
        'All 18 fresh sources are byte-checked against manifest and successful normal/kernel receipts. '
        'Unmatched reused sources remain PARTIAL. Fresh publication mappings are proposed paths, '
        'not assertions that these blobs already exist on the baseline branch. '
        'No new compilation, whole-branch rebuild, or mathematical/formula closure is claimed.'
    )
    result = {
        'schema': 'original-g16-source-binding-v1', 'source_baseline': BASELINE,
        'source_lock_input_commit': locks['commit'],
        'lock_carry_forward_basis':
            'Task-confirmed locked paths unchanged between the input lock commit and source_baseline.',
        'input_fingerprints': {'validation': validation_pin, 'source_locks': locks_pin,
                               'data_source_locks': data_pin},
        'project_module_count': len(bound),
        'project_declaration_count': validation['project_declaration_count'],
        'fresh_module_count': len(accepted), 'fresh_kinds': EXPECTED_KINDS,
        'fresh_sources_checked': len(fresh_checks),
        'fresh_modules_outside_root_closure': sorted(set(accepted) - set(objects)),
        'counts': dict(sorted(Counter(row['binding_status'] for row in bound).items())),
        'all_fresh_counts': dict(sorted(Counter(row['binding_status'] for row in fresh_bindings).items())),
        'roots': roots, 'modules': bound, 'fresh_modules': fresh_bindings,
        'publication_sources': publications, 'status': status,
        'publication_required': bool(publications),
        'fresh_whole_branch_build': False,
        'new_compilations_by_this_script': 0, 'new_formula_closures_by_this_script': 0,
        'limit': limit,
    }
    used_locks = {
        'commit': BASELINE, 'source_lock_input_commit': locks['commit'],
        'lock_carry_forward_basis': result['lock_carry_forward_basis'],
        'modules': [{
            'module': module, 'in_declaration_closure': module in objects,
            'main_path': row['current_main_path'], 'main_blob': row['current_main_blob'],
            'verification_path': row['current_verification_path'],
            'verification_blob': row['current_verification_blob'],
            'source_blob_used': row['source_git_blob_sha_used_for_comparison'],
            'binding_status': row['binding_status'],
            'resolved_source': row['repository_source'],
        } for module, row in sorted(all_bindings.items())],
    }
    summary = {k: v for k, v in result.items() if k not in ('modules', 'fresh_modules')}
    encode = lambda obj: (json.dumps(obj, ensure_ascii=False, indent=2) + '\n').encode('utf-8')
    full = encode(result)
    outputs = {
        'source-binding.json': full,
        'source-binding.json.gz': gzip.compress(full, mtime=0),
        'source-binding-summary.json': encode(summary),
        'source-locks-used.json': encode(used_locks),
    }
    output.mkdir(parents=True, exist_ok=True)
    for name, data in outputs.items():
        temporary = output / (name + '.tmp')
        temporary.write_bytes(data)
        temporary.replace(output / name)
    print(json.dumps({
        'source_baseline': BASELINE, 'status': status, 'counts': result['counts'],
        'fresh_sources_checked': len(fresh_checks), 'publication_sources': len(publications),
        'roots': [{k: r[k] for k in ('root', 'project_module_count', 'source_correspondence',
                                    'unreconciled_modules', 'fresh_publication_modules')} for r in roots],
        'outputs': {name: {'path': str(output / name), **fingerprint(data)}
                    for name, data in outputs.items()},
    }, ensure_ascii=False, indent=2))
    return 2 if status == 'PARTIAL_NOT_SOURCE_CLOSED' else 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, TypeError) as exc:
        print(f'Source binding aborted: {exc}', file=sys.stderr)
        sys.exit(1)
