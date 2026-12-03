#!/usr/bin/env python3
"""Read existing cell00 receipts/DAG and pin the actually selected objects.

No Lean, leanchecker, Git, network, or build is run.  The only writes are
evidence/collector-audit.json.gz and evidence/collector-summary.json.
Usage on the prepared machine: python collect_validation.py [--root PATH]
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

DEFAULT_ROOT = Path('/workspace/p1a-g16-cell00-20261203')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
ROLES = {
    'ImbalancedChen.P2OriginalSaving16ArchiveData': 'FRESH_SOURCE_SPLIT',
    'ImbalancedChen.P2OriginalSaving16Cell00Numerics': 'FRESH_FINITE_CERTIFICATE',
    'ImbalancedChen.P2OriginalSaving16JensenFloor': 'RESTORE',
}
RESTORE_SHA = '3a8507f99833b276a12478f06b053061ecc4cdc49db7c56001affdf0047e7e66'


def fingerprint(path: Path) -> dict:
    before = path.stat()
    sha = hashlib.sha256()
    blob = hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
    with path.open('rb') as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b''):
            sha.update(chunk)
            blob.update(chunk)
    after = path.stat()
    if (before.st_ino, before.st_size, before.st_mtime_ns) != (
            after.st_ino, after.st_size, after.st_mtime_ns):
        raise RuntimeError(f'Artifact changed while reading: {path}')
    return {'path': str(path), 'realpath': str(path.resolve()),
            'bytes': after.st_size, 'sha256': sha.hexdigest(),
            'git_blob_sha': blob.hexdigest(), 'mtime_ns': after.st_mtime_ns}


def pin_errors(observed: dict, expected: dict) -> list[str]:
    return [f'{key}: expected {expected[key]}, observed {observed[key]}'
            for key in ('bytes', 'sha256', 'git_blob_sha')
            if key in expected and expected[key] != observed[key]]


def module_name(name: str) -> str:
    return name if name.startswith('ImbalancedChen.') else 'ImbalancedChen.' + name


def project(name: str) -> bool:
    return name.startswith(('ImbalancedChen.', '_private.ImbalancedChen.'))


def as_path(value: str, base: Path) -> Path:
    path = Path(value)
    return path if path.is_absolute() else base / path


def axiom_reports(text: str) -> list[dict]:
    reports = []
    for name, body in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S):
        axes = sorted({a.strip() for a in body.split(',') if a.strip()})
        reports.append({'declaration': name, 'axioms': axes,
                        'unexpected': sorted(set(axes) - ALLOWED_AXIOMS)})
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        reports.append({'declaration': name, 'axioms': [], 'unexpected': []})
    return reports


def read_attempts(root: Path) -> tuple[list[dict], list[dict]]:
    files = set(root.glob('NUMERIC_ATTEMPT*.json'))
    files.update((root / 'evidence').glob('NUMERIC_ATTEMPT*.json'))
    ordered = sorted(files, key=lambda p: (
        int(re.search(r'NUMERIC_ATTEMPT(\d+)', p.name).group(1)), str(p)))
    entries, pins = [], []
    for file_order, path in enumerate(ordered):
        data = json.loads(path.read_text())
        if not isinstance(data, list):
            raise ValueError(f'Expected an array of phase receipts: {path}')
        pins.append(fingerprint(path))
        for index, record in enumerate(data):
            if not isinstance(record, dict) or 'module' not in record:
                raise ValueError(f'Invalid phase receipt: {path}, index {index}')
            entries.append({**record, 'module': module_name(record['module']),
                            'receipt_file': str(path), 'receipt_index': index,
                            '_order': (file_order, index)})
    return entries, pins


def select_success(module: str, source: dict, entries: list[dict]) -> tuple[dict, list[str]]:
    relevant = [r for r in entries if r['module'] == module]
    normals = [r for r in relevant if r.get('phase') == 'normal']
    pair, errors = {}, []
    if not normals:
        return pair, ['NO_NORMAL_RECEIPT']
    # A later failed normal build may have touched the output.  Do not credit
    # an older pair merely because its source hash happens to be the same.
    normal = max(normals, key=lambda r: r['_order'])
    if normal.get('exit_code') != 0:
        errors.append('LATEST_NORMAL_ATTEMPT_NOT_SUCCESSFUL')
    if normal.get('source_sha256') != source['sha256']:
        errors.append('LATEST_NORMAL_SOURCE_MISMATCH')
    kernels = [r for r in relevant if r.get('phase') == 'kernel'
               and r.get('exit_code') == 0
               and r.get('source_sha256') == source['sha256']
               and r['_order'] > normal['_order']]
    if not kernels:
        errors.append('NO_SUCCESSFUL_KERNEL_AFTER_CURRENT_NORMAL')
    pair['normal'] = normal
    if kernels:
        pair['kernel'] = max(kernels, key=lambda r: r['_order'])
    return pair, errors


def inspect_fresh(module: str, root: Path, entries: list[dict],
                  selected: Path, obj: dict) -> dict:
    source_path = root / 'src' / (module.replace('.', '/') + '.lean')
    result = {'role': ROLES[module], 'status': 'UNRESOLVED', 'errors': []}
    errors = result['errors']
    if not source_path.is_file():
        errors.append('CURRENT_SOURCE_MISSING')
        return result
    source = fingerprint(source_path)
    result['source'] = source
    if ROLES[module] == 'RESTORE' and source['sha256'] != RESTORE_SHA:
        errors.append('RESTORE_SOURCE_DIFFERS_FROM_ACCEPTED_JENSENFLOOR')
    pair, receipt_errors = select_success(module, source, entries)
    errors.extend(receipt_errors)
    result['receipts'] = {}
    result['axiom_reports'] = []
    for phase, rec in pair.items():
        clean = {key: value for key, value in rec.items() if key != '_order'}
        result['receipts'][phase] = clean
        cwd = as_path(rec.get('cwd', str(root / 'src')), root)
        argv = rec.get('argv', [])
        if phase == 'normal':
            output = None
            if '-o' in argv and argv.index('-o') + 1 < len(argv):
                output = as_path(argv[argv.index('-o') + 1], cwd)
            if output is None or output.resolve() != selected.resolve():
                errors.append('NORMAL_OUTPUT_IS_NOT_SELECTED_OBJECT')
            inputs = [as_path(arg, cwd) for arg in argv if arg.endswith('.lean')]
            if source_path.resolve() not in [p.resolve() for p in inputs]:
                errors.append('NORMAL_COMMAND_SOURCE_MISMATCH')
        elif module not in argv:
            errors.append('KERNEL_COMMAND_MODULE_MISMATCH')
        recorded_object = rec.get('object')
        object_pin = recorded_object if isinstance(recorded_object, dict) else {}
        expected_sha = (object_pin.get('sha256') or rec.get('object_sha256')
                        or rec.get('olean_sha256'))
        expected_bytes = object_pin.get('bytes', rec.get('object_bytes'))
        if expected_sha and expected_sha != obj['sha256']:
            errors.append(f'{phase.upper()}_RECORDED_OBJECT_SHA_MISMATCH')
        if expected_bytes is not None and expected_bytes != obj['bytes']:
            errors.append(f'{phase.upper()}_RECORDED_OBJECT_BYTES_MISMATCH')
        clean['recorded_object_sha256'] = expected_sha
        clean['recorded_object_bytes'] = expected_bytes
        log_value = rec.get('log')
        if isinstance(log_value, dict):
            log_path = as_path(log_value['path'], root)
        elif isinstance(log_value, str):
            log_path = as_path(log_value, root)
        else:
            errors.append(f'{phase.upper()}_LOG_NOT_RECORDED')
            continue
        if not log_path.is_file():
            errors.append(f'{phase.upper()}_LOG_MISSING')
            continue
        clean['log_fingerprint'] = fingerprint(log_path)
        if isinstance(log_value, dict):
            errors.extend(f'{phase.upper()}_LOG_PIN_{e}'
                          for e in pin_errors(clean['log_fingerprint'], log_value))
        if phase == 'normal' and rec.get('exit_code') == 0:
            result['axiom_reports'] = axiom_reports(log_path.read_text(errors='replace'))
        if phase == 'kernel' and obj['mtime_ns'] > clean['log_fingerprint']['mtime_ns']:
            errors.append('OBJECT_NEWER_THAN_SUCCESSFUL_KERNEL_LOG')
    expected_object = root / 'lib' / (module.replace('.', '/') + '.olean')
    if selected.resolve() != expected_object.resolve() or expected_object.is_symlink():
        errors.append('EXPECTED_NEW_OUTPUT_IS_NOT_LOCAL_FRESH_OBJECT')
    result['object_hash_evidence'] = (
        'Current artifact hashed at collection. If recorded_object_sha256 is null, '
        'the runner did not record a historical object hash; the link uses the '
        'successful command output path, source hash, phase order and existing artifact.')
    if not errors:
        result['status'] = 'MATCHED_CURRENT_SOURCE_SUCCESSFUL_NORMAL_KERNEL_OUTPUT'
    return result


def inspect_donor(module: str, obj: dict, donor: dict) -> dict:
    entry = donor.get(module) or donor.get(module.removeprefix('ImbalancedChen.'))
    result = {'role': 'REUSE', 'status': 'UNRESOLVED', 'errors': []}
    errors = result['errors']
    if not isinstance(entry, dict):
        errors.append('MODULE_NOT_IN_PINNED_DONOR_SOURCE_CONTEXT')
        return result
    matches = []
    for item in entry.get('objects', []):
        pin = item.get('fingerprint', item)
        if pin.get('sha256') == obj['sha256'] and str(pin.get('path', '')).endswith('.olean'):
            matches.append(pin)
    result['matching_donor_objects'] = matches
    if not matches:
        errors.append('ACTUAL_OLEAN_SHA_NOT_IN_DONOR_OBJECT_PINS')
        return result
    pin = entry.get('source')
    result['donor_source_pin'] = pin
    if not isinstance(pin, dict) or not pin.get('sha256') or not pin.get('path'):
        errors.append('DONOR_SOURCE_PIN_INCOMPLETE')
        return result
    source_path = Path(pin['path'])
    if not source_path.is_file():
        errors.append('PINNED_DONOR_SOURCE_FILE_MISSING')
        return result
    source = fingerprint(source_path)
    result['source'] = source
    errors.extend('DONOR_SOURCE_PIN_' + e for e in pin_errors(source, pin))
    if not errors:
        result['status'] = 'MATCHED_DONOR_OLEAN_AND_SOURCE_BYTES'
    return result


def collect(root: Path) -> dict:
    context_path = root / 'CONTEXT.json'
    graph_path = root / 'evidence/declaration-dag.json'
    context = json.loads(context_path.read_text())
    graph = json.loads(graph_path.read_text())
    graph_pin = fingerprint(graph_path)
    donor_pin = context['donor_manifest']
    donor_path = Path(donor_pin['path'])
    donor_observed = fingerprint(donor_path)
    mismatch = pin_errors(donor_observed, donor_pin)
    if not donor_pin.get('sha256') or mismatch:
        raise ValueError(f'Pinned donor manifest mismatch: {mismatch}')
    donor = json.loads(donor_path.read_text())['source_context']
    entries, receipt_pins = read_attempts(root)
    roots = graph['roots']
    nodes = {node['name']: node for node in graph['nodes']}
    if not roots or len(roots) != len(set(roots)) or not set(roots) <= nodes.keys():
        raise ValueError('Missing or duplicate DAG roots')
    if len(nodes) != len(graph['nodes']) or len(nodes) != graph['project_node_count']:
        raise ValueError('Duplicate nodes or inconsistent DAG node count')

    def closure(starts: list[str]) -> tuple[list[str], list[str], list[str]]:
        todo, seen, external, missing = list(starts), set(), set(), set()
        while todo:
            name = todo.pop()
            if not project(name):
                external.add(name)
            elif name not in nodes:
                missing.add(name)
            elif name not in seen:
                seen.add(name)
                todo.extend(nodes[name]['type_edges'] + nodes[name]['value_edges'])
        return sorted(seen), sorted(external), sorted(missing)

    root_reports, used = [], set()
    for name in roots:
        node = nodes[name]
        tc, te, tm = closure(node['type_edges'])
        vc, ve, vm = closure(node['value_edges'])
        reachable = set(tc + vc + [name])
        used.update(reachable)
        root_reports.append({
            'root': name, 'type_reachable_project_constants': tc,
            'value_reachable_project_constants': vc,
            'type_reachable_external_constants': te,
            'value_reachable_external_constants': ve,
            'missing_project_constants': sorted(set(tm + vm)),
            'project_axiom_declarations': sorted(n for n in reachable if nodes[n]['kind'] == 'axiom'),
            'modules': sorted({nodes[n]['module'] for n in reachable}),
        })
    lean_paths = [as_path(path, root) for path in context['LEAN_PATH']]
    objects, all_axes = [], []
    for module in sorted({nodes[name]['module'] for name in used}):
        record = {'module': module, 'status': 'UNRESOLVED', 'errors': []}
        relative = Path(module.replace('.', '/') + '.olean')
        candidates = [base / relative for base in lean_paths if (base / relative).is_file()]
        record['present_search_path_objects'] = [str(p) for p in candidates]
        if not candidates:
            record['errors'].append('SELECTED_OLEAN_MISSING')
            objects.append(record)
            continue
        selected = candidates[0]
        obj = fingerprint(selected.resolve())
        record.update(selected_olean=str(selected), object=obj)
        if module in ROLES:
            record.update(inspect_fresh(module, root, entries, selected, obj))
            all_axes.extend({**a, 'log_module': module} for a in record.get('axiom_reports', []))
        else:
            record.update(inspect_donor(module, obj, donor))
        if obj['mtime_ns'] > graph_pin['mtime_ns']:
            record['errors'].append('SELECTED_OBJECT_NEWER_THAN_DAG')
            record['status'] = 'UNRESOLVED'
        objects.append(record)
    by_module = {record['module']: record for record in objects}
    for report in root_reports:
        matches = [a for a in all_axes if a['declaration'] == report['root']]
        report['axiom_reports'] = matches
        report['standard_axioms_checked'] = bool(matches) and all(not a['unexpected'] for a in matches)
        report['unresolved_modules'] = [m for m in report['modules'] if by_module[m]['status'] == 'UNRESOLVED']
        report['status'] = ('RECORDED_ROOT_CHECKS_MATCHED' if
                            report['standard_axioms_checked'] and
                            not report['unresolved_modules'] and
                            not report['missing_project_constants'] and
                            not report['project_axiom_declarations'] else 'PARTIAL')
    unexpected_axes = [a for a in all_axes if a['unexpected']]
    complete = all(r['status'] != 'PARTIAL' for r in root_reports) and not unexpected_axes
    return {
        'schema': 'original-g16-cell00-existing-artifact-audit-v1',
        'source_head': context.get('source_head'), 'root_directory': str(root),
        'status': 'RECORDED_CHECKS_MATCHED' if complete else 'PARTIAL',
        'context': context, 'context_fingerprint': fingerprint(context_path),
        'dag_fingerprint': graph_pin, 'donor_manifest_fingerprint': donor_observed,
        'receipt_file_fingerprints': receipt_pins, 'module_objects': objects,
        'roots': root_reports, 'project_declarations_used': len(used),
        'dag_nodes_outside_actual_roots': sorted(set(nodes) - used),
        'axiom_reports_from_selected_successful_normals': all_axes,
        'unexpected_axiom_reports': unexpected_axes,
        'unresolved_modules': [o['module'] for o in objects if o['status'] == 'UNRESOLVED'],
        'receipt_entries_total': len(entries),
        'failed_receipt_entries_not_accepted': sum(r.get('exit_code') != 0 for r in entries),
        'archive_binding_root_present': any(r.endswith('.original_fields_checked') for r in roots),
        'archive_binding_status': ('ROOT_PRESENT_REQUIRES_ITS_SUCCESSFUL_CHECKS' if
            any(r.endswith('.original_fields_checked') for r in roots) else 'OPEN_NOT_IN_ACCEPTED_ROOTS'),
        'formula_closures': 0, 'numerical_coverage_credit': 'NOT_ASSIGNED_BY_ENGINEERING_COLLECTOR',
        'fresh_whole_branch_build': False, 'compiler_or_git_commands_run_by_collector': [],
        'closure_semantics': 'Seed root type/value edges separately; at each descendant follow both type and value edges. External constants are recorded, not expanded.',
        'limits': [
            'Only modules actually reachable from the current DAG roots are inspected.',
            'No adjacent-source fallback is treated as a donor source/object match.',
            'Only successful selected normal logs supply axiom evidence; failed attempts are excluded.',
            'Toolchain identity is recorded from CONTEXT/receipts, not freshly executed or independently version-probed.',
            'The DAG schema contains declaration names and edges, not historical object hashes; current selected objects are hashed and must not be newer than the DAG.',
            'A literal-root result does not prove the omitted JSON/archive binding or the complete G16 endpoint.',
        ],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=DEFAULT_ROOT)
    args = parser.parse_args()
    root = args.root.resolve()
    report = collect(root)
    evidence = root / 'evidence'
    payload = (json.dumps(report, ensure_ascii=False, indent=2) + '\n').encode()
    output = evidence / 'collector-audit.json.gz'
    output.write_bytes(gzip.compress(payload, mtime=0))
    summary = {key: report[key] for key in (
        'schema', 'source_head', 'status', 'project_declarations_used',
        'unresolved_modules', 'unexpected_axiom_reports',
        'archive_binding_root_present', 'archive_binding_status',
        'formula_closures', 'numerical_coverage_credit')}
    summary['roots'] = [{key: value for key, value in r.items()
                         if 'reachable_' not in key and key != 'modules'}
                        for r in report['roots']]
    summary['module_counts_by_role'] = {
        role: sum(o.get('role') == role for o in report['module_objects'])
        for role in (*ROLES.values(), 'REUSE')}
    summary['audit_file'] = fingerprint(output)
    summary_path = evidence / 'collector-summary.json'
    summary_path.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'audit': str(output),
                      'summary': str(summary_path),
                      'unresolved_modules': report['unresolved_modules']}, ensure_ascii=False))
    return 0 if report['status'] == 'RECORDED_CHECKS_MATCHED' else 2


if __name__ == '__main__':
    try:
        raise SystemExit(main())
    except (OSError, ValueError, KeyError, RuntimeError) as error:
        print(f'Collector could not establish an audit: {error}', file=sys.stderr)
        raise SystemExit(2)
