#!/usr/bin/env python3
"""Resume only original F031/root08 Assembly296246 on the existing P4 cache.

Prepared on 2026-12-05. This script has not been executed on P4: its MCP
gateway returned HTTP 429. Preparation does not add accepted proof coverage.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys

FULL = Path('/workspace/scratch/s1-newfifth-source/evidence/fine-bank/full87-rate')
EVIDENCE = FULL.parent.parent
BASE = Path('/workspace/scratch/f031-accepted-cache-20261204.aTVa1a')
CHECKOUT = Path('/workspace/scratch/g16-line-a-local')
INPUT = EVIDENCE / 'f031-original-forest-recovered.Et1DhV'
LEAN = Path('/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean')
TARGET_PATH = 'RLRRLLRRL'
STEM = 'P2OriginalCompactForestRoot08BundledRLRRLLRRLIntegral'
PLAN_SHA = 'bb634a682d37723ffda1fe66aa45ea9bb878b235fdb67d31f057cf51e750434f'
UPPER = 766818465515865848242
SCRIPT_HASHES = {
    'prepare_f031_original_path.py': '7ada9018b43c5ce07ef40cf901dd3074e9bb8cac2342df555837769a1a018c24',
    'replay_f031_bundled_terminal.py': '921127a6c093881fd65fd6a85fe91e8ecdde9552f12c2a97afcf123a433c8c35',
    'validate_f031_original_path.py': '86880bad7e87be760db24a8277f1bbf5b25f79bc195363c3ab12d54b5060959a',
    'replay_rate.sh': '64a2cad0bb8f11eec98129c84483f596e617deb21fb57c568f1f15db9d72c024',
    'f031_accepted_ranges.py': '45b7bb85eb684ba313897afd10ff09a66f97dc0074d06c5e05d32a27479e0dd3',
}


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(Path(path).read_text())


def checked(*args):
    subprocess.run(list(map(str, args)), cwd=FULL, check=True)


def receipt(name):
    return FULL / 'logs' / (name + '.sha256')


def main():
    # Stop on a different baseline, source generator, or import environment.
    manifest = read(BASE / 'MANIFEST.json')
    pins = {'source_commit': '3a0b412c5a78d270207c5464e266c2a2c047460c',
            'mathlib_commit': 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1',
            'goldbach_commit': '09b97db5764ade1246bfb77206baa1b124760958'}
    for key, expected in pins.items():
        assert manifest[key] == expected, key
    for directory, key in [(CHECKOUT, 'source_commit'),
                           (CHECKOUT / '.lake/packages/mathlib', 'mathlib_commit'),
                           (CHECKOUT / '.lake/packages/goldbach', 'goldbach_commit')]:
        head = subprocess.check_output(['git', '-C', str(directory), 'rev-parse', 'HEAD'], text=True).strip()
        assert head == pins[key], (directory, head)
        assert not subprocess.check_output(['git', '-C', str(directory), 'status', '--porcelain'], text=True), directory
    version = subprocess.check_output([str(LEAN), '--version'], text=True).strip()
    assert version == manifest['lean_version'], version
    for path in manifest['base_import_search_paths']:
        assert Path(path).is_dir(), path
    os.environ['PATH'] = str(LEAN.parent) + os.pathsep + os.environ.get('PATH', '')
    os.environ['LEAN_PATH'] = os.pathsep.join(manifest['base_import_search_paths'])
    os.environ['F031_LEAN_THREADS'] = '1'
    for name, expected in SCRIPT_HASHES.items():
        assert digest(FULL / name) == expected, name

    plan_file = FULL / 'F031_ROOT08_BUNDLED_PLAN.json'
    assert digest(plan_file) == PLAN_SHA
    plan = read(plan_file)
    previous = read(EVIDENCE / 'F031_ROOT08_RLRRLLRLR_VALIDATION.json')
    assert previous['status'] == 'VERIFIED_ORIGINAL_SUBTREE_INTEGRAL'
    assert previous['accepted_unique_original_leaves_total'] == 250337
    assert previous['new_original_leaf_range_inclusive'] == [148073, 153846]
    for name in [plan['bundles'][248]['module'],
                 'P2OriginalCompactForestRoot08BundledRLRRLLRLRIntegral',
                 'P2OriginalCompactForestRoot08BundledRLRRLLRLRIntegralAudit']:
        checked('sha256sum', '--check', '--quiet', receipt(name))
    assert digest(FULL / 'ImbalancedChen/P2OriginalCompactQ80RootIntegral.lean') == '889b285f52e07e3bad20c146c08c1e2577ad58844954e0bc3fa8c2cc8d4fda15'
    for bundle in plan['bundles'][248:263]:
        assert digest(FULL / 'ImbalancedChen' / (bundle['module'] + '.lean')) == plan['source_sha256'][bundle['module']]
    assembly_name = 'P2OriginalCompactForestRoot08BundledAssembly296246'
    assert digest(FULL / 'ImbalancedChen' / (assembly_name + '.lean')) == '4607f7de2731ba48f7a27be45fdad24b51235f6192b8016c05009b2e065ccbd0'

    # The existing generator must derive the path from the frozen topology.
    # No inferred path or plan-only sum is accepted as an input crosscheck.
    checked(sys.executable, FULL / 'prepare_f031_original_path.py', 8, 296246, INPUT)
    cross = read(EVIDENCE / 'F031_ROOT08_RLRRLLRRL_INPUT_CROSSCHECK.json')
    assert cross['path'] == TARGET_PATH and cross['assembly_index'] == 296246
    assert cross['leaf_range_inclusive'] == [153847, 162947]
    assert cross['leaf_count'] == 9101 and cross['upper'] == UPPER
    assert cross['dependencies'] == [b['module'] for b in plan['bundles'][248:263]]
    assert len(cross['subtree_indices']) == 90
    assert sum(b['leaf_count'] for b in plan['bundles'][249:263]) == 8828
    assert plan['bundles'][249]['first_leaf'] == 154231
    assert plan['bundles'][262]['last_leaf'] == 163058
    assert 384 + 8828 - 111 == 9101

    # Reuse the checked incremental object archiver, changing only this scope.
    old_archiver = BASE / 'archive-root08-rlrrllrlr.py'
    assert digest(old_archiver) == '44da8f4e793d19938d427d3ce06058de37b7941987a6bef6ae500493e634a5bd'
    source = old_archiver.read_text()
    changes = [
        ('250337', '259438'), ('244563', '250337'), ('5774', '9101'),
        ('239<=first<=last<=248', '249<=first<=last<=262'),
        ("path=='RLRRLLRLR'", "path=='RLRRLLRRL'"),
        ('[148073,153846]', '[153847,162947]'),
        ('293792557962022771739', str(UPPER)),
        ("'F031_ROOT08_RLRRLLRLL_VALIDATION.json'", "'F031_ROOT08_RLRRLLRLR_VALIDATION.json'"),
    ]
    for before, after in changes:
        assert before in source, before
        source = source.replace(before, after)
    archiver = BASE / 'archive-root08-rlrrllrrl.py'
    if archiver.exists():
        assert archiver.read_text() == source, 'Existing bounded archiver differs'
    else:
        archiver.write_text(source)

    target_names = [b['module'] for b in plan['bundles'][249:263]] + [assembly_name, STEM, STEM + 'Audit']
    already_accepted = {name for name in target_names if receipt(name).is_file()}

    def replay(name):
        checked('bash', FULL / 'replay_rate.sh', name)

    print('SCOPE root08 Assembly296246; numeric workers=2; new numeric IDs limited to 249..262', flush=True)
    for first in range(249, 263, 2):
        last = first + 1
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(replay, [b['module'] for b in plan['bundles'][first:last + 1]]))
        if last < 262:
            checked(sys.executable, archiver, first, last, TARGET_PATH)
        print(f'PAIR {first}-{last} VERIFIED', flush=True)
    assert all(receipt(name).is_file() for name in cross['dependencies'])
    checked(sys.executable, FULL / 'replay_f031_bundled_terminal.py', 8, '--paths', TARGET_PATH)
    checked(sys.executable, archiver, 261, 262, TARGET_PATH)
    result = read(EVIDENCE / 'F031_ROOT08_RLRRLLRRL_VALIDATION.json')
    assert result['status'] == 'VERIFIED_ORIGINAL_SUBTREE_INTEGRAL'
    assert result['new_original_leaf_range_inclusive'] == [153847, 162947]
    assert result['new_accepted_unique_original_leaves'] == 9101
    assert result['prior_accepted_unique_original_leaves'] == 250337
    assert result['accepted_unique_original_leaves_total'] == 259438
    assert result['q80_upper_sum_numerator'] == UPPER
    assert len(result['checked_subtree_dependency_paths']) == 90
    assert len(result['independent_direct_dependency_edges']) == 97
    assert len(result['complete_original_root_ids']) == 19
    assert set(result['terminal_axioms']) == {'Classical.choice', 'Quot.sound', 'propext'}
    assert not result['f031_closed'] and not result['f032_s1_closed']
    assert set(result['verified_modules']) == set(target_names + [plan['bundles'][248]['module']])
    print(json.dumps({'status': result['status'], 'path': TARGET_PATH,
                      'new_final_receipts': [name for name in target_names if name not in already_accepted],
                      'integral_unique_leaves_total': 259438, 'exact_upper': str(UPPER),
                      'new_formula_closures': 0,
                      'archive_boundary': 'Actual objects archived locally; compatible restore and durable Release upload are separate gates.'}, indent=2), flush=True)


if __name__ == '__main__':
    main()
