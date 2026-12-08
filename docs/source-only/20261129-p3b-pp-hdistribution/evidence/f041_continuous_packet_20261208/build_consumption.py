"""Build reviewable value paths from the actual checked original F041 application."""
from collections import deque
import hashlib
import json
from pathlib import Path
import sys

w = Path(sys.argv[1]).resolve()
closure = json.loads((w / 'src/continuous-packet-closure.json').read_text())
edges = json.loads((w / 'src/continuous-packet-project-edges.json').read_text())
by_name = {e['declaration']: e for e in edges}
root = closure['root']
required_short = [
    'principal_dilation_removal', 'principal_multiplier_bound',
    'character_infinity_removal', 'marked_native_mass_eq',
    'native_energy_le_of_channel_rows', 'channel_coefficient_removal',
    'native_packet_pointwise', 'continuous_packet_pointwise',
    'regularPacket_memLp_of_sieve', 'continuous_sum_integral',
    'regularPacket_integral_combine',
    'regularPacket_of_discrete_and_pointwise_continuous',
    'regularPacket_of_discrete',
]
required = []
for short in required_short:
    matches = [n for n in by_name if n.endswith('.' + short)]
    assert len(matches) == 1, (short, matches)
    required.append(matches[0])
required += closure['accepted_suppliers_consumed']
seen = {root}
parent = {}
queue = deque([root])
while queue:
    n = queue.popleft()
    for v in by_name.get(n, {}).get('value', []):
        if v not in seen:
            seen.add(v)
            parent[v] = n
            queue.append(v)
paths = {}
for n in required:
    assert n in seen, 'Missing actual value path: ' + n
    path = [n]
    while path[-1] != root:
        path.append(parent[path[-1]])
    paths[n] = path[::-1]
direct = []
for line in (w / 'logs/audit-continuous-packet.log').read_text().splitlines():
    if line.startswith('{'):
        item = json.loads(line)
        if 'root' in item and 'direct_value' in item:
            direct.append(item)
report = {
    'root': root, 'all_required_roots_consumed': True,
    'actual_value_paths': paths,
    'direct_roots': direct,
    'transitive_type_and_value_closure': closure,
    'new_production_modules': 3,
    'new_private_acceptance_modules': 1,
    'closed_manuscript_component': 'S03 original continuous regularPacket',
    'original_eight_field_contract_unchanged': True,
    'remaining_original_packet_input': 'same Maass+holomorphic discrete packet bound',
    'new_external_hypotheses': [],
    'full_F041_F043_hUpper_S1_closures_added': 0,
    'numerical_coverage_added': 0,
}
(w / 'ROOT_CONSUMPTION.json').write_text(json.dumps(report, indent=2) + '\n')
metadata = json.loads((w / 'reuse-source-metadata.json').read_text())
objects = []
for entry in metadata:
    path = w / 'lib' / (entry['module'].replace('.', '/') + '.olean')
    assert path.is_file(), str(path)
    objects.append({'module': entry['module'], 'path': str(path),
                    'resolved': str(path.resolve()),
                    'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                    'rebuilt': False})
bindings = {
    'base_commit': '204210cad5f256f7e8d53716c1608901e85a700b',
    'direct_project_import_sources': metadata,
    'parent_cache': '/workspace/b-f041-trace-convergence-20261208-r1',
    'parent_archive': 'f041-trace-convergence-20261208.zip',
    'parent_archive_sha256': 'e715871932fc436c21402e8beb737de752aef8c63e4c920a92c221efb732c18c',
    'unchanged_imports_rebuilt': False,
    'source_binding_scope': 'Exact pinned direct-import source bytes and actual imported object hashes; accepted transitive cache reused.',
    'actual_import_objects': objects,
}
(w / 'REUSE_SOURCE_BINDINGS.json').write_text(json.dumps(bindings, indent=2) + '\n')
print(json.dumps({'all_required_roots_consumed': True, 'value_paths': len(paths),
                  'direct_root_records': len(direct), 'reuse_bindings': len(metadata)}))
