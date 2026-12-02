import csv
import hashlib
import json
import re
from collections import Counter
from pathlib import Path


def read_environment(mode):
    data = json.loads((Path(mode) / 'declarations.json').read_text())
    return {item['name']: item for item in data}


def read_builds(mode):
    with (Path(mode) / 'compilation.tsv').open() as stream:
        rows = list(csv.DictReader(stream, delimiter='\t'))
    return {row['module']: row for row in rows}


def fingerprint(value):
    return hashlib.sha256(value.encode()).hexdigest()


old = read_environment('old')
assert len(old) == 40
assert all(row['status'] == 'FOUND' and row['expected_module'] == row['loaded_module']
           for row in old.values())
old_objects = {row['module']: row['sha256']
               for row in json.loads(Path('expected_objects.json').read_text())}
out = {}
for scope in ('current', 'cached'):
    test = read_environment(scope)
    builds = read_builds(scope)
    summary = {}
    for name, loaded in old.items():
        mod = loaded['expected_module']
        short = mod.rsplit('.', 1)[1]
        if short not in builds:
            continue
        build = builds[short]
        item = summary.setdefault(mod, {
            'build': build,
            'old_object_sha256': old_objects[mod],
            'object_identical': build['sha256_olean'] == old_objects[mod],
            'declarations': []})
        candidate = test[name]
        compared = {'name': name}
        if build['exit_code'] != '0':
            compared['result'] = 'NO_FRESH_OBJECT'
        elif candidate['status'] != 'FOUND' or candidate['loaded_module'] != mod:
            compared['result'] = 'DECLARATION_ABSENT_OR_MOVED'
        else:
            pair = {}
            for key in ('type', 'value'):
                matching = loaded[key] == candidate[key]
                pair[key] = {'identical': matching,
                             'old_sha256': fingerprint(loaded[key]),
                             'fresh_sha256': fingerprint(candidate[key])}
                if not matching:
                    offset = next((i for i, (a,b) in
                                  enumerate(zip(loaded[key],candidate[key])) if a != b),
                                  min(len(loaded[key]),len(candidate[key])))
                    window = slice(max(0, offset - 90), offset + 120)
                    pair[key]['old_at_first_difference'] = loaded[key][window]
                    pair[key]['fresh_at_first_difference'] = candidate[key][window]
            if pair['type']['identical'] and pair['value']['identical']:
                compared['result'] = 'TYPE_AND_VALUE_IDENTICAL'
            elif pair['type']['identical']:
                compared['result'] = 'TYPE_IDENTICAL_VALUE_DIFFERS'
            else:
                compared['result'] = 'TYPE_DIFFERS'
            compared.update(pair)
            for key in ('type_constants','value_constants'):
                lhs, rhs = set(loaded[key]), set(candidate[key])
                if lhs != rhs:
                    compared[key] = {'old_only': sorted(lhs-rhs), 'fresh_only': sorted(rhs-lhs)}
        item['declarations'].append(compared)
    statistics = Counter(entry['result'] for module in summary.values()
                         for entry in module['declarations'])
    out[scope] = {'statistics': statistics, 'modules': summary}
    for module, item in summary.items():
        print(scope, module, item['build']['exit_code'], item['object_identical'],
              dict(Counter(d['result'] for d in item['declarations'])))
        for d in item['declarations']:
            if d['result'] not in ('NO_FRESH_OBJECT', 'TYPE_AND_VALUE_IDENTICAL'):
                print('DIFFERENCE', d['name'], d['result'])
                for key in ('type','value'):
                    if key in d and not d[key]['identical']:
                        print(' OLD', re.sub(r'\s+', ' ', d[key]['old_at_first_difference']))
                        print(' NEW', re.sub(r'\s+', ' ', d[key]['fresh_at_first_difference']))
    print(scope, dict(statistics))
Path('reachable_declaration_comparison.json').write_text(json.dumps(out, indent=2) + '\n')
