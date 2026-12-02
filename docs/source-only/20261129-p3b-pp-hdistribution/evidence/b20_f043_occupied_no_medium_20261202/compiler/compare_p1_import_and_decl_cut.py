from pathlib import Path
import json,re
p=Path('p1_provisional_source_cut.json')
paths=json.loads(p.read_text())['sources']
name='ImbalancedChen.P3BActualNoMediumRetainedModes.eventually_occupied_noMedium_retainedMode_logAccuracy_of_modulus_support'
g=json.loads(Path('no_medium_declaration_graph.json').read_text())
nodes={x['name']:x for x in g['nodes']}
seen=set()
todo=[name]
while todo:
    n=todo.pop()
    if n in seen: continue
    seen.add(n)
    d=nodes[n]
    todo += [q for q in d['type_constants']+d['proof_value_constants'] if q in nodes]
used={nodes[n]['module'] for n in seen}
all_used={d['module'] for d in nodes.values()}
warm=set(Path('p1_installed_module_names.txt').read_text().splitlines())
final='ImbalancedChen.P3BOriginalFull87NoMediumRetainedModes'
diagnostic='ImbalancedChen.Part3RoughAuxiliarySWChartBudget'
def source_deps(module):
    if module not in paths: return set()
    path=Path(paths[module])
    if not path.is_file():
        path=Path('support')/Path(*module.split('.')).with_suffix('.lean')
    return {m[1] for l in path.read_text().splitlines() if (m:=re.match(r'^(?:(?:public|meta) )?import ([^\s]+)',l))}
def closure(entry, cut):
    seen=set()
    pending=[entry]
    while pending:
        n=pending.pop()
        if n in seen or n in warm or not n.startswith(('ImbalancedChen.','MathlibNt.','AnalyticNumberTheory.')):
            continue
        seen.add(n)
        if n not in cut: pending.extend(source_deps(n))
    return seen
old_cold=closure(final, set())
trimmed=closure(final,{diagnostic})
data={
'raw_source_import_cold_count':len(old_cold),
'generic_actual_consumer_decl_count':len(seen),
'generic_actual_consumer_module_count':len(used),
'combined_audit_modules':len(all_used),
'p1_absent_genuinely_reached_count':len(used-warm),
'p1_present_genuinely_reached_count':len(used&warm),
'p1_installed_declaring_modules_pending_exact_fingerprint':sorted(used&warm),
'cold_genuinely_reached_modules':sorted(used-warm),
'cold_import_only_modules':sorted(old_cold-used-{final}),
'legacy_SW_source_importers':sorted(x for x in paths if diagnostic in source_deps(x)),
'pure_cutoff_split_removes_modules':sorted(old_cold-trimmed),
'pure_cutoff_split_removes_count':len(old_cold-trimmed),
'cold_count_with_pure_cutoff_split_excluding_source_verification':len(trimmed),
}
Path('p1_minimal_increment.json').write_text(json.dumps(data,indent=2)+'\n')
for k,v in data.items():
    if k in ('cold_genuinely_reached_modules','cold_import_only_modules','p1_installed_declaring_modules_pending_exact_fingerprint'):continue
    print(k, v)
