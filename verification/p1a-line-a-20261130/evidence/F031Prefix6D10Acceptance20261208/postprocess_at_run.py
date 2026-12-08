import pathlib,json,hashlib,gzip,re
p=pathlib.Path('/workspace/f031-prefix6-20261208.uh5ba9ux')
a=json.loads((p/'PREFIX6_NUMERIC_VALIDATION.json').read_text());b=json.loads((p/'PREFIX6_GEOMETRY_ACCEPTANCE_VALIDATION.json').read_text());phases=[dict(x,module=a['module']) for x in a['phases']]+b['phases']
assert len(phases)==6 and all(x['exit_code']==0 for x in phases)
dagpath=p/'src/declaration-dag.json';d=json.loads(dagpath.read_text());nodes={x['name']:x for x in d['nodes']};root='ImbalancedChen.P4AOriginalCompactPrefix6Split.originalCompactThird_le_prefix6_add_fixed_dfs_drop6'
seen=set();todo=[root]
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n)
 if n in nodes:todo.extend(nodes[n]['type_edges']+nodes[n]['value_edges'])
need=['ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10.originalPrefix6_numeric','ImbalancedChen.P4AOriginalCompactPrefix6Split.fixedRows_take6','ImbalancedChen.P4AOriginalCompactPrefix6Split.prefix6_pathBounds','ImbalancedChen.P4AOriginalCompactPrefix6Split.prefix6Integral_eq_fixed_dfs_take6','ImbalancedChen.P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals','ImbalancedChen.P4AOriginalCompactIntegerPartition.closedLeaves_eq_map_pathBounds','ImbalancedChen.OriginalThirdCompactPartitionSourceOnly.integral_eq_sum_closedLeaves','ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.actual_d10_le']
for suffix in ['.diagonal_half_proxy_sound','.outer_rounding_sound','.integral_boxWeight','.antitoneOn_actualSieveGap','.thirdTailLowerFactor_difference']:
 matches=[n for n in nodes if n.endswith(suffix)];assert len(matches)==1,(suffix,matches);need+=matches
required={n:n in seen for n in need};assert all(required.values()),required
axiom_nodes=[n for n,x in nodes.items() if x['kind']=='axiom'];assert not axiom_nodes
forbidden=[n for n in seen if any(x in n for x in ['sorryAx','ofReduceBool','trustCompiler','native_decide'])];assert not forbidden
logs='\n'.join(x['log'] for x in phases if x['phase']=='strict')
axioms={n:sorted(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*',vals)) for n,vals in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]",logs,re.S)}
for n in re.findall(r"'([^']+)' does not depend on any axioms",logs):
 axioms[n]=[]
for r in d['roots']:
 assert r in axioms and set(axioms[r])<={'propext','Classical.choice','Quot.sound'},(r,axioms.get(r))
blob=gzip.compress(dagpath.read_bytes(),mtime=0);(p/'declaration-dag.json.gz').write_bytes(blob)
summary={'roots':d['roots'],'project_node_count':len(nodes),'project_axioms':axiom_nodes,'final_bound_root':root,'final_root_project_nodes':len(set(nodes)&seen),'required_reachable_from_final_bound':required,'forbidden_reachable':forbidden,'dag_gzip_sha256':hashlib.sha256(blob).hexdigest(),'dag_gzip_bytes':len(blob)}
(p/'DAG_SUMMARY.json').write_text(json.dumps(summary,indent=2)+'\n');(p/'AXIOMS.json').write_text(json.dumps(axioms,indent=2)+'\n')
old={x['module']:x for x in json.loads((p/'PRIOR_IMPORT_BINDING.json').read_text())['objects']};objs=[]
for m in d['import_modules']:
 if not m.startswith('ImbalancedChen.'):continue
 f=p/'lib'/pathlib.Path(*m.split('.')).with_suffix('.olean');bb=f.read_bytes();h=hashlib.sha256(bb).hexdigest();prior=old.get(m)
 if prior:assert prior['sha256']==h,(m,'prior pin mismatch')
 objs.append({'module':m,'path':str(f),'resolved':str(f.resolve()),'bytes':len(bb),'sha256':h,'prior_round_pin_match':True if prior else None,'new_this_round':prior is None})
imports={'count':len(objs),'bytes':sum(x['bytes'] for x in objs),'prior_round_pins_matched':sum(x['prior_round_pin_match'] is True for x in objs),'prior_round_pin_mismatches':[],'new_imported_modules':[x['module'] for x in objs if x['new_this_round']],'project_objects':objs,'ordered_lean_path':(p/'lean-path.txt').read_text().strip().split(':')}
(p/'IMPORT_IDENTITY.json').write_text(json.dumps(imports,indent=2)+'\n')
new=[]
for m in ['ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10','ImbalancedChen.P4AOriginalCompactPrefix6Split','Prefix6Acceptance']:
 rel=pathlib.Path(*m.split('.'));src=(p/'src'/rel).with_suffix('.lean');obj=(p/'lib'/rel).with_suffix('.olean');new.append({'module':m,'source_bytes':src.stat().st_size,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'object_bytes':obj.stat().st_size,'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest(),'ordinary_file':not obj.is_symlink()})
(p/'NEW_OBJECT_IDENTITIES.json').write_text(json.dumps(new,indent=2)+'\n')
brief=[]
for x in phases:
 metric=x['metric_text'];rss=re.search(r'Maximum resident set size \(kbytes\): (\d+)',metric)
 brief.append({k:x[k] for k in ['module','phase','exit_code','seconds','source_sha256','object_sha256','object_bytes']}|{'max_rss_kib':int(rss.group(1)),'log_bytes':len(x['log'].encode()),'log_sha256':hashlib.sha256(x['log'].encode()).hexdigest()})
report={'status':'STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_PREFIX6_AND_CONCRETE_CONSUMERS','source_parent_commit':'8eed98af345260b9611eefbd987a2a4b532d1a34','active_phase':'S1 b=3/4','formula':'F031','downstream_root':'F037 actual density','phases':brief,'total_phase_seconds':round(sum(x['seconds'] for x in phases),3),'dag':summary,'axioms':axioms,'imports':{k:v for k,v in imports.items() if k not in ['project_objects','ordered_lean_path']},'new_objects':new,'numeric_task_id':'7add22fae2ec4f16ba6e988937c1eb86','geometry_acceptance_task_id':'734d6c3e9c8648ab877f66c0460b58f6','first_import_attempt_task_id':'a1acb16a6a2b4cc99ddaa46758085be0','initial_metadata_attempt_task_id':'567801fdd722493580a7d74489202058','scope':{'same_frozen_ref':4,'covered_trial2_row_ids':[0,1,2,3,4,5],'new_trial2_row_ids':[1,2,3,4,5],'new_numeric_certificates':1,'old_row0_recounted':False,'remaining_dfs_integrals':11302,'new_closed_frozen_formulas':0,'new_closed_s1_roots':0,'F031':'OPEN','F037':'OPEN','new_grid_jobs':0,'old_supplier_rebuilds':0,'four_actual_cost_imports_restored':False,'different_3d_forest_counts_combined':False,'B_C_G19_modified':False,'frozen_formula_changed':False,'new_external_input':False},'github_release_uploaded':False}
for entry,raw in zip(brief,phases):
 entry['command']=raw['command'];entry['cwd']=raw['cwd'];entry['raw_log_file']='PREFIX6_NUMERIC_VALIDATION.json' if raw['module']==a['module'] else 'PREFIX6_GEOMETRY_ACCEPTANCE_VALIDATION.json'
(p/'VALIDATION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
