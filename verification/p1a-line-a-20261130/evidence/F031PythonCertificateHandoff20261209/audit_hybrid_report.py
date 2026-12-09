#!/usr/bin/env python3
"""Independent fixed-report arithmetic/shape audit; no tables or boxes run."""
import ast
import copy
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

OUT=Path(__file__).resolve().parent
REPORT=Path('/workspace/scratch/26b31f583672/f031_bulk_method/BOUNDED_HYBRID_SCREEN.json')
INPUT=OUT/'HYBRID_INPUTS.json'
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=REPORT.read_bytes();iraw=INPUT.read_bytes()
assert len(raw)==290772 and sha(raw)=='97f007eb36e5de85135ba695361bd1e8a941f03e12d8b3b2dddd71ebbdb3e187'
assert len(iraw)==39082 and sha(iraw)=='cdd6f078244abcd66f00da93df0f7347ddd881426c2ac33b1b5dcde72b493f84'
d=json.loads(raw);inp=json.loads(iraw)
assert d['status']=='BOUNDED_PINNED_PYTHON_NUMERICAL_SCREEN_NOT_LEAN_ACCEPTANCE'
assert d['input_sha256']==sha(iraw) and d['input_bytes']==len(iraw)
assert d['baseline_commit']==inp['baseline_commit']=='7a3c133327281576f7c12bbdbff1cce2abe9314f'
for field,source in [('trial2_sha256','source_trial2_sha256'),('source_tree_sha256','source_tree_sha256'),
                     ('source_grid_reassessment_sha256','source_grid_reassessment_sha256'),
                     ('selected_rows_sha256','selected_rows_sha256')]:
    assert d[field]==inp[source]
assert len(d['source_pin_checks'])==7
assert {i['path']:i['sha256'] for i in d['source_pin_checks']}==inp['source_pins']
assert d['fine_point_table_constructions']==1
assert d['shared_table_borrow_calls']==[[16384,12]]*3
assert d['fine_table_ll_length']==d['fine_table_hh_length']==196609
assert [r['method'] for r in d['results']]==['cross2048','local512','local256']
assert d['accepted18_ids']==inp['accepted18_ids'] and d['target187_ids']==inp['target_ids']
assert len(set(d['accepted18_ids']))==18 and len(set(d['target187_ids']))==187
assert not set(d['accepted18_ids'])&set(d['target187_ids'])
assert d['target_node']==inp['target_node']
assert d['target_node']['dfs_start']==260 and d['target_node']['dfs_end']==447
assert d['remaining_actual_integrals']==11290 and d['scope']['actual_new_integrals_accepted']==0
assert d['scope']['full_partition_numerical_reruns']==d['scope']['Lean_compiles']==0
assert d['scope']['queue_jobs_by_script']==d['scope']['publication_attempts']==0
assert d['scope']['total_original_leaf_or_parent_box_evaluations']==3*(18+187+1)+2*187==992
frozen_rows=dict(inp['selected_rows'])
assert all(frozen_rows[i][3]<frozen_rows[i][0] for i in inp['target_ids'])
assert sum(int(frozen_rows[i][4]) for i in inp['accepted18_ids'])==inp['fine_prefix18_sum']==1637284467372814195
assert sum(int(frozen_rows[i][4]) for i in inp['target_ids'])==inp['fine_target_sum']==633014006619969263394
assert sum(frozen_rows[i][5] for i in inp['accepted18_ids'])==32
assert sum(frozen_rows[i][5] for i in inp['target_ids'])==1162

Q=2**80;cap=F(inp['current_conditional_cap']);accepted=inp['accepted_prefix18_bound']
assert cap==F(d['current_conditional_cap'])
assert F(d['current_cap_minus_saved_screen_cap'])==cap-F(d['saved_screen_cap_for_reference'])
assert inp['current_fine_remainder_whole']==inp['fine_whole']+accepted-inp['fine_prefix18_sum']
ledgers=0

def check_amount(obj,n):
    global ledgers
    margin=cap-F(n,Q)
    assert obj['whole_q80']==n
    assert F(obj['conditional_margin_exact'])==margin
    assert obj['conditional_margin_decimal']==float(margin)
    assert obj['strict_conditional_pass']==(margin>0)
    ledgers+=1
    return margin

def check_rows(rows,ids):
    assert [r['source_id'] for r in rows]==ids
    for rr in rows:
        orig=frozen_rows[rr['source_id']]
        assert rr['bounds']==orig[:4] and rr['piece_count']==orig[5]
        assert isinstance(rr['q80'],int) and rr['q80']>=0
    return sum(r['q80'] for r in rows),sum(r['piece_count'] for r in rows)

check_amount(d['current_conditional_state'],inp['current_fine_remainder_whole'])
summaries=[]
for r in d['results']:
    name=r['method'];C18,parts=check_rows(r['accepted18_rows'],inp['accepted18_ids'])
    assert parts==32 and C18==r['accepted18_C18'] and r['accepted18_piece_count']==32
    H443,parts=check_rows(r['ref443_rows'],inp['target_ids'])
    assert parts==1162 and H443==r['ref443_sum_q80'] and r['ref443_piece_count']==1162
    parent=r['ref443_parent_q80'];saved=inp['saved_method_whole_q80'][name]
    mixed=saved-C18+accepted
    assert r['parent_minus_187_sum_q80']==parent-H443
    check_amount(r['saved_whole_not_rerun'],saved)
    margin=check_amount(r['mixed_actual_prefix18_saved_method_remainder'],mixed)
    assert margin>0
    leaf_margin=check_amount(r['only_ref443_187_replaced_in_current_fine_remainder'],
                             inp['current_fine_remainder_whole']+H443-inp['fine_target_sum'])
    assert leaf_margin>0
    parent_fine=check_amount(r['only_ref443_parent_replaced_in_current_fine_remainder'],
                             inp['current_fine_remainder_whole']+parent-inp['fine_target_sum'])
    parent_mixed=check_amount(r['parent_replaced_in_mixed_method_remainder'],mixed+parent-H443)
    assert parent_fine<0 and parent_mixed<0
    summary={'method':name,'C18':C18,'saved_whole':saved,'mixed_whole':mixed,
      'mixed_margin':str(margin),'mixed_margin_decimal':float(margin),'ref443_187_sum':H443,
      'ref443_parent_q80':parent,'parent_pieces':r['ref443_parent_piece_count'],
      'parent_mixed_margin':str(parent_mixed),'parent_mixed_margin_decimal':float(parent_mixed),
      'only_ref443_187_replacement_margin':str(leaf_margin)}
    if name=='local256':
        vv={}
        for label,item in r['fringe_only_variants'].items():
            ss,parts=check_rows(item['rows'],inp['target_ids'])
            assert ss==item['sum_q80'] and parts==item['piece_count']==1162
            assert item['all_rows_off_diagonal'] and item['actual_coefficient']==4
            extra=ss-H443;assert extra==item['extra_vs_normal187_q80']
            mfull=check_amount(item['saved_whole_with_only_this_block_variant'],saved+extra)
            mmix=check_amount(item['mixed_actual_prefix18_with_only_this_block_variant'],mixed+extra)
            mfine=check_amount(item['current_fine_remainder_with_only_this_block_variant'],
                               inp['current_fine_remainder_whole']+ss-inp['fine_target_sum'])
            assert max(mfull,mmix,mfine)<0
            vv[label]={'sum':ss,'extra_vs_normal':extra,'mixed_margin':str(mmix),
                       'mixed_margin_decimal':float(mmix),'saved_whole_margin':str(mfull),
                       'current_fine_remainder_margin':str(mfine)}
        paired=r['fringe_only_variants']['fringe_paired']['rows']
        plain=r['fringe_only_variants']['fringe_raw']['rows']
        assert all(a['q80']<=b['q80'] for a,b in zip(paired,plain))
        summary['rejected_fringe_only_variants']=vv
    summaries.append(summary)

# Independently check that the recorded variants changed only the two intended
# branch tests in the pinned original producer, without evaluating either box.
producer=Path('/workspace/scratch/26b31f583672/f031_bulk_method/certify_compact_2d.py').read_bytes()
assert sha(producer)=='fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c'
original=next(n for n in ast.parse(producer).body if isinstance(n,ast.FunctionDef) and n.name=='box')
for label,record in d['variant_source_transformations'].items():
    source=record['source'];assert sha(source.encode())==record['sha256']
    transformed=ast.parse(source).body[0]
    assert transformed.name=='box_'+label
    expected=copy.deepcopy(original);expected.name=transformed.name
    edits=0
    for node in ast.walk(expected):
        if not isinstance(node,ast.If):continue
        t=node.test
        if not (isinstance(t,ast.Compare) and isinstance(t.left,ast.Name) and t.left.id=='zH'
           and len(t.ops)==len(t.comparators)==1 and isinstance(t.comparators[0],ast.Name)
           and t.comparators[0].id=='zcore'):continue
        if isinstance(t.ops[0],ast.LtE):node.test=ast.Constant(False);edits+=1
        elif isinstance(t.ops[0],ast.Gt):node.test=ast.Constant(label=='fringe_paired');edits+=1
    assert edits==2 and ast.dump(expected)==ast.dump(transformed)

p=d['local256_representative_pilot'];pairs=p['prefix_pairs'];steps=p['steps']
assert [s['coarse_index'] for s in steps]==list(range(512,528))
assert p['fine_point_start']==32768 and p['fine_point_end_inclusive']==33792
assert p['fine_dynamic_steps']==1024 and p['coarse_cells']==16
for s in steps:
    assert s['lo_increment']==(s['lo_left']+s['lo_right'])//512
    assert s['hi_increment']==-(-s['hi_midpoint']//256)
    assert s['lo_increment']<=s['hi_increment']
for k in [0,8,16]:
    pair=pairs[str(k)]
    assert pair['coarse_index']==512+k and F(pair['point'])==F(512+k,256)
    assert pair['lo']==sum(s['lo_increment'] for s in steps[:k])
    assert pair['hi']==sum(s['hi_increment'] for s in steps[:k])
diff=[pairs['16']['lo']-pairs['8']['lo'],pairs['16']['hi']-pairs['8']['hi']]
assert diff==p['same_direction_difference_16_minus_8']
assert diff==[sum(s['lo_increment'] for s in steps[8:]),sum(s['hi_increment'] for s in steps[8:])]
assert diff==[844088494144033569919,844152723276377154618]
assert ledgers==22

audit={'status':'PASS_INDEPENDENT_FIXED_REPORT_ARITHMETIC_AND_SCOPE_AUDIT',
 'report_path':str(REPORT),'report_bytes':len(raw),'report_sha256':sha(raw),
 'input_path':str(INPUT),'input_sha256':sha(iraw),'baseline':d['baseline_commit'],
 'exact_budget_ledgers_recomputed':ledgers,'methods':summaries,
 'shared_point_table_record_verified':{'constructions':1,'method_instances':3,'point_grid':16384,'array_length':196609},
 'original_scope_verified':{'accepted_ids':18,'new_target_original_ids':187,'target_DFS_interval':[260,447],
   'target_z_pieces':1162,'accepted_z_pieces':32,'off_diagonal':True,'actual_coefficient':4,
   'numerical_box_evaluations':992,'table_or_box_reexecutions_by_audit':0},
 'variant_AST_only_two_intended_branch_changes':True,
 'local256_pilot':{'prefix_pairs':pairs,'same_direction_16_minus_8':diff,'sixteen_steps_rechecked':True},
 'current_cap_minus_historical_saved_cap':d['current_cap_minus_saved_screen_cap'],
 'conclusion':'All3whole-remainder mixed budgets remain conditionally positive after each method own C18 is replaced by the actual accepted prefix18. All3coarse parent-box substitutions and both tested Local256 fringe-only substitutions fail. Keep original187 leaf/z geometry and current core/paired machinery for the bounded batch adapter.',
 'limits':['No point table, primitive array or box computation was rerun by this audit.',
   'Runtime/source transport binding is retained by the root execution receipt; this audit binds the fixed returned report and prepared pinned input.',
   'This audits exact numerical candidate accounting and scope, not Lean correctness of the changed query or187 actual integrals.',
   'Historical whole totals, unproved remainder/gain/error inputs and F031/F037 OPEN status persist.'],
 'Lean_acceptance_added_by_audit':False,'publication_attempts':0}
(OUT/'HYBRID_REPORT_AUDIT.json').write_text(json.dumps(audit,ensure_ascii=False,indent=2)+'\n')
den=F(summaries[0]['mixed_margin']).denominator
assert all(F(s['mixed_margin']).denominator==den for s in summaries)
lines=['# F031 有限 Hybrid 数值结果独立审查','',
 '**结论：PASS。三种正常方法的混合 prefix18 条件预算均为正；粗 parent 盒和两种全 fringe 简化均失败。**','',
 f'只读取并核算固定报告，未重跑点表、primitive 或 box。报告为 {len(raw)} B，SHA256 `{sha(raw)}`。',
 '逐项核对7个源码 pin、205个固定输入行、原187项/1162段、18项/32段、同一张点表复用和22条精确预算账本。',
 'AST 对照确认全 fringe 变体仅改原 producer 两处 core/paired 条件，原 XY/z 分段、cap、log 和系数不变。','',
 '## 正常三方法','',
 '采用每个方法自己重新计算的 C18，计算 `savedWhole − C18 + 2725804391339037374`；没有挪用旧 fine C18。','',
 '| 方法 | C18 | 混合 whole Q80 分子 | 条件 margin |','|---|---:|---:|---:|']
for s in summaries:lines.append(f"| {s['method']} | `{s['C18']}` | `{s['mixed_whole']}` | `{s['mixed_margin_decimal']:.16g}` |")
lines+=['',f'以上 margin 的共同精确分母为 `{den}`，分子依次为：','']
for s in summaries:lines.append(f"- {s['method']}：`{F(s['mixed_margin']).numerator}`。")
lines+=['','## ref443 保留187原叶，不能并成一个粗数值盒','',
 '| 方法 | 原187叶合计 Q80 | 粗 parent Q80 | parent 替换后的混合 margin |',
 '|---|---:|---:|---:|']
for s in summaries:lines.append(f"| {s['method']} | `{s['ref443_187_sum']}` | `{s['ref443_parent_q80']}` | `{s['parent_mixed_margin_decimal']:.12g}` |")
lines+=['','粗 parent 虽只有6个数值段，但三法都严重超预算。批量验证应复用原187叶的1162个 z 段，',
 '利用原树的完整积分分块等式将这些项一次接入真实余项。几何合并和数值包围不能混同。','',
 '## Local256 全 fringe 简化被预算拒绝','',
 '| 变体 | 187项合计 Q80 | 相对正常值额外收费 | 混合 margin |',
 '|---|---:|---:|---:|']
for name,item in summaries[-1]['rejected_fringe_only_variants'].items():
    lines.append(f"| {name} | `{item['sum']}` | `{item['extra_vs_normal']}` | `{item['mixed_margin_decimal']:.14g}` |")
lines+=['','两变体在保存全域、当前 fine 余项、实际 prefix18 混合三种账本下都失败。',
 '因此放弃这两个已测试的简化，保留当前 core mean/paired 接线；本结论不声称所有未测试简化都不可能。',
 '没有扩扫其它块。','',
 '## 16-cell 代表性 Local256 pilot','',
 '固定区间 `[2,33/16]`，coarse 索引512至527，对应 fine 点索引32768至33792。','',
 '| 前缀 cells | lower | upper |','|---:|---:|---:|']
for k in ['0','8','16']:lines.append(f"| {k} | `{pairs[k]['lo']}` | `{pairs[k]['hi']}` |")
lines+=['',f'16−8的同向差为 `({diff[0]}, {diff[1]})`。',
 '独立复算了16个已返回步长的 floor/ceil 算术及0/8/16的求和；没有重新查询点表。','',
 '## 数学状态','',
 '这是固定数值候选和账本审查，不是 changed query、实际187积分或完整 F031 的 Lean 验收。',
 'Python运行时间1.408029秒只描述本次有限数值筛查，不推算 Lean 成本。',
 '当前冻结 cap 与历史 screen cap 有一个很小的精确差值，报告已保留；本审查始终使用当前 cap。',
 '完整 reader/查询语义、原余项、G输入、两份独立误差及密度终端义务继续保留，F031/F037 OPEN。','']
(OUT/'HYBRID_REPORT_AUDIT.md').write_text('\n'.join(lines))
print(json.dumps({'status':audit['status'],'ledgers':ledgers,'methods':summaries,
 'files':[{'path':str(p),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
          for p in [OUT/'HYBRID_REPORT_AUDIT.json',OUT/'HYBRID_REPORT_AUDIT.md']]},ensure_ascii=False,indent=2))
