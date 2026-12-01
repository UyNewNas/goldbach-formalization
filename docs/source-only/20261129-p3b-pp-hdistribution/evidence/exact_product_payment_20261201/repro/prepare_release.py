"""Package the exact accepted B payment sources and their complete evidence.

This prepares an ordinary GitHub tree payload; it does not write any remote ref.
The caller must verify the branch lease and the returned tree before committing.
"""
from pathlib import Path
import hashlib
import json
import re
import shutil

ROOT = Path(__file__).resolve().parent
PREFIX = 'docs/source-only/20261129-p3b-pp-hdistribution/'
EPREFIX = PREFIX + 'evidence/exact_product_payment_20261201/'
HEAD = '79cc679b7a85c817714dabb58c7280d1a5089163'
TREE = 'abb1af7b9e06279ad257da072425eef663f40426'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest()


integrity = json.loads((ROOT / 'evidence/root_receipt_integrity.json').read_text())
assert integrity['status'] == 'ACCEPTED_EXACT_SOURCE_EVIDENCE_INTEGRITY'
assert len(integrity['final_modules']) == 3
assert integrity['total_public_declarations'] == 8
assert all(v['accepted_branch_head'] == HEAD for v in integrity['final_modules'].values())
for required in ['next_mean_supplier_audit.md', 'residue_subpower_provenance.md',
                 'verifier_handoff.json', 'environment_check_counts.json']:
    assert (ROOT / 'evidence' / required).is_file(), required

repro = ROOT / 'evidence/repro'
repro.mkdir(exist_ok=True)
for name in ['verify_environment.py', 'prepare_environment_submission.py',
             'environment_config.json', 'verify_payment.py', 'prepare_submission.py',
             'collect_result.py', 'verify_local_evidence.py', 'audit_final_evidence.py',
             'prepare_release.py']:
    shutil.copyfile(ROOT / name, repro / name)
for source in (ROOT / 'frozen').iterdir():
    destination = ROOT / 'evidence/frozen' / source.name
    destination.parent.mkdir(exist_ok=True)
    shutil.copyfile(source, destination)

rows = ['| 模块 | 公开定理 | 源码 SHA256 前缀 | P2 成功作业 | 四项门槛 |',
        '|---|---:|---|---|---|']
manifest_modules = {}
for module, info in integrity['final_modules'].items():
    short = module.rsplit('.', 1)[1]
    receipt = info['receipt'].replace('evidence/', 'evidence/exact_product_payment_20261201/', 1)
    source = 'ImbalancedChen/' + short + '.lean'
    rows.append(f"| [{short}]({source}) | {info['public_theorems']} | "
                f"`{info['source_sha256'][:16]}` | `{info['job_metadata']['job_id']}` | [通过]({receipt}) |")
    item = dict(info)
    item.pop('job')
    item['receipt'] = PREFIX + receipt
    item['source_path'] = PREFIX + source
    assert sha((ROOT / source).read_bytes()) == info['source_sha256']
    manifest_modules[module] = item

report = ROOT / 'EXACT_PRODUCT_PAYMENT_PROOF_AUDIT_20261201.md'
text = report.read_text()
table = '<!-- MODULE_TABLE_START -->\n' + '\n'.join(rows) + '\n<!-- MODULE_TABLE_END -->'
if '<!-- MODULE_TABLE -->' in text:
    text = text.replace('<!-- MODULE_TABLE -->', table)
else:
    text, count = re.subn(r'<!-- MODULE_TABLE_START -->.*?<!-- MODULE_TABLE_END -->',
                          lambda _: table, text, flags=re.S)
    assert count == 1
report.write_text(text)

base = json.loads((ROOT / 'base_readme.json').read_text())
base_bytes = base['content'].encode()
assert blob(base_bytes) == base['sha']
append = '''

## 2026-12-01：原始精确乘积删除的一阶成本已统一支付

在 `79cc679` 的原始 Cauchy 入口上，本轮补齐先删除 `nm=residue` 的统一渐近成本。
实际 Lambda 的物理重排和唯一 dyadic ownership 给出
`sum_{j,k} norm(E_exact[j,k]) <= 8*Q1*Q2*Q3*tau(abs(residue))^(B+1)`；
每个保留物理对只计一次，不另乘分块数量。原始前两个长度单项式给出
`Q1*Q2*Q3 <= x^(1-9*sigma)`，移动剩余类的统一除数幂界只消耗 `x^sigma`，
因而全块范数和受 `C*x^(1-8*sigma)` 控制。再由固定幂节省支付任意对数精度。

最终 `signedError_sub_tail_sub_deleted_sum_norm_le` 直接在原始 signedError 上证明：
扣除其精确 smooth-tail 补集和全部删除后块之和，剩余范数不超过 `x/(log x)^A`。
C 和 x0 都先于 c0 与所有原子选择；没有额外 SW、E1/E2 或自由误差预算假设。

三个新模块、八个公开定理全部通过准确源码编译、命名公理审计、目标内核重放和普通
Lake 检查，仅含允许的三个基础公理。目标重放基于固定 imports，未声称 --fresh
传递重放。完整保留首次除数模块的失败及第二候选的成功证据；已接受证明保持冻结。

本轮新增闭合 **1 个 Cauchy 之前精确乘积删除的一阶解析支付子项**，生产节点为 **0**。
它补齐上一节明确列出的这一渐近支付缺口；smooth tail、ana:mean/ana:cross、平方后
S3 的清理与恢复、Poisson、E1/E2、真实 HB 族 SW 冷链及完整 F041/F042/F043 仍开放。
下一步是原始 S1 的平滑互素均值及其 Lambda/totient 误差权重求和。

详见 [本轮证明审计](EXACT_PRODUCT_PAYMENT_PROOF_AUDIT_20261201.md)、
[准确源码与证据清单](EXACT_PRODUCT_PAYMENT_SOURCE_MANIFEST_20261201.json) 和
[独立证据复核](evidence/exact_product_payment_20261201/root_receipt_integrity.json)。
'''
(ROOT / 'README.md').write_bytes(base_bytes + append.encode())

evidence_hashes = {}
for path in sorted((ROOT / 'evidence').rglob('*')):
    if path.is_file():
        assert '__pycache__' not in path.parts and path.suffix != '.pyc'
        data = path.read_bytes()
        evidence_hashes[EPREFIX + path.relative_to(ROOT / 'evidence').as_posix()] = {
            'bytes': len(data), 'sha256': sha(data), 'git_blob': blob(data)}
manifest = {
    'status': 'COMPILED_DEPENDENCY_AUDITED_TARGET_REPLAYED',
    'mathematical_status': 'SOURCE_CLOSED',
    'mathematical_scope': 'Uniform first-moment exact-product deletion payment before ana:variance, on the original MediumAdmissible atoms and all actual blocks',
    'repository': 'UyNewNas/goldbach-formalization',
    'branch': 'audit/p3b-pp-to-distribution-20261129',
    'parent_commit': HEAD,
    'manuscript': integrity['manuscript'],
    'new_closed_manuscript_analytic_subitems': 1,
    'new_closed_production_nodes': 0,
    'new_public_theorems': 8,
    'new_public_definitions': 0,
    'audited_targets': 3,
    'audited_public_declarations': 8,
    'replay_scope': 'Three target modules over pinned imports, without --fresh transitive replay',
    'environment_hash_check_classification': integrity['environment_hash_check_classification'],
    'existing_complex_dependency_binding': PREFIX + 'evidence/actual_cauchy_20261201/dependency_source_binding.json',
    'modules': manifest_modules,
    'evidence_files': evidence_hashes,
    'not_claimed': [
        'A newly packaged per-block Y*R*x^o(1) theorem; the proved endpoint is the uniform aggregate power-saving cost',
        'Any production DAG or board-status promotion',
        'Fresh rebuild or fresh transitive replay of the complete branch'],
    'remaining_boundaries': [
        'smooth-tail analytic saving',
        'actual fixed-psi carrier and smooth coprime counting bridge to ana:mean',
        'ana:cross, clean S3-prime removals and post-square restoration/Poisson',
        'E1/E2 estimates and ana:dispersion-bound',
        'actual HB-family UniformAuxiliarySW cold dependency chain',
        'full M001, F041/F042/F043, RestrictedMediumObligation, hUpper and hLower'],
}
manifest_path = ROOT / 'EXACT_PRODUCT_PAYMENT_SOURCE_MANIFEST_20261201.json'
manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + '\n')

files = [(PREFIX + 'ImbalancedChen/' + path.name, path)
         for path in sorted((ROOT / 'ImbalancedChen').glob('*.lean'))]
files += [(PREFIX + name, ROOT / name)
          for name in ['README.md', report.name, manifest_path.name]]
files += [(EPREFIX + path.relative_to(ROOT / 'evidence').as_posix(), path)
          for path in sorted((ROOT / 'evidence').rglob('*')) if path.is_file()]
elements, expected = [], {}
for path, local in files:
    assert path.startswith(PREFIX)
    data = local.read_bytes()
    elements.append({'path': path, 'mode': '100644', 'type': 'blob', 'content': data.decode('utf-8')})
    expected[path] = {'mode': '100644', 'type': 'blob', 'sha': blob(data),
                      'sha256': sha(data), 'bytes': len(data)}
assert len(expected) == len(files)
payload = {'repository_full_name': 'UyNewNas/goldbach-formalization',
           'base_tree_sha': TREE, 'tree_elements': elements}
raw = json.dumps(payload, ensure_ascii=False)
(ROOT / 'commit_payload.json').write_text(raw)
(ROOT / 'commit_expected.json').write_text(json.dumps(expected, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'file_count': len(elements), 'evidence_files': len(evidence_hashes),
                  'payload_codepoints': len(raw), 'payload_utf8_bytes': len(raw.encode()),
                  'parent': HEAD, 'base_tree': TREE,
                  'new_modules': 3, 'public_theorems': 8}, ensure_ascii=False))
