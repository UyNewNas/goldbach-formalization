# 主线 A / F031 恢复入口

GitHub 内容检查点：`a9d3000c65712b00d73d4660cc4707d2eb4ff96a`。五轮本地提交与 GitHub 提交的逐项对应及相同文件树哈希见 [F031_PUBLICATION.json](F031_PUBLICATION.json)；旧验证回执中的本地提交号仍作为原始来源标识保留。

最新检查点：[F031PythonCertificateHandoff20261209](evidence/F031PythonCertificateHandoff20261209/README.md)。用户已明确授权将当前成果上传 GitHub 并保存恢复记录；本检查点对应 `codex/p1a-line-a-20261130` 分支，保存截至 2026-12-09（Asia/Shanghai）的完成状态和后续路线。

## 先读三份文件

1. [VALIDATION.json](evidence/F031PythonCertificateHandoff20261209/VALIDATION.json)：最终验收任务 `56d61a1f266648be9674696ee5620f85`；DAG **2131 节点 / 11 个验收根 / 0 新公理**。
2. [CHECKPOINT.json](evidence/F031PythonCertificateHandoff20261209/CHECKPOINT.json)：**107 个旧对象哈希复用、9 个新对象（含诊断）、恢复 PASS**；源码与缓存归档的最终身份及恢复条件以此为准。
3. [NEXT_ACTION.md](evidence/F031PythonCertificateHandoff20261209/NEXT_ACTION.md)：冻结输入、原始树/证书哈希及下次有限工作范围。

历史 `SOURCE_STATUS.json` 已标为被最终验收取代的快照，不能把其中旧 `PENDING` 或旧待办重新当成当前状态。源码、缓存增量归档及原始验证日志已完整接收并核对传输哈希；增量归档依赖 107 个锁定的旧对象，完整恢复条件见 CHECKPOINT 和 README。

## 当前事实

- 已接受原始实际 **prefix18**：`2725804391339037374 / 2^80`；实际 `fixedRows.drop 18` 仍有 **11290** 个积分。
- 本轮 **8 个已接受数学模块**为备份：**7 个 Local256 + 1 个原始 block443 几何聚合**。16 单元 pilot 已接实际直接区间积分，不是新物理叶覆盖。
- 原始 ref443 的 **187 叶仅完成几何聚合**，数值界尚未解除；新增实际数值覆盖 **0**。
- **两份 candidates 均未验收**，不得作为已接受数值端点或供应者使用。
- F031/F037 仍 **OPEN/OPEN**，F/S1 主根闭合仍 **0/0**；11 个验收根不改变这个计数。

## 下次沿这一条路线

**Python ORIGINAL 冻结证书 → 现有通用 Lean 验收 → 原始实际积分。** 复用原始 `Leaf.box_sound` 和已接受的实际 `fixedRows/drop18` 分解；完整大表 Lean 验证后补。现有 `box_sound` 等通用定理可直接复用；面向 ORIGINAL 批量的统一接入接口尚待下一轮实现。来源绑定、几何/chain、原始数值界及批量和的未付义务必须作为具名显式有限前提保留。Python 输出是证书数据；只有相应前提由 Lean 内核可检查的证据解除，才能登记新的无条件端点或减少实际余项。

原始域、核系数 **4**、Q80、两个误差 reserves、S1/S2 与稿内/稿外边界全部冻结，只推进主线 A。具体下一步以 NEXT_ACTION 为准；本次恢复记录不授权扩大到 B/C/G19 或外部定理工程。
