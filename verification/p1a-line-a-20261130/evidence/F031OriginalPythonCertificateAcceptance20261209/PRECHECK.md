# F031 ORIGINAL 批量证书接入：本轮准入记录

日期：2026-12-09（Asia/Shanghai）。授权分支 `codex/p1a-line-a-20261130`；起点 `d0d4ac8af1244716b078fac1776f8f7dc5c00cba`，远端已核对。仅推进主线 A / F031 原始紧区积分；遵守用户已选的 S1 Python-first / S2 完整 Lean 数值证明后补路线。

## 源与实际目标

冻结稿为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/numerical-appendix.tex`，blob `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。F031 的 `U0=4/Θ+I1+I3,c+I3,t` 保持原式。本轮只接 `I3,c` 到原上端点 `11960259849166/10^14`；不把紧区端点当作完整 F031 或 F037。

实际 Lean 根是 `originalCompactThirdCorrection`。已有 `P4AOriginalCompactPrefix18Split.originalCompactThird_le_prefix18_add_fixed_dfs_drop18` 给出已接受前缀 `2725804391339037374 / 2^80` 加原始 `fixedRows.drop 18` 的 11290 项实际积分。原分区共 11308 叶，顺序、域、kernel 系数4、对角倍率与 Q80 不变。

## 最小剩余成本与复用

| 路线 | 尚未支付的工作 | 决策 |
|---|---|---|
| 原逐叶 Lean 数值续跑 | 大表及11290原叶的具体有限条件重放；成本高且用户已明确后补 | S2 后补，保留已接受 prefix18 |
| Local256 备用路线 | 已接受部分通用方法，但 leaf/batch 尚未完成，且需要新数值口径接入 | 保留上轮归档，不继续扩展 |
| ORIGINAL Python 数据 + 通用验收 + 固定消费者 | 复用原 trial2/完整 REPLAY/CAP_WITNESSES；新增一个 list 验收桥和一个固定 drop18 消费者 | 本轮执行 |

原 `P2OriginalCompactPrimitive2DLeaf.box_sound` 已提供实际几何、cap、z-chain、积分分析及一次外层取整的 soundness；原 ConcretePartition 和 prefix18 已提供完整域分解及前缀界。新桥仅逐行调用旧证明并求和。已有 `ClosedLeafStoredChargeAggregation` 不在最小96导入子图且仍需构造同样逐行关系；直接列表归纳成本更低。没有缺失的非平凡外部数学供应者，因此 PaperLib 审查按“项目现有证明足够即停止外部检索”处理。

原数据 `trial2.json` 的每行包括 XY、原 Q80 界与段数；CAP_WITNESSES 保存全部91193段平面和见证。通过原 SOURCE_MAP 映射到固定 DFS，不重跑旧点表或更换原始算法。实际导出/检查结果另以本轮 Python 回执为准。

## 精确有限前提

1. `hSource`：证书父矩形列表恰好等于 `(fixedRows.drop 18).map toRect`。父 rect 的 z0=z1=0；原真实 z 端点保存在 pieces。
2. `hGeometry`：原 leafGuard、完整 chain、cap/witness 条件。此项单列为有限几何义务，不伪装成数值已证明。
3. `hNumeric`：每行原 `boxCharge rect pieces ≤ upper`，不得替代为积分端点、Local256 数字或 Python 日志。
4. `hSum`：原11290行整数和为 `144428569432343675334761`。

混合总分子为 `144431295236735014372135`，即原余项总和加已接受前缀。它与冻结紧区端点的比较只需一条小型精确有理数证明。具体 Lean Row 大表常量尚未实例化；Python 数据身份与 Lean 条件消费者均需如实分别报告。

原 producer 的内部停止目标 `11947/100000` 与冻结 F031 端点不同。保留现有 prefix18 后，混合界约 `0.11947076726575`，超过该内部停止目标，但严格低于实际所需的 `11960259849166/10^14`。本轮不沿用原完整 trial2 的 `target_met=true` 描述混合界，分别记录两个比较。

## 验收与停止条件

只编译新增通用验收桥、固定原积分消费者及诊断模块。固定 Lean4.33.0-rc1 / Mathlib版本，按上轮96对象清单核哈希复用；不重编旧供应者。对新增普通对象进行 strict、独立 kernel、type/value DAG 和传递公理检查，复用既有缓存归档工具保存增量并验证恢复。

两次相同失败即先诊断，最多三种有依据的修复；不引入 axiom/sorry/admit/native_decide/unsafe。验收若通过，增加的是必要批量接入证明，仍保留四类有限前提。无条件 Lean 数值覆盖仍为18叶，余项11290；F031/F037 根闭合数为0。数据包可标 PYTHON_CERT_VERIFIED 的范围须由实际回执确定，Lean结果标 LEAN_CONDITIONAL_CERTIFICATE / LEAN_CONDITIONAL_NUMERIC，并单列尚未实例化的具体 Lean 数据。
