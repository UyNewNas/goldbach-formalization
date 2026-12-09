# F031 ORIGINAL Python 证书：条件 Lean 验收

本检查点完成了 **原始 Python 证书 → 通用 Lean 验收 → 原始 compact 实际积分** 的条件接线。**具体 Lean `rows` 常量尚未实例化，`hSource / hGeometry / hNumeric / hSum` 四项前提均未在 Lean 中解除。** 这不是无条件数值端点，也不是整个 F031 或 F037 的闭合。

恢复时先读 [VALIDATION.json](VALIDATION.json)、[CHECKPOINT.json](CHECKPOINT.json)，再读 [NEXT_ACTION.md](NEXT_ACTION.md)。源码在 [lean/](lean/)，证书与导出记录在 [python/](python/)，审核材料在 [audit/](audit/)；最终回执、源码和缓存增量已收齐，并完成传输哈希与本地归档核对。发布目标为 `codex/p1a-line-a-20261130`；远端提交及本地来源提交的对应关系见上级 [F031_PUBLICATION.json](../../F031_PUBLICATION.json)。

## 已验证内容

| 层次 | 本轮结果 |
| --- | --- |
| Python 原证书 | 完整剩余 **11290 行、91161 个 z 分段**的数据导出及审核已完成 |
| 历史数值证据 | 复用匹配的历史完整 `REPLAY`；本轮没有重跑该完整数值重放 |
| 当前有限导出 | **9.344582 秒，exit 0**；从仓库交付路径运行，与历史 REPLAY 成本分开记录 |
| Lean 模块 | **2 个数学模块 + 1 个诊断模块**，strict/kernel 均 PASS |
| 验证耗时 | **6 阶段，共 42.087 秒** |
| 传递依赖审计 | DAG **1992 节点 / 6 个验收根 / 0 项目公理 / 0 禁边** |
| 既有依赖 | **96 个旧 imports 精确哈希复用，0 重编** |
| 新对象恢复 | **3 个新对象**已归档，新目录恢复及导入检查 PASS |

缓存 manifest SHA256：`7f1a84c8d14f5b55f6a79b07141cc9d84f46081fca73bef0fb81a37d6ca824f6`。

归档是**借用 96 个旧对象的增量包**，不是独立完整环境。恢复时必须满足 CHECKPOINT 所列工具链、依赖和对象身份条件，不能仅凭新对象包声称环境完整。

## 条件定理接到哪里

数学源码为：

- [P2OriginalCompactOriginalCertificateAcceptance.lean](lean/ImbalancedChen/P2OriginalCompactOriginalCertificateAcceptance.lean)：复用原始 `Leaf.box_sound`，从原叶的几何与整数界推出实际积分界，再作有限列表求和。
- [P4AOriginalCompactCertificateConsumer.lean](lean/ImbalancedChen/P4AOriginalCompactCertificateConsumer.lean)：将该列表精确绑定完整 `fixedRows.drop 18`，保留已接受 prefix18 一次，接到冻结 compact 端点。

新的条件验收根是 `ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_frozen_compact_upper`。四项公开前提分别要求：完整规范六字段矩形列表与原 DFS `drop 18` 一致；原 `leafGuard/chain/cap` 成立；每行原始 `boxCharge` 不超过证书整数；证书整数和等于指定值。父矩形的 `z0=z1=0` 与 `toRect` 一致，原真实 z 分段保存在 `pieces`。

| 固定量 | 整数或精确有理数 |
| --- | --- |
| 已接受 prefix18 的 Q80 分子 | `2725804391339037374` |
| 原始剩余 11290 行分子和 | `144428569432343675334761` |
| prefix18 加原余项的混合分子 | `144431295236735014372135` |
| 冻结 compact 上端点 | `11960259849166 / 100000000000000` |

Lean 已验证混合分子除以 `2^80` **严格小于冻结 compact 上端点**。混合界未通过旧 producer 的内部停止目标 **0.11947**；不能把旧完整 trial2 的 `target_met` 状态套在本混合界上。

## 接受边界

本包按 **Python 数值证据 + `LEAN_CONDITIONAL_CERTIFICATE`** 交付；同时保留政策标签 `LEAN_CONDITIONAL_NUMERIC` 并列明全部四项前提；strict、kernel 和依赖审计通过的是上述条件定理，不是四项具体前提已经成立。不能简写为“只差数值”：来源实例化、几何、数值和总和四项 Lean 义务都仍公开。

已接受实际前缀仍为 **18**，实际余积分仍为 **11290**；不登记新的无条件数值覆盖。F031/F037 仍 **OPEN/OPEN**，F/S1 主根闭合仍为 **0/0**。原域、核系数 **4**、Q80、两份独立误差 reserves 和主线 A 范围不变；其他实际成本、增益与尾项未由本 compact 条件定理解除。

## 运行与恢复入口

在本证据目录运行以下命令可检查增量包内容；该命令只做归档身份检查：

```bash
python3 tools/lean_cache.py inspect --bundle cache-bundle --manifest-sha256 7f1a84c8d14f5b55f6a79b07141cc9d84f46081fca73bef0fb81a37d6ca824f6
```

Python 导出入口为 `python/export_original_certificate.py`：可自动发现所在 Git 仓库，也支持 `--repo PATH`；默认输出到脚本目录，支持 `--output PATH`。实际命令、原始输入 pin 和精确输出哈希见 [python/EXPORT_RECEIPT.json](python/EXPORT_RECEIPT.json) 与 [python/README.md](python/README.md)。本次路径修复后的两个数据包、预算和输入 pin 均与修复前逐字节一致；旧脚本与旧回执保留在 `python/history/`。

[STATUS.json](STATUS.json) 汇总当前接受边界；[TASK_LEDGER.json](TASK_LEDGER.json) 区分失败尝试、最终验收、归档恢复和外部 Python 导出；[FILE_MANIFEST.json](FILE_MANIFEST.json) 绑定本目录各文件。首次失败仅为 `List.mem_cons_self` 的隐式参数调用错误，已保留原始失败日志；接受状态由第二次编译及最终依赖审查给出。
