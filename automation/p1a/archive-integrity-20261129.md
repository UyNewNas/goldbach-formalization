# P1.4 原始第五层归档：外部逐行一致性验收

- 验收日期：2026-11-29
- 只读源分支：`chatgpt/p1-4-rawbox-acceptance-20261125`
- 运行分支：`audit/p1a-archive-integrity-20261129`
- GitHub Actions 运行：[46220429970](https://github.com/UyNewNas/goldbach-formalization/actions/runs/46220429970)（**success**）
- 工作流：`.github/workflows/p1a-archive-integrity.yml`
- 机器可读产物：运行中的 `p1a-original-archive-integrity` artifact，包含全部 143 个分块的原始字节 SHA-256。

## 已验证的准确范围

| 项目 | 检验结果 |
| --- | --- |
| `cells.npy` 类型和形状 | little-endian int64，292633 × 10，C order |
| `cells.npy` SHA-256 | `d6c59992f3f89d7ff30ad5b02e3f95f0d15205ed3446961862c0f126298f17b7` |
| `columns.npy` SHA-256 | `a8fc698c2e186ad4da7c757902cb286551aaa97266a03321ebb054368659381e` |
| 143 个原始 Lean 字面量数据块 | 完整读取，全部 292633 行，逐行 10 个 signed64 字段相等 |
| 数据块范围 | block 000–141 每块 2048 行，block 142 为 1817 行 |
| 逐行原始顺序 | 保留且验证相等 |
| 基础几何 `grid=400, mask≥0, lo[k]≥1, lo[0]≤77` | 0 行失败 |
| 完全重复的十列数据行 | 0 行 |
| mask=17 | 111507 行 |
| mask=18 | 61477 行 |
| mask=22 | 4418 行 |
| mask=26 | 33158 行 |
| mask=28 | 82073 行 |

## 信任边界：**proof_credit = 0**

该工作流由 Python 标准库在 GitHub Actions 中读取仓库原始字节并与 143 个 Lean 文本字面量块比较。验证了外部原数据与当前字面量源码逐行一致，**并未产生 Lean 内核可接受的原字节同一定理**。

特别是：原十列并不包含动态 Q3/Q4 parent、原始 `e/chi/omega`、实际 mesh、完整 Full87 owner/action 策略、分布许可证或 signed gain 证书。本验收不能直接认定这些量已恢复或已完成数学证明。不能把 `baseGeometry` 全行通过等同于 `gateCheck` 和 Full87 所有条件通过。

## 当前仍未闭合

1. 逐行认证如何以项目允许的证明边界接入 Lean；SHA 常量本身不是 Lean 数学证明。
2. `P1HistoricalFifthIndexedOwnerArchive.lean` 仍缺同源的可重放内核验收。现有编译反馈为 recursion-depth 错误和较高内存需求，固定 `Fin 292633` 改造目前仅是未编译候选。
3. 实际动态 Q3/Q4 与完整 Full87 owner/策略的同源证明。
4. 真正的 signed gain、实际均值及两项独立误差 reserve。
5. 将同一认证数据和系数实例交付 P1.5/P2.8/P4/P5。

此文件只保存真实范围的验收证据，不改变任何 P1 节点状态。
