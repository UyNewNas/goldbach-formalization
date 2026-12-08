# F031：原 compact 积分的 leaf0 精确切分已验收

日期：2026-12-08（Asia/Shanghai）。主线 A；第一阶段仍为 `b=3/4`。
本轮固定基线为 `codex/p1a-line-a-20261130@49cebde416d435ace58cd34df31f969b82688831`。

**状态：本目录的三条原积分声明已通过严格编译、独立内核、公理及声明 type/value DAG 检查。**
它们把已验收 leaf0 接到完整的实际 compact 积分，并保留完整余域积分。
本轮新增已验收必要祖先 **3** 条，新增数值覆盖 **0**，新闭合原 F / S1 终端均为 **0**。
F031、F037 仍为 **OPEN**；旧 `F031Leaf0GlobalAssembly20261208` 四项成本候选没有因此整体获得编译验收。

## 验收的精确对象

令 `q = 1617/102400`，并定义

```text
R = compactRegion ∩ {t | q ≤ t 0}.
```

以下三条声明位于 `ImbalancedChen.P4AOriginalCompactLeaf0Split`：

| 声明 | 已验收结论 |
|---|---|
| `leaf0_region_eq_xcut` | `leafRegion leaf0 = compactRegion ∩ {t | t 0 ≤ q}` |
| `originalCompactThird_eq_leaf0_add_remainder` | `originalCompactThirdCorrection = integral(leafRegion leaf0, compactKernel) + integral(R, compactKernel)` |
| `originalCompactThird_le_leaf0_add_remainder` | `originalCompactThirdCorrection ≤ 16125661723914382 / 2^80 + integral(R, compactKernel)` |

原区域满足 `1/100 ≤ z ≤ y ≤ x`，故首片的另外三个 x/y 区间界由原域直接推出。
左右片使用同一个实际核，保留原 old-cube 门、坐标排序和 z 截点。
共同的闭面由已有 `compact_integral_closed_split` 内部的可积性和零测度证明处理。
第三条只替换一次已验收首片上界；既不需要余域积分非负，也没有假定余域已有数值上界。

## 为什么拆出最小依赖模块

旧候选 `P4AOriginalCompactLeaf0Assembly` 同时导入 D10 leaf0 和完整四项成本字典。
本轮 Slava 恢复后，D10 的实际导入检查成功，但四项成本链仍缺 5 个包装模块及其
6 个边界缓存对象。立即恢复或重编该链，会把这三条只依赖原 compact 积分的声明
与当前不必消费的成本字典绑定在一起。

本目录因此只抽出旧候选的前三步，直接引用原别名的定义体：

```lean
def actualCompactThird : ℝ :=
  OriginalThirdFiniteReserveSourceOnly.originalCompactThirdCorrection
```

这改变的是模块依赖和声明名称，命题的实际积分对象不变。
两份 `leaf0RemainderRegion` 的定义体也相同。四项实际成本消费者仍是后续接线对象：
`P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`。
本轮没有把它的历史验收、缺失缓存或旧四项接线候选改写成本轮通过。

### 编译实际发现并修正的两处问题

首次编译任务 `eb59d253525e4de6a6d09f5384264302` 暴露两处 elaboration 问题；
只读源码审查没有发现它们，不能替代实际编译。

1. `norm_num [leaf0]` 将两侧共有的 `t ∈ compactRegion` 提为蕴含前提。
   在 `constructor` 前补 `intro ht`，并按化简后的目标调整两个分支的模式。
2. 未限定的 `add_le_add_right` 没有产生所需的同加右余项类型。
   改用 `_root_.add_le_add originalLeaf0_numeric le_rfl`，明确第二个加数保持相等。

两处修正均保持上述精确命题、常数和数学推导不变，没有增加假设。

## 固定来源与已付证据复用

| 来源 | 固定身份或用途 |
|---|---|
| 当前 A 基线 | `49cebde416d435ace58cd34df31f969b82688831` |
| 旧接线候选提交 | `0342e015d83ae2f2afbec67770dc90fa1a4e64d3`；本轮只验收其中原积分的三步 |
| 1106 手稿 | `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`；`paper/release-20261106/en/numerical-appendix.tex` 的 “The upper density”；blob `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd` |
| 原公式锁定 | `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458`；`docs/FORMULA_LOCK_1106.md`；blob `58f5cad3f9285cd1b42a6d73b671b435b0ba8af6` |
| Lean | `leanprover/lean4:v4.33.0-rc1`，工具链提交 `62eed1db4d67327ec8120be05f1a1b0847d74561` |
| Mathlib | `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| Goldbach 依赖 pin | `09b97db5764ade1246bfb77206baa1b124760958` |
| 已验收首片 | `P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric`；历史证据见 `../F031Leaf0D10Reuse20261207/VALIDATION.json` |
| 原域身份 | `OriginalThirdCompactEndpointSourceOnly.originalCompactThirdCorrection_eq_literal_closed_compact` |
| 原闭切分 | `OriginalThirdCompactPartitionSourceOnly.compact_integral_closed_split` |
| 缓存工具 | 原样复用 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e` 中已有工具，未重新开发 |

本轮实际导入的项目对象为 **70 个模块、47,313,304 字节**：
其中 **69 个为复用的既有对象，1 个为本轮新编译的 Split 模块**；
验收入口 `Leaf0SplitAcceptance` 另产生 1 个新对象。
对照的 **40 项历史对象 pin 全部匹配，冲突 0**；完整选取路径和对象身份见
[IMPORT_IDENTITY.json](IMPORT_IDENTITY.json)。上述 69 个既有对象没有重新编译。
该记录区分实际导入身份与既有历史 pin，不声称所有导入都在本轮重新做过独立内核重放。

## 实际验收结果

成功任务：`2c829ef880a846d6952b1695a006adff`。命令、退出状态和日志指纹摘要见
[VALIDATION.json](VALIDATION.json)；原始完整日志保存在 [bundle/](bundle/) 归档内的
`project/SPLIT_VALIDATION.json`，其中验收入口日志为 89,366 字节。

| 验证阶段 | 对象 | 结果 | 秒 |
|---|---|---|---:|
| 严格编译 | `ImbalancedChen.P4AOriginalCompactLeaf0Split` | PASS，exit 0 | 16.575 |
| 独立内核 | 同上 | PASS，exit 0 | 10.835 |
| 验收入口严格编译 | `Leaf0SplitAcceptance` | PASS，exit 0 | 2.394 |
| 验收入口独立内核 | 同上 | PASS，exit 0 | 6.151 |

上述四阶段累计 **35.955 秒**。这是一组定向验收，不是全工程 clean build。

| 对象 | 身份 |
|---|---|
| `P4AOriginalCompactLeaf0Split.lean` | SHA256 `ab98a6ce7b8bff579d3456cb8ca74797f30093eb6f5506794aff140014ede400` |
| 对应 `.olean` | 91,968 字节；SHA256 `4a567de0a6a4633e67be71fceb8cb76b1204919ddd44d3e67f6332fb449aaeae` |

三条 theorem 分别打印的公理都仅为 `propext`、`Classical.choice`、`Quot.sound`。
实际编译声明的 type/value DAG 共 **604 个项目节点、3 个根**，项目 axiom 为 **0**。
不是用 import 名称或源码文本推测闭包；摘要见 [DAG_SUMMARY.json](DAG_SUMMARY.json)。

不等式根已核实可达原闭域积分身份、`compact_integral_closed_split`、
`coordinate_face_volume_zero`、`integrableOn_compactKernel`、
`P2OriginalCompactPrimitive2DLeaf0D10.originalLeaf0_numeric` 和
`OriginalThirdTailActualIdealSourceOnly.actual_d10_le`。
已验收 D10 首片因此实际进入新根，未由一个待证积分前提替代。

## 对象备份与恢复边界

已有缓存工具生成了实际 **191,764 字节**的增量包，含 **12 个文件**：
两个实际 `.olean`，以及源码、验收日志、声明 DAG、导入身份等证据。
manifest SHA256 为
`69035a40e45ac5ad8b52a9cf06f0eae9cc6fba08448dcd7b403d33b7acef18ca`。
具体文件见 [bundle/](bundle/)、[cache-profile.json](cache-profile.json) 和
[CHECKPOINT.json](CHECKPOINT.json)。

**这是源码、编译对象与证据的增量备份，不是完整 Lean/Mathlib/项目导入环境。**
迁移时仍须提供固定版本的共享依赖，并按对象身份检查后恢复。
该小包随本轮 Git 提交保存；本轮没有发布 GitHub Release，不把 Git 文件称为 Release 资产。

<!-- RECOVERY_STATUS_BEGIN -->
**独立目录恢复验收：`DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS`。**
任务 `262828717afb4f028b6d416491ae4540` 已成功，exit 0。
新恢复目录为 `/workspace/f031-leaf0-split-restore-20261208.zgkh1g_d`。

| 恢复阶段 | 结果 | 秒 |
|---|---|---:|
| 现有缓存工具恢复 | exit 0；安装 9 文件、复用 3 文件 | 0.336 |
| 从恢复目录实际导入 | PASS，exit 0 | 14.731 |
| 恢复对象独立内核 | PASS，exit 0 | 9.479 |

两个 `.olean` 均为恢复目录中的实际普通文件，其 SHA256 与原编译对象完全一致。
本次检查复用了现有共享导入缓存；`standalone_complete_import_archive = false`。
因此 PASS 表示增量对象在匹配依赖下恢复、导入及内核通过，不表示完整环境已被独立打包恢复。
<!-- RECOVERY_STATUS_END -->

## 剩余成本比较

| 路线 | 尚需工作与实际作用 | 本轮判断 |
|---|---|---|
| 恢复或重编四项成本链后再编旧完整接线 | 当前缺 5 个包装模块及 6 个边界缓存；总恢复与重验成本尚未知 | 后续真实四项消费者仍需要；本轮原积分三步无需先承担它 |
| 利用已存在 D10 导入对象，拆出原积分三步 | 复用 69 个既有对象；本轮四阶段定向验收累计 35.955 秒 | 已完成，取得 3 条必要祖先验收 |
| 重新计算 leaf0 或原数值表 | 重复已有首片证据，不解决余域的完整数值上界 | 继续复用原验收，未新增数值计算 |
| 对上轮 11,308 片树启动全量认证 | 仍须先验收具体叶区域身份和非平凡置换，并核对充分预算 | 当前数据见证不构成启动全量数值任务的依据 |

拆分没有创造新的数学任务；它解除的是既有三步验收对无关导入缓存的阻塞。
1106 原公式、S1/S2 目标、两份独立误差和既有已验收对象保持原义。

## 终端增量与下一必要动作

| 项目 | 本轮结果 |
|---|---|
| 活动阶段 / 根 | S1 `b=3/4`；F031 原实际四项成本，服务 F037 实际密度 |
| 轮前缺口 | 首片与左切片身份未验收；原积分精确切分及首片替换未验收；四项接线与完整余域数值界仍缺 |
| 复用供应者 | 已验收 D10 leaf0、原闭域身份、原可积性与闭切分 |
| 新验收必要进展 | 上表三条原 compact 积分声明：**3** |
| 新唯一数值覆盖 | **0**；旧 leaf0 端点不重复记为新增覆盖 |
| 轮后缺口 | 四项成本接线的缺失导入恢复与验收；具体余域树的叶区域身份及置换；余域充分数值上界；所选实际增益、独立误差及真实密度组装 |
| 新闭合原 F / S1 终端 | **0 / 0**；F031、F037 均 OPEN |
| 下一必要动作 | 利用本轮已验收精确切分，把上轮固定分割树接到同一实际余域；先验收叶身份和置换，再按实际消费者与充分预算选择必要数值认证；并补齐真实四项成本接线的可恢复依赖 |

上轮 `F031ResidualPartition20261208` 的树仍为数据检查通过，未由本轮变成 Lean 认证分区。
本轮范围仅为主线 A / F031；未增加稿外输入，也未修改 B/C 或 G19 任务。
