# F031：完整原 compact 分区与实际余域 DFS 积分和已验收

日期：2026-12-08（Asia/Shanghai）。主线 A / F031，第一阶段仍为 `b=3/4`。
本轮工作基线：`codex/p1a-line-a-20261130@da8ad3496e9f79bfffaac4ded22d6d089cae2de1`。
本目录源码、实际编译对象及回执随主线 A 证据提交保存。

**四个具体终端已通过严格编译、独立内核、公理、声明 type/value DAG、对象备份及新目录恢复检查。**
完整原 C 的 **11,308 片几何分割**已接到原实际积分；完整实际余域 R 已接到
**11,307 项 DFS 实际叶积分和**。本轮新验收必要祖先为 **4**，新增数值验收覆盖为 **0**。
新闭合原 F / S1 终端均为 **0 / 0**；F031、F037 仍 **OPEN**。

本轮没有给余域添加数值上界。完整几何覆盖、实际积分恒等式和逐叶数值认证是分别记录的验收层级。

## 固定的实际对象与四个具体终端

本轮沿用 `OriginalThirdCompactPartitionSourceOnly.compactRegion`，记为 C。
它保留原 old-cube 门、z 截点和坐标顺序，对应的字面约束为

```text
1/100 ≤ z ≤ y ≤ x ≤ 19/96,
x + y + 3z ≤ 299/500.
```

核函数仍是原 `compactKernel`：

```lean
actualExtendedThirdOrderedKernel 0 (t 0) (t 1) (t 2)
```

完整 compact 量使用原
`OriginalThirdFiniteReserveSourceOnly.originalCompactThirdCorrection`。
它与四项成本字典中的 `actualCompactThird` 定义相同。
取原首片截点 `q = 1617/102400`，实际余域为已验收 split 模块中的

```text
R = leaf0RemainderRegion = C ∩ {t | q ≤ t 0}.
```

以下四个已验收声明位于 `ImbalancedChen.P4AOriginalCompactConcretePartition`。
它们没有待补的几何前提、余域数值上界前提或自然行序置换前提。

| 具体声明 | 已验收结论 |
|---|---|
| `fixed_closedLeaves` | `closedLeaves fixedTree compactRegion = fixedRows.map (fun b => leafRegion (toRect b))` |
| `originalCompactThird_eq_fixed_dfs_integrals` | `originalCompactThirdCorrection = (fixedRows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum` |
| `leaf0Remainder_eq_fixed_dfs_tail` | `(∫ t in leaf0RemainderRegion, compactKernel t) = (fixedTailRows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum` |
| `originalCompactThird_le_leaf0_add_fixed_dfs_tail` | `originalCompactThirdCorrection ≤ q80 16125661723914382 + (fixedTailRows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum` |

`q80 z = (z : ℝ) / (2 : ℝ)^80`。最后一条只使用旧验收 leaf0 的
`16125661723914382/2^80` 上界；全部 tail 项仍为同一个实际核的积分。
原候选收费表、原 quoted compact 端点和 Python 数值结果没有充当新的已证上界。

首片保留在 `fixedRows` 的第一个构造子中。
`firstBounds_leafRegion` 将首片的四个 XY 整数绑定到旧 `leafRegion leaf0`；
余域等式将全域 DFS 积分等式与旧验收的 leaf0 精确切分等式比较，消去同一个实际首片积分。
这里没有相减两个积分上界，也没有增加余域非负假设。

## 同一分区的有界证明组织

固定见证使用项目已有 `ClosedCutTree`。所有区域始终与原 C 相交；
闭分割的公共面允许重叠，积分汇总沿用既有可积性和零测度证明。
本轮把原树按完整子树划成 61 块，再用原来的上层 60 个切分连接。

| 固定数据 / 组织项 | 结果 |
|---|---:|
| 二叉闭切分见证的 split 总数 | 11,307 |
| 完整原 C 的几何叶数 | 11,308 |
| 最大树深度 | 18 |
| 完整子树块数 | 61 |
| 每块叶数 | 3–256 |
| 块内 literal split | 11,247 |
| 上层原 split 连接 | 60 |
| 显式四整数块/连接边界 | 121 |
| 首块 / 首个原行 ID | 229 / 0 |
| 实际余域 tail 积分项数 | 11,307 |

这里的 11,307 是**固定二叉见证的 split 数**，不与原生产者含三分支的内部节点计数混用。

每块 `paths_<ref>` 用普通 `decide` 检查最多 256 叶的路径/字面坐标等式。
上层 `join_paths` 只检查两个四整数边界，再用
`congrArg₂ List.append` 接上已证明的左右孩子，不重新归约整张路径表。
长度由孩子长度和 `List.length_append` 汇总，轴合法性由孩子结果连接。
最终 `fixedTree := tree_11306`，`fixedRows := rows_11306`，
`fixedTailRows := fixedRows.tail`。

独立来源审计实际确认：展开所有块引用后，完整树 token 与原单文件 literal 完全一致；
所有 DFS 行坐标也完全一致。块化仅改变证明组织，没有改变 C、树、切点、原行或顺序。
此来源检查与 Lean 的有限路径证明、实际积分证明分别留有证据。

### DFS 顺序与自然行序

原见证的 DFS 顺序不是 trial2 的自然行序，前 12 个原行 ID 为

```text
0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11.
```

四个终端从头到尾使用固定 DFS 列表。
**自然行序置换未通过 Lean 验收，也未用于本轮证明。**
它不是本轮几何恒等式的剩余前提；实际后续消费者需要自然行序时，再提供对应接线。

`fixedRows` 由原坐标 literal 构成的块列表按原左右顺序 append 而来，
没有定义为 `pathBounds` 的计算结果；因此 `fixed_pathBounds` 不是同一定义的自反包装。
首块明确为 `firstBounds :: tailRows_229`，`fixedRows_head_cons` 只展开根部左脊及第一个 cons。
`fixedTailRows` 删除的是已绑定的首项 row0。

### 规范化与 z 占位的边界

整数路径规范化为

```text
(x0,x1,y0,y1) → (max(x0,y0),x1,y0,min(y1,x1)).
```

这精确使用 C 中已有的 `y ≤ x`，没有在整个外接矩形空间中新增顺序假设。
`toRect` 将四个整数除以固定 `DEN=805306368000`，z 字段填 `0, 0`。
这些占位只用于**不读取 z 字段的 `leafRegion`**。
证明的是区域相同，不是整个 `Rect` 与原数值记录相等；本轮不据此声称零高数值盒、
z-chain、`leafGuard` 或 `boxCharge` 数值证书已验收。

## 固定来源与身份层级

原候选归档固定读取自
`UyNewNas/goldbach-formalization@0342e015d83ae2f2afbec67770dc90fa1a4e64d3`：

```text
verification/p1a-line-a-20261130/evidence/
F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz
```

原二叉见证为 `../F031ResidualPartition20261208/closed-cut-tree.json.gz`。
生成器只读取原 trial2 的四个 XY 整数，没有重算候选收费或数值积分。

| 对象 | SHA256 |
|---|---|
| 原候选归档 | `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989` |
| 原 `trial2.json` | `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf` |
| 固定二叉见证 gzip | `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31` |
| `P4AOriginalCompactConcretePartition.lean` | `f3b4e883b54a153b7676271c83e6c6120671520460afe12a2bea7bd7eab62801`；1,118,258 字节 |
| `build_concrete_partition.py` | `8e01f7ebeaf29a3bfbf96995c8ef063f5866abbfa535ffaee13c91953c611fdd`；与现场生成器原字节相同 |
| 对应生成元数据 | `a3e0840b052055a7514cb3f6b959f8e21976f00f389069114145e5c1dcb1335d` |

DFS 原行 ID 指纹为
`186a0518d532cff0c1aae82fddc3112051ad6bebfd0e8f099d558266f531d4bb`；
DFS 四坐标列表指纹为
`cc4f415c5c58138ecf445439c5f06f870973efdaa7456abb498d1abda7acbdbd`。

[SOURCE_AUDIT.json](SOURCE_AUDIT.json) 的状态仍明确为
**`SOURCE_BINDING_AUDIT_ONLY / PASS`**。
独立脚本未调用生成器，而是解析实际 Lean literal、读取固定 Git 归档、逐节点对照原树，
保留原始路径半空间到终端才规范化，并逐项核对原 trial2 坐标。
原行 ID 的无遗漏和唯一性属于这个 Python 来源审计，不能改称 Lean 自然行序置换证明。
Lean 验收消费的是确切 literal 的有限路径等式及原实际积分供应者。

[audit_source_at_run.py](audit_source_at_run.py) 保留现场原文和绝对路径，供审查当时执行逻辑；
它不是换目录后可直接运行的通用 CLI。生成器及其固定输入信息分别见
[build_concrete_partition.py](build_concrete_partition.py) 和 [SOURCE_MAP.json](SOURCE_MAP.json)。

冻结稿仍为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
`paper/release-20261106/en/numerical-appendix.tex`，blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
原公式锚仍为 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的
`docs/FORMULA_LOCK_1106.md`，blob `58f5cad3f9285cd1b42a6d73b671b435b0ba8af6`。
本轮没有改变这些公式或增加稿外输入。

## 实际编译、内核与声明审计

完整任务 `f8c5c8ffdc824e12a02ccf4a50640b17` 的四个阶段全部 PASS，累计 **106.459 秒**。
命令、退出状态和日志指纹摘要见 [VALIDATION.json](VALIDATION.json)。
原始完整日志保存在 bundle 归档内 `project/CONCRETE_CHUNKED_VALIDATION_RAW.json`，
各失败及 pilot 尝试也保留各自的 JSON 记录；摘要不代替原始完整日志。

| 阶段 | 结果 | 秒 | maxRSS（KiB） |
|---|---|---:|---:|
| 完整 Concrete 严格编译 | PASS，exit 0 | 72.134 | 5,751,532 |
| 完整 Concrete 独立内核 | PASS，exit 0 | 25.216 | 4,528,332 |
| 四根 Acceptance 严格编译 | PASS，exit 0 | 2.862 | 4,609,788 |
| Acceptance 独立内核 | PASS，exit 0 | 6.247 | 4,103,424 |

| 实际源码 / 对象 | 大小及 SHA256 |
|---|---|
| Concrete `.olean` | 34,564,336 字节；`3b9173403bb73bdfb73772c7ee47465b82d0471d6a4f1874b0be556c4ba6c00a` |
| `ConcretePartitionAcceptance.lean` | `05bc360a5ab95507b29dfca60fe5a853bb875faaa8e05ead96b89d56e85f512b` |
| Acceptance `.olean` | 3,480 字节；`b934c415aac450263fda6224d65771dcfb38495e3f0a7503d7d321318e66dfb4` |

四个主根的实际公理打印均为
`[propext, Classical.choice, Quot.sound]`。
有限证书 `fixed_xyCuts`、`fixed_pathBounds` 的公理均仅为 `[propext]`。

实际 type/value 声明 DAG 为 **1,294 个项目节点、4 个根、0 个项目 axiom**；
全部 **13 个 required-reachable 检查均为 true**。
其中包含固定轴/路径证书、原 `integral_eq_sum_closedLeaves`、闭切分、公共面零测度、
实际核可积性、原 compact 域身份、旧 leaf0 精确切分，以及 D10 数值根和 `actual_d10_le`。
这不是由源码 import 或声明数量推测的闭包。
摘要和完整图分别见 [DAG_SUMMARY.json](DAG_SUMMARY.json) 与
[declaration-dag.json.gz](declaration-dag.json.gz)。

本轮最终根的实际项目模块集合为 **74 个、82,387,352 字节**：
**70 个旧 pin 全部匹配、冲突 0，另有 4 个新主模块**。
Acceptance 另产生 1 个对象，两个 benchmark 各产生 1 个对象，共 **7 个新编译对象**。
两个 pilot 不被最终根导入，不把 pilot 数据重复算入完整几何覆盖。
逐对象身份见 [IMPORT_IDENTITY.json](IMPORT_IDENTITY.json)。

## 实际对象归档与新目录恢复

本轮原样复用缓存工具提交
`aa43d92eeedb77234f4ab1a4be7aad9dab27341e`，没有重新开发缓存工具。
实际增量备份包含 **55 个文件、40,865,634 字节未压缩内容**，包括 7 个编译对象及源码、原始日志和证据。
归档按 **1 MiB 分为 11 片**；bundle 连同 manifest、`SHA256SUMS` 共 **11,016,703 字节**。
manifest SHA256：

```text
b22e3986127e2786150c8bac57e6b09fa57c2346b1a01f6f9d9069dab5cc8713
```

实际文件和配置见 [bundle/](bundle/)、[cache-profile.json](cache-profile.json) 与
[CHECKPOINT.json](CHECKPOINT.json)。这些是随 Git 证据提交保存的实际文件，**不是 GitHub Release 资产**。

恢复任务 `fe50f30404ec4a879ec2e6723ca345d8` 在新目录
`/workspace/f031-concrete-partition-restore-20261208._8p_guln` 完成：

| 恢复阶段 | 结果 | 秒 |
|---|---|---:|
| 现有缓存工具恢复 | PASS；安装 52 文件、复用 3 文件 | 0.586 |
| 从恢复目录实际导入 | PASS | 17.315 |
| 恢复 Concrete 对象独立内核 | PASS | 22.974 |
| 恢复 Acceptance 对象独立内核 | PASS | 6.150 |

7 个对象均为恢复目录中的实际普通文件，SHA256 全部与原编译对象一致；
74 个实际项目模块的导入身份也全部匹配。
恢复继续借用原固定版本的共享依赖，**这是一份已验证恢复的增量包，不是完整独立 Lean/Mathlib/项目环境**。
恢复结果不被表述为把整个依赖闭包从本包独立重建。

## 保留的失败记录与有界 pilot

失败不计作必要祖先、覆盖或端点验收；相关源码、任务状态和日志与成功回执同时保留。

| 尝试 | 实际结果 |
|---|---|
| 原单文件完整归约 | 任务 `135e5a374fae49988a27e9fd3fd077c4` 被终止，exit **137**，约 **131.72 秒**，stdout 为空；第一阶段尚未写出 receipt，未取得可验收对象 |
| 两块连接 pilot 第一次 | `join_xy` 的 Boolean 合取缺少整体括号；`List.length_append` 参数为 implicit，原显式调用错误 |
| 两块连接 pilot 第二次 | `Bool.and_eq_true.mpr` 为未知 constant；移除该 API 依赖 |
| 两块连接 pilot 第三次 | 改写三条已知等式后仅剩 `(true && (true && true)) = true`；增加普通 `decide` 关闭此封闭 Boolean 目标 |

exit 137 与空输出只支持该次编译被终止、未验收的结论，不虚构阶段 receipt 或确定资源根因。
最终 helper 的命题保持不变；来源审计每次读取实际新字节，并重新核对全部块、坐标和上层连接。
旧单文件和中间版本报告保留，不用后续成功覆盖旧失败。

两块连接最终 pilot 的任务为 `906261633c7b41c8a56d209b472bd11f`：

| 阶段 | 结果 | 秒 | maxRSS（KiB） |
|---|---|---:|---:|
| JoinPilot 严格编译 | PASS | 16.064 | 4,665,980 |
| JoinPilot 独立内核 | PASS | 10.184 | 4,139,124 |

pilot 源码 SHA256 为
`0bd9a8e5c77db39aec00506c5d4a9285f3d1255c0d97a6657c238535f529e85a`；
`.olean` 为 1,419,960 字节，SHA256 为
`333f5a9d763edb75317b53611a60bf8edcd73954f2b78c585c58164ee8f21af2`。
该 pilot 用于验证代表性上层连接，完整 61 块及四根另有上述完整验收。

## 复用成本与终端增量

| 路线 | 对实际缺口的作用 | 实际成本 / 决策 |
|---|---|---|
| 单文件整表普通归约 | 表达同一几何目标，但该实现未完成 | exit 137，131.72 秒，无阶段 receipt；不计验收 |
| 原树 61 块有限路径证书及 60 个证明连接 | 供应固定原 C 到实际叶积分和的消费者 | 代表性连接通过后，完整四阶段 106.459 秒；公理/DAG、归档及恢复也已通过 |
| 先恢复自然行序置换 | 本轮实际消费者均使用 DFS，不是当前必要前提 | 未验收、未使用，本轮不继续增加排序归约成本 |
| 重算旧 leaf0 或完整数值网格 | 不解决本轮几何接线，且重复首片已付成本 | 复用旧 leaf0；新增数值认证数 0 |

既有 `ClosedCutTree`、闭面零测度、可积性、全树积分恒等式和 leaf0 证明保持原职责。
本轮完成其固定实际输入与消费者接线，没有增加通用分区框架或新的数学范围。

| 终端增量 | 本轮结果 |
|---|---|
| 活动阶段 / 根 | 主线 A，S1 `b=3/4`；F031 原实际成本，服务 F037 真实密度 |
| 轮前实际缺口 | 完整固定树与原叶区域的 Lean 身份；全域和真实余域的具体叶积分和；余域充分数值上界；四项成本接线 |
| 复用供应者 | 原实际 C/核、已有闭分割与全树积分定理、旧 leaf0 精确切分及 D10 首片上界 |
| 新验收必要祖先 | **4 个具体终端**；编译、内核、公理/DAG及恢复均通过 |
| 完整原 C 几何覆盖 | **11,308 叶** |
| 实际 R 的 DFS 积分和 | **11,307 项**，均保留为真实积分 |
| 新数值验收覆盖 | **0**；旧 leaf0 不重复计数 |
| 新闭合原 F / S1 终端 | **0 / 0** |
| F031 / F037 | **OPEN / OPEN** |
| 验收后的实际缺口 | 同一真实余域的充分定向数值上界及其叶证书汇总；实际四项成本接线的缺失依赖恢复与验收；所选真实增益、独立误差预算和真实密度组装 |

下一必要动作是针对同一 DFS 叶区域，选择满足实际消费者预算的必要数值供应者并完成真实余域上界，
同时接回真实四项成本消费者。完整行数本身不构成启动全量数值任务的理由。
本轮几何结果不表示四项成本数值界或 hUpper 已闭合。

本轮未改变 1106 原公式、S1/S2 数学目标或两份独立误差，未修改 B/C 或 G19 任务。
