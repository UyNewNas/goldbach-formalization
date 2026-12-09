# 主线 A / F031：下次恢复入口

## 当前决定

用户已明确要求：**先把当前完成的成果上传 GitHub 并保存恢复记录，优先最快路线。** 本检查点完成必要归档核验后上传，不再增加证明任务。 该授权取代先前“尚未授权新上传”的状态；是否实际上传成功仍以本轮发布回执和远端提交为准。

下次主路线采用 **Python 生成 ORIGINAL 冻结证书数据 → 复用现有通用 Lean 验收定理 → 接入原始实际积分**。暂缓完整大表的 Lean 求值、恢复或重认证；其尚未支付的有限数值性质必须作为具名、显式的定理参数保留。Python 的 `true`、JSON 数字或日志不能充当 Lean 证明，也不引入新公理。

## 已完成状态与范围

- 基线提交：`7a3c133327281576f7c12bbdbff1cce2abe9314f`，已接受 prefix18；本轮新成果及验证记录由发布包接续保存。
- 本轮 **8 个已接受证明模块（7 个 Local256 模块与 1 个原块聚合模块）**作为可复用备份保留。16 单元 pilot 已连接 `[2,33/16]` 上实际 `fbar` 的直接区间积分，复用已有 1024 行点数据；它不是新的物理域叶覆盖。
- 原始 ref443 的 **187 叶几何聚合已接受**，DFS 区间为 `[260,447)`，全部位于 `fixedRows.drop 18`；其数值界尚未解除，**新增实际数值覆盖仍为 0**。
- prefix18 的界仍为 `2725804391339037374 / 2^80`，实际余项仍有 **11290** 个。F031/F037 仍 OPEN，F/S1 根闭合仍为 0/0。
- 原始 compact 区域、核系数 **4**、Q80、两个误差 reserve、S1/S2 划分和稿内/稿外边界不变；不转向 B/C/G19 或外部定理工程。

## 恢复时先核对的冻结输入

所有路径均相对于仓库；证据根目录为 `verification/p1a-line-a-20261130/evidence/`。

| 输入 | 精确 SHA256 |
| --- | --- |
| `F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz` | `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989` |
| 归档中的 `trial2.json`（11308 叶） | `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf` |
| 归档中的 `certify_compact_2d.py` | `fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c` |
| 原始切分树，root `11306` | `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31` |
| `F031ConcretePartitionAcceptance20261208/SOURCE_MAP.json` | `a3e0840b052055a7514cb3f6b959f8e21976f00f389069114145e5c1dcb1335d` |
| 同目录 `P4AOriginalCompactConcretePartition.lean` | `f3b4e883b54a153b7676271c83e6c6120671520460afe12a2bea7bd7eab62801` |
| `F031LeafAggregation20261207/P2OriginalCompactPrimitive2DLeaf.lean` | `d6a444fbd3619b2f303a169e53b804749889694e664ce344666cd6ce7faa9d62` |

树的坐标分母固定为 `805306368000`。`fixedRows` 是该树的实际 DFS 顺序；不可按原始行 ID 大小重排。已接受的前 18 个原始 ID 为 `[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54,15]`。

## 下一步最快的具体工作（本轮不执行）

先做**一份 ORIGINAL 批量证书清单与一个有限前提验收接口**，复用 `P2OriginalCompactPrimitive2DLeaf.box_sound`、已有 `regionBounds_eq_leafRegion_toRect`、`originalCompactThird_eq_fixed_dfs_integrals`，以及 prefix18 的 `originalCompactThird_eq_prefix18_add_fixed_dfs_drop18`。不再逐叶新建 prefix19、prefix20，也不先重建原始点递推或整棵树。

Python 只负责从上述冻结输入导出每行的原始 ID、DFS 位置、矩形、cap/witness、z 分段、Q80 数值界及批量和；第一份可核批可直接取现有 ref443 的 187 行，同一接口随后覆盖 `fixedRows.drop 18`。输出必须绑定冻结哈希和确切行列表。

拟议验收接口应显式列出下列**有限前提**；以下名称仅为下一步接口建议，尚未声明或证明：

1. `hSource`：证书的矩形投影恰好等于目标实际 `fixedRows` 切片，保存原始顺序、覆盖和无重复条件。
2. `hGeometry`：每行满足原始 `leafGuard`，非空 z 范围由原始 `chain` 覆盖，包含原 cap/witness 检查；不以 Python 检查结果直接消去该参数。
3. `hNumeric`：每行**原始** `boxCharge R pieces ≤ certifiedQ80Upper`，数值表达式必须绑定原始解释器；不能拿 Local256 数字代替 ORIGINAL `boxCharge`。
4. `hSum`：这些有向整数界的有限和不超过给定批量预算。

验收证明只需用原始 `box_sound` 将逐行整数界接到实际 `∫ compactKernel`，再复用已有树/列表积分等式求和。大表数值证明暂缓时，`hNumeric` 仍是公开参数；可以先得到条件验收定理，不能据此登记新的无条件积分端点。以后用 Lean 内核可检查的有限数据/检查器证据逐批解除这些参数。

## 恢复时的判定标准

分别记录“Python 证书数据已输出”“条件 Lean 验收接口已通过”“有限前提已由 Lean 证明”“实际数值覆盖已增加”。只有最后两项连同 strict/kernel/DAG/axiom/import 身份证据闭合后，才能减少 11290 实际余项或登记新的端点。若批量求值仍需要缺失的完整 reader，保留精确的有限义务与数据清单，不扩展缓存搜索或重跑全部旧点证明。

本轮到此仅完成必要的发布核验、保存与上传；不生成上述新批量，也不增加新的数学证明。
