# 内部代号、Lean 模块与证明职责对照

供项目维护和交接使用。对外以主分支 README 的自然语言为准。本表整理公开归档中已有的命名，不扩大验收范围，也不要求重命名 Lean 模块。

## 项目和证书代号

| 代号 | 含义 | 验收边界 |
| --- | --- | --- |
| S1 | 原始未配对的 $b=3/4$ 核验范围；证明目标是充分大偶数上 $D_{3/4}(N)\ge H_N/1000$ | 关键 Lean 推导、源数学独立核查及精确 Python 证书的混合验收。不覆盖更紧指数或原稿更强的计数下界。 |
| S2 | 冻结稿附录 E 的有限筛法反馈算子混合验收：单步、双步有号权、正标记族同一总水平、Buchstab 传递、有限种子与递推。 | 核心整数恒等式 Lean 核验；源数学接口及数值证书按混合标准审查。不是全部解析筛法的内核证明。 |
| S3 | 冻结稿定理 1.2 的一般计数下界，固定 $1/2<b<1$；原始 $c,K$、两条实际计数界与最终相减。 | 两条解析计数界仍为 Lean 显式输入，混合验收已核查源数学与精确数值证据；历史档案未全量重放。 |
| SOURCE_CLOSED | 上述范围内，内部独立核查确认源数学证明链闭合 | 不表示外部同行评审，也不表示所有解析输入均已在 Lean 内核中实例化。 |
| S1_HYBRID_ACCEPTED | 上述范围的混合交付签收 | 不是独立的全 Lean 无条件定理。 |
| F031 | 冻结蓝图中坏半素数上界的基础成本模块：$4/\Theta$、第一积分、第三积分紧区与尾部 | 独立完成精确 Python 证书与必要 Lean 连接；不等于完整坏层上界或全部节省项验收。 |
| F043 | 真实权的有限有号组装；按实际行重数和系数连接到频率项与余项 | 本次只收录该组装所需的有限恒等式，不代表整条解析误差链均已内核闭合。 |
| F075 | 起始计数的实际原权、切点与有号主项接口 | 仅以 `S1ActualStartsWarm30` 等模块覆盖到的实际条件和推导为准。 |
| F079 / F082 | 标记弱切点、最小素因子条带及有关 Buchstab 传递的旧蓝图交叉引用 | 旧编号用于索引。实际代码检查明确的弱切点分解和上下界传递，不把整条历史编号记为核验。 |
| P5 / Warm30 | P5 是历史蓝图中的陈氏计数下界部件；Warm30 是原起始模块的构建上下文标记 | 不是数学条件或证明状态；文件名保留是为了兼容导入路径。 |

## 七个装配模块

| 模块 | 实际职责 |
| --- | --- |
| [`P5S1UnpairedEventualAssembly`](https://github.com/UyNewNas/goldbach-formalization/blob/5adcb218c220288af734b38664674a24e7deb8fb/ImbalancedChen/P5S1UnpairedEventualAssembly.lean) | 用八组真实计数的有向上下界装配陈氏总量下界；两个预算分别支付密度逼近和系数实现。 |
| [`P5S1ActualMarkedCutoff`](https://github.com/UyNewNas/goldbach-formalization/blob/5adcb218c220288af734b38664674a24e7deb8fb/ImbalancedChen/P5S1ActualMarkedCutoff.lean) | 把弱切点之差精确分割为最小素因子条带，并按真实子商筛分组。 |
| [`S1ActualStartsWarm30`](https://github.com/UyNewNas/goldbach-formalization/blob/5adcb218c220288af734b38664674a24e7deb8fb/ImbalancedChen/S1ActualStartsWarm30.lean) | 核对实际起始项；分离单位进程项、总均值和有号修正，并把有号修正接入实际计数。 |
| [`P5S1ActualLowerBuchstab`](https://github.com/UyNewNas/goldbach-formalization/blob/5adcb218c220288af734b38664674a24e7deb8fb/ImbalancedChen/P5S1ActualLowerBuchstab.lean) | 同一物理总量下，使用上一代的上界得到下界方向的 Buchstab 传递。 |
| [`P5S1ActualUpperBuchstab`](https://github.com/UyNewNas/goldbach-formalization/blob/5adcb218c220288af734b38664674a24e7deb8fb/ImbalancedChen/P5S1ActualUpperBuchstab.lean) | 互补方向：使用上一代的下界得到上界方向的传递；保留有效边界。 |
| [`S1F043FiniteSignedPhysicalAssembly`](https://github.com/UyNewNas/goldbach-formalization/blob/5adcb218c220288af734b38664674a24e7deb8fb/ImbalancedChen/S1F043FiniteSignedPhysicalAssembly.lean) | 将有号张量项按真实行键聚合，验证加权行和的等式，并拆成频率项与余项。 |
| [`S1LiteralThreeQuartersTerminal`](https://github.com/UyNewNas/goldbach-formalization/blob/5adcb218c220288af734b38664674a24e7deb8fb/ImbalancedChen/S1LiteralThreeQuartersTerminal.lean) | 从八组陈氏计数约束及同一筛权参数下的坏层上界，结合精确预算和余量，推出最终计数下界。 |

[`ImbalancedChen.S1`](https://github.com/UyNewNas/goldbach-formalization/blob/5adcb218c220288af734b38664674a24e7deb8fb/ImbalancedChen/S1.lean) 聚合以上模块，供查阅和构建；六个辅助模块并非都直接位于终端定理的证明依赖图中。

## 终端量和输入

- `D12` 是实际陈氏总计数；`RealB b N` 是阈值为 $b$ 的坏半素数计数；`RealDb b N` 是最终计数；`singularNormalization N` 对应 $H_N$。
- `emptyDeletion` 表示不删任何选择器。`LowerActual` / `UpperActual` 量化所有充分大的偶数，且允许任意正误差；它们不是平均中心的估计。
- `signedEndpoint` 的账式为 `start + l5 + l6 - u34 - 2*u7 - u8 - u9 - u1011`。起始项已含 3:1 系数；不要再额外加权。`cCheap` 是未配对方案的陈氏下界系数，`q4` 是 $b=3/4$ 坏层系数的有理上界，`baseReserve` 在两项预算中分别记一次。
- 四项数值输入：`hReserveNonneg`、`hSignedLedger`、`hDirectedLog`、`hStrictMargin`。九项源数学输入：八组真实计数估计加 `hActualSameRhoBad`。终端没有把整个 `D12` 下界或最终结论直接列作假设。

[原始混合验收报告](https://github.com/UyNewNas/goldbach-formalization/blob/eaeb5af2166b84d116e5a3625eb383d0c8d05ed6/verification/p1a-line-a-20261130/evidence/S1MinimumNecessaryLeanCandidates20261222/S1-HYBRID-SIGNOFF-20261222.md)

## 2026-12-23 混合验收公开装配

- S2 → [FeedbackOneStep.lean](https://github.com/UyNewNas/goldbach-formalization/blob/67eac00694fe9041501411f4c51c0021f1ef58dd/ImbalancedChen/FeedbackOneStep.lean) 与 [FeedbackSignedBands.lean](https://github.com/UyNewNas/goldbach-formalization/blob/67eac00694fe9041501411f4c51c0021f1ef58dd/ImbalancedChen/FeedbackSignedBands.lean)。
- S3 → [CurrentMainTheorem.lean](https://github.com/UyNewNas/goldbach-formalization/blob/67eac00694fe9041501411f4c51c0021f1ef58dd/ImbalancedChen/CurrentMainTheorem.lean)；三个验收对象统一由 [HybridReview.lean](https://github.com/UyNewNas/goldbach-formalization/blob/67eac00694fe9041501411f4c51c0021f1ef58dd/ImbalancedChen/HybridReview.lean) 导入。
- [外部验收范围及依赖说明](https://github.com/UyNewNas/goldbach-formalization/blob/67eac00694fe9041501411f4c51c0021f1ef58dd/docs/hybrid-review.md)。公开文件继续采用手稿数学对象的自然语言描述；本表只保留于归档分支。
