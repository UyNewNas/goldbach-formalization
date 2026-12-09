# A/F031：仅原 ID53 的固定数值端点与 prefix15 准入

日期：2026-12-08（Asia/Shanghai）。状态：**ADMITTED_ONLY_ORIGINAL_ID53_PENDING_ACTUAL_ACCEPTANCE**。
本轮用户指令为继续主线 A、不扩大证明范围。主控已核对本地及远端分支
`codex/p1a-line-a-20261130`，当前已接受父提交均为
`8148526b703b8caae6280911f9c9724b153d6d3d`。

## 1. 原目标、来源与当前真实缺口

活动阶段为 S1 `b=3/4`，原 F031 四项基础成本
`U0 = 4/Theta + I1 + I3,c + I3,t`，服务原 F037 的同一实际物理上筛密度。
主控已读取冻结稿 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`
的 `paper/release-20261106/en/numerical-appendix.tex`：定向算术、实际盒积分、完整紧区与尾域，以及负成本边界盒保留上界的规则；
并读取当前 short 的 `FORMULA_LOCK_1106.md` 中 F031–F037 原式。
原1106、S2 `b=0.74816865`、原参数/核/排序/截点与两份独立误差均保持不变。

当前真实消费者为
`ImbalancedChen.P4AOriginalCompactPrefix14Split.originalCompactThird_le_prefix14_add_fixed_dfs_drop14`：

```lean
originalCompactThirdCorrection ≤ q80 2242034539621605914 +
  ((fixedRows.drop 14).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

主控读取了该消费者源码和实际 type/value DAG。当前5个独立验收根、1469个项目节点，
完整上界闭包1452个节点，88个实际导入；本轮不得把旧覆盖重计。
剩余11294项实际积分的充分总控、四成本兼容对象与实际消费、选定实际增益、双误差和密度组装仍开放。
本轮只解除原余项中的 ID53 实际数值义务，不宣告 F031/F037 闭合。

## 2. 不可变原 ID 与区域

冻结 trial2 原行：

```text
[64015564800,82669731840,12716605440,17380147200,"73275882127163979",2]
```

共同坐标分母为805306368000，DFS零基位置14，路径
`11306→11049→229→228→20→14→12→11→-54`。
raw 与 normalized 最终字面边界一致；此前路径正规化仍由已接受固定分区供应。
精确物理 Rect 为

```lean
⟨407/5120,657/6400,1617/102400,221/10240,1/100,221/10240⟩
```

原 `zcore=1617/102400`、`zmax=221/10240`；原 core/fringe 两段都使用
`basePlane=(153/256,0,0,-3/8)`。实际非对角系数为4，末项2仅是原分段数。
实际域始终为原 `C∩box`；整个盒含有 z>y 的点，不能把整盒认作原实际域。
已有 `leaf_eq_slab` 允许对同一个实际叶使用统一非负整盒 majorant；本轮不创建新切面、分区树或 raw wrapper。
旧七份实际贡献都不能覆盖 ID53 内部；相邻 ID13 的实际积分界不能转移到这里。

几何源审查固定为 `ROW53_GEOMETRY_PRECHECK.json`，38864 B，SHA256
`ff40916667934abeb39ced128a2c5280ba50e6ed0f2aaf6ce2790f5e1a6923a1`。
下一原 ID14 仅记录身份，不筛查其几何、参数门或收费。

## 3. 已付供应者与本轮有限适配

准入分类：`SOURCE_INSTANTIATION` 与 `INTEGRATE_OR_REUSE`。
直接复用已接受的 `OriginalThirdTailActualIdealSourceOnly.actual_d10_le`、
`P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailInner_literal`、`tailLeaf_literal`、`logWidth_values`，
`P2OriginalCompactPrimitive2DOuter.outer_rounding_sound`、`actual_kernel_le_proxy`，
`OriginalThirdBoxMomentsSourceOnly.integral_boxWeight`、`boxMass_pos`，以及原 `leaf_eq_slab`、
实际 gap 反单调性和 lower-factor 差比较。
`proxy_arguments` 的真实 owner 是 `P2OriginalCompactPrimitive2DFringe`。
保留原公共 API，不新增通用 Rect 框架或私有导出别名。

主控用精确 Fraction 独立复核：

| 固定检查 | 结果 |
|---|---|
| A0 / C0 | `24239/51200` / `−11/8` |
| 整盒原参数门 | `181757/8840≥10` |
| basePlane 上界 / cap | `3801/6400≤299/500` |
| x1 上界 | `657/6400≤25/128` |
| x 比值与旧比值 | `2628/2035≤1617/1024`，差 `599523/2083840` |
| y 比值与旧比值 | `2210/1617≤1617/1024`，差 `351649/1655808` |
| 逆 z 宽度 W53 / W0 | `11860/221` / `59300/1617` |
| W53≤2W0 的余量 | `7032980/357357>0` |

令 `G=1053377669279429/2^80`、`I0=38630362268565331`、
`N0=16125661723914382`、`L0=log(1617/1024)`。两条固定 log 比较和2倍宽比较给出：

```text
实际 I53 ≤ 4*Lx53*Ly53*W53*G
         ≤ 8*L0²*q80(I0)
          = 4*(2*L0²*q80(I0))
         ≤ 4*q80(N0) = q80(64502646895657528)。
```

旧 inner/outer 只作为已证明的解析标量界。实际系数4、宽度倍率2、旧辅助对角质量系数2分别保留其角色；
不使用 `originalLeaf0_numeric`、`originalRow17_numeric` 或 `originalRow13_numeric` 作为本叶实际覆盖。
新增 gap 端点、log值、innerceil、outerceil 证书均为0。

## 4. 成本选择与严格条件预算

已读准入前 `COST_FRONTIER.md`，13462 B，SHA256
`04fd8e68eb3f3e5058e1f26516d3338cafba21ba9c721c5bb5768323f58ba3f4`。
保留原稿并仅更新本轮准入状态。仍有效的全域和九模块恢复评估直接沿用，不重扫缓存、不重试失效入口。

最多三条同叶路线：

1. **选定：整叶 D10＋旧 scalar majorant。** 原已接受证明结构可复用；只需本叶固定域/门/宽度比较和原消费者接线，无新点表或取整数据。
2. 原两个 z 段分别使用同一 D10。可以给同一充分界，但多付分段积分及组合接线，无当前预算必要性。
3. 原保存 primitive 收费73275882127163979。条件预算充分，但实际 reader/query/primitive 整数绑定及兼容恢复总成本仍未知。

同一 D10 路线的 `W53≤(3/2)W0` 和3倍旧 outer 也是有效有限算术。
本轮保持已经充分的2倍宽、4倍旧 outer 接线，不为额外裕量改写该代数结构。
未选候选不记为失败，亦不虚构已测时间劣势。
既有五个单叶轮次的编译/kernel（含拒绝阶段）358.921秒、恢复180.744秒已计入复评；
不宣称逐叶复制全域最优，也不由这些样本外推全部剩余工期。

累计预算包含全部十四项已接受替换：

| 量 | Q80 分子 |
|---|---:|
| 原前十四项候选和 | 1325610480023867787 |
| 已接受 prefix14 | 2242034539621605914 |
| 已累计 delta | 916424059597738127 |
| 当前条件 whole | 144431123140870645887083 |
| ID53 原候选 / 选定收费 | 73275882127163979 / 64502646895657528 |
| 本轮 delta | −8773235231506451 |
| 目标 prefix15 | 2306537186517263442 |
| 替换后条件 whole | 144431114367635414380632 |

最大严格替换整数为4113591154390130063；该整数的裕量分子为75765259859094901481219>0，
再加1为−46319447656927882518781<0。选定收费通过原严格预算，更新后的条件裕量为

```text
494331786143951907930490086981332341481219 /
147591355096220122794678061909935321513984000000
≈ 3.3493275119107025e−6。
```

此账本依赖余项候选收费和原 G1–G4 条件输入，不能计作它们的实际积分/端点验收。

## 5. 唯一准入的 Lean 目标与验收门

数值模块 `P2OriginalCompactPrimitive2DRow53D10` 只公开 `row53`、`row53_region` 和
`originalRow53_numeric`。几何模块 `P4AOriginalCompactPrefix15Split` 只追加原 ID53，保留独立原完整积分等式：

```lean
originalCompactThirdCorrection ≤ q80 2306537186517263442 +
  ((fixedRows.drop 15).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

验收必须含5个独立根：ID53实际数值界、原drop14单项切片等式、八份贡献的take15等式、原完整积分等式、完整积分上界。
必须从新数值根实际 type/value 闭包核D10、旧inner/outer和本叶固定适配，排除三个旧实际叶根；
旧贡献仍可通过已接受prefix14存在于完整消费者闭包。
要求新3模块严格编译和独立内核、公理审计、源码/实际普通对象绑定，90当前导入中88旧pin逐一匹配；
节点数只记录真实DAG结果。沿用已固定Lean、mathlib、goldbach及缓存工具，旧供应者重建为0。
归档使用既有缓存工具，并在新目录恢复增量对象后进行实际导入和3次内核复验；
借用旧对象的边界须明确。通过后普通commit/push至既有授权分支，保持其他文件与并行工作。

同一根失败两次即先分析原因和重新选择必要步骤；不藉此增加任意泛化、网格、后续叶或额外精度。
禁止新增 axiom、sorry、admit、native_decide、unsafe。当前文件仅是准入，不宣称任何新Lean验收成功。

## Terminal delta

`S1/A-F031→F037 | 仅原ID53 | 当前prefix14实际余项 | 复用原D10/取整/积分/固定分区 |
预期唯一新增数值ID[53] | 11294→11293项实际余积分 | 原F闭合0/S1闭合0 | F031/F037 OPEN |
下一原ID14仅身份交接`。

新增几何覆盖、分区、外部数学输入、B/C/G19改动均为0；原冻结稿、S2和历史已验收记录全部保留。
