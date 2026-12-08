# F086：同一原 W atom 的实际系数支撑

日期：2026-12-08。**本检查点新增模块的严格编译、全声明公理/依赖审计和独立 kernel 核验均已 PASS。**

本轮唯一新增成果是：将 C8/C10 原 W atom 的实际 `gamma1`、`gamma2`、`rho3` 非零支撑，连接到已有 `OriginalWWholeAtomMediumGates.betaEndpointFactors` 的三个原端点上界。新增公开声明 1，必要私有 helper 2，实际审计声明共 3；新增定义 0，新增 caller 假设 0，旧模块重编译 0。**新增原 F086 公式闭合 0，新增 h₁₀₁₁ / S1 终端闭合 0，新增有限数值覆盖 0。**

完整机器可读状态、实际运行回执、分层对象来源，以及归档与恢复结果见 [checkpoint.json](checkpoint.json)。检查点记录基线提交和源码 Git blob；本次提交的最终身份由该文件所在 Git 历史确定。本文的 PASS 首先指上述新模块验收，归档、恢复和 Git 提交均按各自实际证据记录。

## 唯一新增公开接口

模块：

```lean
ImbalancedChen.P5OriginalWPhysicalSupport
```

公开声明：

```lean
ImbalancedChen.P5Z.OriginalWPhysicalSupport.actual_W_atom_coefficient_support
```

它保持原 `atomSlotSets`、`labelSet`、`OriginalWWholeAtomGroups.groups`、`occurrenceLabel`、`groupBlocks` 和 `smoothWeight`，并使用原奇偶 beta 与原 `smallRoughRho`。设

```lean
out := OriginalWWholeAtomGroups.groups N B eta bP (fun i => bR (labels i)) A
abc := OriginalWWholeAtomMediumGates.betaEndpointFactors
  N B eta bP (fun i => bR (labels i)) A ell
```

则 `abc` 的三个坐标完全是

\[
\begin{aligned}
a &= \operatorname{wp}(W,\mathrm{out.left}),\\
b &= \operatorname{wp}(W,\mathrm{out.middle}),\\
c_\beta &= N^\ell\operatorname{wp}(W,\mathrm{out.right}),
\end{aligned}
\]

其中 `W := SelectedRealWholeAtomGroups.weight N bP (fun i => bR (labels i))`。新结论是：

```lean
(∀ q : ℕ, gamma1 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.1) ∧
(∀ q : ℕ, gamma2 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.1) ∧
(∀ q : ℕ, rho3 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.2)
```

这里的 `gamma1/gamma2/gamma3` 均为原 `G q * gamma Q gi q`，包括实际 smooth weight；`rho3` 则是

```lean
smallRoughRho (actualSmallRosserSupport N cap w) R3 gamma3 beta beta
```

其中 `R3` 是原 right group 的实际 tuple-product image，`beta` 保留 `Even r` 对原 `actualSmallRosserPlus` / `actualSmallRosserMinus` 的选择。原 within-label factorial normalization 没有改变。

非零前件精确表述实际系数支撑。显示用的 `smallRoughModuli` 允许包含零系数项，不能仅由 carrier membership 推出 beta-level 上界。新证明从非零 rho₃ 的实际有限和提取非零 pair term，再调用原 Rosser active 定理，因此支付 beta cutoff 的对象就是实际参与系数的 small factor。

结论包含 `q ≥ 1`，也覆盖空 group 的 unit mass、rank 0 和重复标签；没有排除原 family 中的退化组合情形。

## 原稿位置与同一 C10 mesh

冻结 `coefficient-appendix.tex` 第 272–278 行要求在原 monomial reserves、小素数附着和 local rescaling 后，使实际三个 modulus factors 满足 Medium 的四个严格 size tests。第 279–281 行要求在 N 增长前固定有限 atom/scalar norm。旧 C10 已处理后一项；本轮只补前者所需的实际系数支撑接口。

新命题对给定的原 `aR/bR/labels` 直接成立。对 C10 已选出的同一个 `mesh`、同一个 rank `r` 和同一个 atom `J`，实例化如下：

| 新接口参数 | C10 原实例 |
| --- | --- |
| `B` | 原 `gridBox n j` |
| `w` | 原 `(N : ℝ) ^ (nu * epsilon ^ 2)` |
| `Z`、`cap` | 原 `rowZ wPolicy B eta N`、`Nat.ceil Z` |
| `aR` | 原 mesh 对应的 `logPrimeMeshPoint` |
| `bR` | 原 `fun k => aR (k + 1)` |
| `labels` | 原 `fun i : Fin r => (J i).val` |
| 新接口的 `ell` | **`nu * epsilon`** |
| `aP bP A inner deltaSmooth fine cell` | C10 的同名原参数 |

**新接口的 `ell` 是 beta 指数。C10 自己另有局部 `ell := physicalResidual ...`，用于 rough region；实例化本接口时传入的是 `nu * epsilon`。** 这样新接口的 `betaLevel := N ^ ell` 和旧 C10 的 `N ^ (nu * epsilon)` 才是同一个对象。

支撑证明只需实际 slot membership 给出的端点上界、原 gamma 的 product-fibre 定义和原非零 beta 的 level 事实，不需要 `hmesh`、Trace、disjointness、rough ordering/cube 条件或新的 N 条件。C8/C10 的存在结论没有导出 `hmesh`；本轮没有把它补成调用者假设，也没有另选或细化 mesh。原 C10 物理恒等式与固定 scalar norm 的 witness 可直接用于这个逐 atom 接口。

新公开声明没有重新包装或重证 C10 的 all-rank 恒等式/norm。其 literal 对象身份和上述实例化已作独立源码范围审核；该审核与 Lean 编译、axiom 和 kernel 证据分开记录。

## 必要证明链与实际复用

| 私有 helper | 本轮唯一必要作用 | 直接复用 |
| --- | --- | --- |
| `actual_group_gamma_support` | 原 gamma 非零推出原 tuple fibre 非空，再得到正整数与原实 `wp` 上界 | 旧 Normalized 模块的 `occurrence_set_eq`、`slotBox_map`、`groupBlocks_word`、`raw_coefficient_perm`；`actualPrimeSlotBox_prime`；`actualPrimeSlotBox_prod_le_upper`；pinned Mathlib 的 floor 与 list-product 单调性 |
| `actual_W_rho3_support_of_group_support` | 原 rho₃ 非零推出某个原 gamma₃ 与原 beta 同时非零，再得到第三坐标上界 | 原 `smallRoughRho` / `smallRoughPairCoefficient` 定义；`actualSmallRosserPlus_active` / `actualSmallRosserMinus_active`；原 group 支撑 helper |

第一个 helper 通过 `open private ... from ImbalancedChen.P5OriginalWWholeAtomNormalized` 使用已证排列和映射身份，没有复制证明。旧公开 `actual_group_gamma` 将 one-bound 与 coefficient identity 合并并要求 disjointness；此次只复用支撑所需的原身份，因此不会为支撑添加不必要的 disjointness 前提。

现成 `actualPrimeSlotBox_prod_le_upper` 的上界类型是自然数。为复用它，证明对原实端点取 `Nat.floor`；原 prime membership 给出整数不超过 floor，乘积再由 `Nat.floor_le` 和 `List.prod_map_le_prod_map₀` 回到原实 `wp`。这个过程不改变最终 endpoint，也不引入额外 endpoint 常数或新的 reserve 成本。

第二个 helper 使用相同 beta 同时作为 `smallRoughRho` 的 minus/plus 参数的原定义。非零 pair term 给出非零 beta，`actualSmallRosserPlus_active` / `Minus_active` 给出严格 `e < betaLevel` 和 `e ≠ 0`。与原 `q = e * d`、right group 上界相乘，即得到第三坐标；该步骤不需要另证 small/rough factorization uniqueness。

主声明只把两个 helper 应用于原 left/middle/right 三组，并将自然数 `0 < q` 写成消费者所需的 `1 ≤ q`。没有新增一般分组、任意系数族或新的公共数学框架。

### 已有 Medium 结果的正确位置

旧 `OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold` 已为同一 `betaEndpointFactors` 证明三个因子 ≥1 及四项严格 `NumericGates`。它已经处理原 monomial bounds、common beta 只附着第三组、ε budget 和 local rescaling。本轮读取并复用这套端点接口，没有重新支付这些证明成本。

新支撑结果把实际非零系数落到那套端点之下。旧 `UniqueHalfOpenDyadicFactors` 中的支撑/长度接口与 `numeric_downward` 是后续可复用消费者；它们不计为本轮新证明或 fresh replay。当前新命题也不声称任意 C10 参数已自动满足旧 Medium theorem 的完整几何与 local-scale 前提。真正应用时，原 `A = innerQuery ...`、完整尺度窗口和原 endpoint/rough 几何条件仍须由相应原供应者按同一实例给出。

## 新模块验收结果

实际任务：`f9216e99a4a14082aad68646babc3ae7`。

| 项目 | 实际结果 |
| --- | --- |
| 新模块严格编译 | **PASS**，exit 0，28.580769 秒 |
| 全 3 声明 type/value 与公理审计 | **PASS**，exit 0，5.345356 秒 |
| 独立 kernel 核验 | **PASS**，exit 0，28.332705 秒 |
| 新模块实际审计声明 | 3：公开主声明 1，私有 helper 2 |
| 实际直接依赖边 | 512 条：type 131、value 381；这是已审计声明的直接边集，不是生产环境完整传递依赖闭包 |
| 公理边界 | 全 3 声明均在既有批准基础公理集合内：`propext`、`Classical.choice`、`Quot.sound` |
| 旧模块重编译 | 0 |

首次候选仅需一处局部 coercion 化简修正：在原 `map_list_prod (Nat.castRingHom ℝ)` 的 `simpa only` 中补入 pinned `Nat.coe_castRingHom`。修正没有改变公开 statement、对象定义、前提或证明范围。源码范围审核已重新绑定下面的最终源码 SHA；最终严格编译、audit 与 kernel 均针对该版本。

| 最终模块文件 | SHA256 |
| --- | --- |
| `P5OriginalWPhysicalSupport.lean` | `4cc23ce85017d7e9135ac70803276140316df21d08350385311b80d37fdddb63` |
| `P5OriginalWPhysicalSupport.olean` | `b48274c9bc6f3ef4efe0f7c5985c8b61bd9f6c23fec6c202fba342faaff981b2` |
| `P5OriginalWPhysicalSupport.ilean` | `1f068b05df83c2361804cc7ac100ed73e7744c1b9e077a36e2440e061a8a4a5f` |

工具链沿用 C10：Lean `v4.33.0-rc1`，Mathlib commit `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。新证明没有升级依赖或重编旧供应者。完整运行命令、实际导入路径、日志与对象指纹由检查点关联的回执保存。

## 供应者证据分层：21 项强绑定与 2 项继承对象

本检查点必须区分两类证据，不能把它们合并宣称为“23 项源码已绑定”。

| 层级 | 数量 / 对象 | 已有证据与可作的判断 |
| --- | --- | --- |
| 已核定 source/object 强绑定 | **21 项：本轮新模块 1、复用模块 20** | 每项按已确认的 source/object 绑定记录计数；具体源码、对象身份和相应来源证据见检查点及绑定清单。 |
| inherited runtime-only donor | **2 项：`ActualSmallRosser`、`SmallRoughAttachment`** | 使用继承的实际运行对象，这两个对象已由 C10 使用，本轮新声明在当前实际对象环境下通过 audit 与独立 kernel。它们缺少可核定的历史“对应源码 → 编译 → 该对象”绑定，故不计入上面的 21 项。 |

第二层提供的是本轮实际加载对象的使用与核验事实。即使已经取回同名源码，也不能把该文本反向追认为历史对象的编译输入。当前对象环境中的新证明已经核验，与这两项历史源码来源证据仍不完整，是应同时保留的两个事实。

21 项强绑定与 2 项继承对象都是明确列举的模块证据，不代表完整生产传递依赖闭包。512 条 type/value 直接边也不提升为完整 production DAG。旧验收及既有运行对象属于复用；本轮 fresh 验收只按实际运行的严格编译、全 3 声明审计、kernel 及单独记录的归档/恢复检查计数。

归档包、manifest、恢复回放、源码 Git blob 与基线提交在 [checkpoint.json](checkpoint.json) 中单独给出；本次提交身份可从该文件的 Git 历史查询。这些结果不由前述源码/对象 SHA 或新模块 PASS 自动推断。

## 终端增量与仍开放的原义务

真实终端消费者仍是原 `ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁`，即对原 U10/U11 家族所需的实际联合解析上界。本轮新增结果是该链上一项必要的实际系数支撑接口。

| 项目 | 本轮增量 / 当前边界 |
| --- | --- |
| C8 原 W 全 rank retained-support 恒等式 | 已验收结果继续复用 |
| C10 同一 atom 族在 N 前固定的总绝对 scalar norm | 已验收结果继续复用 |
| 同一实际 γ₁/γ₂/ρ₃ 非零支撑到原 `betaEndpointFactors` | **本轮唯一新增公开接口，模块 strict/audit/kernel 全 PASS** |
| 原 W monomial、small-beta attachment 与四项 endpoint NumericGates | 旧供应者继续复用；本轮没有新增这些证明 |
| 同一 family 的完整 Medium 实例化、dyadic 拼接及实际解析误差求和 | 保留各自原前提与未闭合状态；不由当前支撑接口自动完成 |
| 原 retained-selector、rough-wall/collision 预算及 prefix/policy 覆盖 | OPEN |
| 原 SW / PP / density 输入到真实物理家族的完整连接 | OPEN |
| 原 h₁₀₁₁、F086、S1 终端 | **OPEN；新增根闭合均为 0** |
| 新有限数值覆盖 | 0 |

原 scalar、residual/group factorial、beta parity、Squarefree 和 retained rough selector 均保持原义。本轮没有移除 selector、支付新的 wall/collision 误差、引入解析假设，或启动其他 policy、prefix、S2 精度与解析根证明。后续应从同一实际支撑和旧 endpoint gates 的真实消费者继续核对与连接，沿用原范围与原缺口记录。
