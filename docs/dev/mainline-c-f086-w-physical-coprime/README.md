# F086：同一原 W atom 的实际系数对目标 N 互素

日期：2026-12-08。续跑基线：`b546129051bd678c07405b962ed304dfad89c4c7`，原分支 `codex/mainline-c-f072-20261201`。

**本轮新模块首次严格编译、公理/直接依赖审计和独立 Lean 内核核验全部 PASS。** 唯一新增公开成果是：原实际 `gamma1`、`gamma2`、`rho3` 的每个非零值，其模数都与同一个目标 `N` 互素。这补上原 restricted Medium 应用的 residue-coprimality 系数条件。

新增公开定理 1，必要私有辅助定理 2，新增定义 0，新增调用者假设 0，旧模块重编译 0。**新增原 F086 公式闭合 0，新增 h₁₀₁₁ / S1 终端闭合 0，新增有限数值覆盖 0。** C10 的物理恒等式、一界和固定 scalar norm，C11 的实际端点支撑，以及旧四项数值条件继续保留。

完整机器可读状态、实际命令和回执见 [checkpoint.json](checkpoint.json)。本文记录新模块已经取得的验收结果；归档、恢复和交付身份由检查点各自的实际证据记录，不由新模块编译成功自动推断。检查点记录基线提交和源码 Git blob；本次提交的最终身份由该文件所在 Git 历史确定。

## 1. 唯一新增公开接口与原消费者

模块：

```lean
ImbalancedChen.P5OriginalWPhysicalCoprime
```

公开声明：

```lean
ImbalancedChen.P5Z.OriginalWPhysicalCoprime.actual_W_atom_coefficient_coprime_target
```

新结论精确为：

```lean
(∀ q : ℕ, gamma1 q ≠ 0 → q.Coprime N) ∧
(∀ q : ℕ, gamma2 q ≠ 0 → q.Coprime N) ∧
(∀ q : ℕ, rho3 q ≠ 0 → q.Coprime N)
```

对应的原稿是冻结 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 中 `paper/release-20261106/en/coefficient-appendix.tex` 的 medium checks 表。第 303 行 **Three modulus factors** 明确要求原 normalized group convolutions 保持 residue-coprimality support；第 300 行的 residue 是原目标 `N`，完整卷积尺度则为 `x = U V`。

真实 Lean 消费者为 `ImbalancedChen.Part3.MediumAdmissible` 的最后三个系数条件。每一项同时要求原系数一界及

```lean
d.gamma_i q ≠ 0 → Nat.Coprime q d.residue.natAbs
```

在原应用中 `d.residue := (N : ℤ)`，其自然绝对值为同一个 `N`。因此本轮结论的 target 和方向与消费者一致。以后限制到原 `factorCarrier` 或半开 dyadic piece 时，非零 piece 先给出原系数非零，即可使用这个结论；原实系数到复系数的嵌入不改变该整数互素性事实。

C10 的一界和 C11 的大小支撑各有不同作用，二者的公开结论没有导出这项互素性。这里新增的是同一实际系数的必要算术许可条件，没有构造替代 `MediumAtom` 或假设当前真实 atom 已满足完整 `MediumAdmissible`。

## 2. 保持 C10/C11 的同一实际系数

公开参数及以下 15 个 literal lets 沿用 C11：

```lean
P Q out R3 g1 g2 g3 G gamma1 gamma2 gamma3 small betaLevel beta rho3
```

其中：

| 对象 | 保持的原定义 |
| --- | --- |
| `P` | `atomSlotSets N cap w Z aP bP aR bR labels` |
| `Q` | `labelSet N cap w Z aP bP aR bR` |
| `out` | 原 `groups N B eta bP (fun i => bR (labels i)) A` |
| `g1/g2/g3` | 原 left/middle/right occurrence word 的 `groupBlocks` |
| `G` | 原 `smoothWeight N aP bP inner deltaSmooth fine cell` |
| `gamma1/gamma2/gamma3` | 原 `fun q => G q * gamma Q gi q` |
| `small` | 原 `actualSmallRosserSupport N cap w` |
| `R3` | 原 right slot box 的 `List.prod` image |
| `beta` | 原 `Even r` 对 `actualSmallRosserPlus` / `actualSmallRosserMinus` 的选择 |
| `rho3` | 原 `smallRoughRho small R3 gamma3 beta beta` |

原每标签 factorial normalization、group words、smooth multiplier 和 beta parity 都保留。当前命题不使用 C11 最后的 `abc` let，因为它的结论只涉及对 residue `N` 的互素性。

**应用到 C10 时，beta 指数参数仍必须取 `ell := nu * epsilon`。** C10 的局部同名 `ell := physicalResidual ...` 用于 rough region，不能拿它替换 beta 指数。虽然互素性证明不依赖 beta-level 的数值大小，原实际 beta 对象的身份仍须保持。

该结论不需要 mesh budget、Trace、disjointness、squarefree、endpoint ordering 或新的 `N` 下界，因此可直接用于 C10 已经选择的同一个 mesh。它没有重新选择 mesh，也没有改变 C10 原参数顺序或存在量词。

## 3. 证明链与直接复用

本轮只增加两个私有辅助定理。

| 私有定理 | 必要作用 | 直接使用的原事实 |
| --- | --- | --- |
| `actual_labelSet_coprime_target` | 原 label set 中的每个 prime 与 N 互素 | 原 `mem_roughPrimeFinset` 的 `Nat.Prime p` 与 `¬p∣N`；`Nat.Prime.coprime_iff_not_dvd` |
| `actual_label_gamma_coprime_target` | 原 normalized gamma 非零推出原 product 与 N 互素 | 原 raw product fibre、`actualPrimeSlotBox_forall`、`Nat.coprime_list_prod_left_iff` |

第一个辅助定理处理原 `labelSet` 的两个分支：prefix branch 直接属于原 roughPrimeFinset；fine-label branch 的额外半开区间 filter 仍保留同一个 roughPrimeFinset 的目标排除条件。证明没有加入一个新 coprime mask。

第二个辅助定理保持 gamma 的原分子和 factorial 分母。gamma 非零意味着原 `actualPrimeTupleCoefficient` 分子非零；有限 product fibre 因而非空。取其中一个实际 tuple，通过既有 `actualPrimeSlotBox_forall` 把各 label prime 的互素性运输到 tuple 各项，再用 `Nat.coprime_list_prod_left_iff` 得到原 product 与 N 互素。

主定理对 `gamma1`、`gamma2` 使用 `G q * gamma ... q ≠ 0` 推出右因子非零，直接调用上述辅助定理。既不要求 G 非负，也不要求它处处非零。

### 原 rho3 的短证明

第三组直接使用已存在的 displayed carrier：

1. `smallRoughRho_eq_zero_of_not_mem` 从 rho3 非零推出 `q ∈ smallRoughModuli small R3`。
2. 原 image/product membership 提供 `q = e * d`、`e ∈ actualSmallRosserSupport N cap w`、`d ∈ R3`。
3. `actualSmallRosserSupport_coprime_target` 直接给出 `e.Coprime N`。
4. 对 d 取原 right slot box 中的 tuple。使用旧私有 `occurrence_set_eq` 对齐同一 labelSet，再复用 `actualPrimeSlotBox_forall` 和 list-product 互素定理。
5. `Nat.coprime_mul_iff_left` 合并为 `q.Coprime N`。

这里对 displayed carrier 使用互素性是有原证明依据的：small support 中每个数与 N 互素，right slot tuple 的每个 prime 也与 N 互素。它与 C11 的 beta-level 上界不同；后者必须从实际非零 beta 提取 cutoff。当前互素性无需再次证明 beta cutoff，也不需要小因子和粗因子相互互素、Nodup 或 squarefree 假设。

现成 P2 `carrier_group_nonzero_coprime_target` 和 `attached_W_group_nonzero_coprime_target` 针对另一套 `carrierGroupCoefficient` / `attachedThirdCoefficient` 对象。当前证明直接使用原 W 的 literal 对象及其现有有限算术事实，没有为名称相近的接口建立新的系数同一性框架。

## 4. 实际新模块验收

实际任务：`8b45c69cb6134eb59197c551a1b67107`。

| 核验项 | 实际结果 |
| --- | --- |
| 首次严格编译，警告视为错误 | **PASS**，exit 0，27.314827 秒 |
| 全 3 个新声明的类型、证明体及公理审计 | **PASS**，exit 0，5.361764 秒 |
| 独立 Lean 内核核验 | **PASS**，exit 0，27.134296 秒 |
| 审计声明 | 公开主声明 1、私有辅助声明 2 |
| 实际直接依赖边 | 302 条：type 76、value 226；指这 3 个声明的直接边，非整个 production DAG |
| 公理边界 | 3 个声明均只用既有基础公理 `propext`、`Classical.choice`、`Quot.sound` |
| 源码候选轮次 | 1；首次候选即通过上述核验 |
| 旧模块重编译 | 0 |

| 最终文件 | SHA-256 |
| --- | --- |
| `P5OriginalWPhysicalCoprime.lean` | `1fb0ac4bb6d31af9a6d20dd8a2febd16fd032737983c70e5e996d1ebaf4c56df` |
| `P5OriginalWPhysicalCoprime.olean` | `5444d70a752a4f369d2830274e2b38e10521c874ccf28d9a15b569b69927167c` |
| `P5OriginalWPhysicalCoprime.ilean` | `4089540a47d2f95761b52e63c9f33278c1cbba52f756053e0a2dfa4e8df15ba5` |

工具链保持 Lean `v4.33.0-rc1` 与 Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。本轮没有新增公理、sorry、admit、native_decide 或 unsafe。

## 5. 有限来源绑定与独立归档状态

本轮的有限来源记录按 **22 组源码—对象绑定**（新模块 1，继承已验收绑定 21）和 **2 个 inherited runtime-only 对象**分别记录，合计 24 个明确列举的运行对象。具体实际哈希核对及来源绑定的验收状态以 [checkpoint.json](checkpoint.json) 和其中的 manifest / binding report 为准。

后两项仍为 `ActualSmallRosser`、`SmallRoughAttachment`。它们保留 C11 的来源边界：核对实际继承运行对象和历史使用记录，不把同名当前源码反向认证为历史编译输入。对当前新定理的审计和内核核验，不自动补齐这两个历史编译源码来源记录。

上述 24 项是有限 named-object 记录，302 条依赖边是本轮新声明的直接边；均不表示完整生产传递依赖图的源码认证。原 F086 / h1011 / S1 root 也不因对象复用而获得新的闭合计数。

编译增量包应保留本轮实际 `.olean`、`.ilean`、精确源码和验收记录，并沿用既有缓存工具。其最终 archive hash、manifest、隔离恢复及下载校验由检查点单独记录；本 README 不预填尚未取得的归档、恢复或 Release 结果。

## 6. 保留的下游边界与下一项实际工作

| 项目 | 本轮状态 / 边界 |
| --- | --- |
| C10 同一实际族的恒等式、一界及固定 scalar norm | 复用已验收结果 |
| C11 同一三系数的正整数支撑与原端点上界 | 复用已验收结果 |
| 同一三系数非零时与原 residue N 互素 | **本轮唯一新增公开接口；strict / audit / kernel PASS** |
| 原 whole-W monomial 与四项严格 NumericGates | 复用旧结论，原 local scale、A=innerQuery 及几何前提保留 |
| 同 C10 witness mesh 的全部几何条件向消费者输出 | 仍需按原公开接口核对；本轮没有新增 hmesh 调用者假设或另选 mesh |
| 现有 half-open dyadic 库 | 已有源码 API 可供后续复用；实际对象可用性与历史验收须按独立证据判断，不能只凭 source-only 标头或文件存在升级状态 |
| 完整 MediumAdmissible、同族 UniformAuxiliarySW 与 uniform signed Medium / PP 连接 | 保持各自原条件和未闭合状态 |
| 原 Squarefree / retained selector 与 wall / collision 支付 | OPEN；C10 的原 Fret 保留 |
| 原 h₁₀₁₁、F086、S1 终端 | **OPEN；本轮新增根闭合 0** |
| 新有限数值覆盖 | 0 |

完整 `MediumAdmissible` 还要求原 U/V、完整卷积尺度与 residue 窗、alpha 一界和粗支撑、complementary beta 的 divisor bound，以及原四项严格 size tests。局部 coefficient-coprimality 不提供这些其他条件；`RestrictedMediumTarget` / `RestrictedMediumObligation` 的 Prop 定义也不能当作已证解析供应者。

同一原物理系数的 selector、squarefree collision、dyadic bank 成本及实际解析误差支付仍须保持原证据边界。此次没有扩大到其他 policy/prefix、重做几何或另外启动解析根证明。

终端增量为：**S1 原根 / F086 → 原实际三系数的 target-coprimality → MediumAdmissible 后三项系数许可 → 原 h₁₀₁₁ 消费链**。本轮只关闭上述互素支撑缺口；后继应继续核对同族消费者的下一项原必要缺口，并优先复用 C10/C11、旧 numeric gates 和已存在的实际供应者。
