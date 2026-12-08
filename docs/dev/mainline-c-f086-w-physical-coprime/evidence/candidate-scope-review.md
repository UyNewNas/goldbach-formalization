# C12 候选终审：同一实际 W 系数对原目标互素

日期：2026-12-08。结论：**PASS_SOURCE_SCOPE_AND_LITERAL_C11_IDENTITY**。

审核对象：`work12/src/ImbalancedChen/P5OriginalWPhysicalCoprime.lean`。

| 身份 / 规模 | 本地只读核实结果 |
| --- | --- |
| Source SHA-256 | `1fb0ac4bb6d31af9a6d20dd8a2febd16fd032737983c70e5e996d1ebaf4c56df` |
| Git blob | `1feec6f3f02eb21187f647e2e25b1ab5f7f7cdbe` |
| 文件大小 / 行数 | 6,091 bytes / 130 行 |
| 公开 theorem | 1：`actual_W_atom_coefficient_coprime_target` |
| 私有 theorem | 2：`actual_labelSet_coprime_target`、`actual_label_gamma_coprime_target` |
| 新定义 / 新 caller 假设 | 0 / 0 |

本报告只核对源码范围、实际对象身份和数学推导。没有编译、修改 proof、调用远端工具或推送；Lean elaboration、实际 type/value edges、公理与独立内核验收仍由主执行者完成。

## 1. 公开 statement 与原 C11 对象逐字相同

已从两份源码提取公开 theorem 名称后的参数和系数 let 前缀，在内存中进行完整字符串相等核对：候选与 C11 `actual_W_atom_coefficient_support` 在 `let rho3 := ...` 结束之前的全部字节完全一致。

逐字匹配的 15 个 let 为：

```text
P, Q, out, R3, g1, g2, g3, G,
gamma1, gamma2, gamma3, small, betaLevel, beta, rho3
```

因此保留的是同一实际 `atomSlotSets`、`labelSet`、computed W groups、groupBlocks、原 smoothWeight、三组 `G q * gamma Q gi q`、原 small Rosser support、原奇偶 beta 和 `smallRoughRho`。不是新加一个 coprime mask，也没有替换系数族。

C11 在该前缀之后定义 `abc` 并返回端点大小；本候选直接返回以下三项互素性质：

```lean
(∀ q : ℕ, gamma1 q ≠ 0 → q.Coprime N) ∧
(∀ q : ℕ, gamma2 q ≠ 0 → q.Coprime N) ∧
(∀ q : ℕ, rho3 q ≠ 0 → q.Coprime N)
```

参数列表没有增添 hmesh、Trace、disjointness、order/cube、squarefree、N-positive 或解析假设。其 import 仅为刚验收的 C11 模块，未修改 C8/C10/C11 API。

## 2. 两个私有 helper 的范围与必要作用

`actual_labelSet_coprime_target` 对原 `labelSet` 的两种标签分支，直接取其 underlying `roughPrimeFinset` membership。其中原 `Nat.Prime p` 与 `¬ p ∣ N` 给出 `p.Coprime N`。这使用原系数已有的目标排除，没有加入未证原子性质。

`actual_label_gamma_coprime_target` 从原 gamma 非零推出原 raw tuple fibre 非空；选出的 tuple 仍属于同一个 `labelSet` 的 `actualPrimeSlotBox`。所有 tuple 成分由前一个 helper 与 N 互素，有限乘积因此与 N 互素，最后按原 fibre 的 product equality 回到 q。

该 helper 的 `blocks` 是任意标签块列表，但它始终使用原 `labelSet N ...`，仅作为私有性质供公开 theorem 的实际 `g1/g2` 使用。没有添加任意外部系数族、任意 prime family 或公共 framework。公开 theorem 仍精确限定为原 W 构造，私有 helper 的一般 list 参数不构成证明范围扩张。

原有 `actualPrimeSlotBox_forall` 与 Nat list/product coprime API 在候选中作为直接供应者使用；本次没有重新证明 slotBox 或一般乘积理论。相关 API 的实际声明 type 和运行对象应由主执行编译/audit 核定，本报告不以源码调用名代替编译证据。

## 3. rho3 的 carrier 路线合法

第三项采用以下链：

1. 原 `smallRoughRho_eq_zero_of_not_mem` 给出非零 rho3 必落在原 `smallRoughModuli small R3`。
2. 原 carrier 的定义给出 `e ∈ small`、`d ∈ R3` 和 `e*d=q`。
3. `actualSmallRosserSupport_coprime_target` 直接给 `e.Coprime N`。
4. `d ∈ R3` 给原 right group 中某个实际 tuple 的 product。`occurrence_set_eq` 只把同一 `atomSlotSets` membership 运输到原 `labelSet`；由原 prime target exclusion 得到 `d.Coprime N`。
5. 有限乘积的 coprime 合成给 `(e*d).Coprime N`，再按乘积身份得到目标结论。

这是对本候选正确且更直接的路线。**整个 small carrier 中的元素都与 N 互素**，这由已有 `actualSmallRosserSupport_coprime_target` 明确证明；整个原 right tuple-product carrier 同样保留这一性质。因此不必提取 beta 非零，不必重证 beta cutoff 或 small/rough 唯一分解。

这与 C11 的大小支撑问题不同：整个 displayed small carrier 不一定低于 betaLevel，故 C11 必须从非零 beta 得到 cutoff。本候选没有提出这种 level 断言，也没有把 carrier membership 错当作 beta 截断。

## 4. 全 N、rank 0 与空 group

公开 theorem 对所有自然数 N 和 rank r 工作。推导只用实际 `¬ p ∣ N` 与有限乘积/支持定义，不使用 N 的正性、对数或 rpow 单调性，因此不需要人为加 `1 < N`。

空 group 对应 tuple 的空乘积 1；`1.Coprime N` 对所有 N 成立，有限乘积 coprime API 正好覆盖它。rank 0 仍保留原四个标记 slot，rough label 函数为空；没有被排除或改写。重复 label 和重复 prime 也不会破坏对 N 的互素性，故不需要 disjointness 或 squarefree。

当 N 为 0 时，原 prime carrier 的 `¬ p ∣ N` 条件使非空 prime-support 分支自动为空；空 group 的单位质量仍与 0 互素。N 为 1 时，互素结论也按相同原定义成立。候选没有通过新增域限制回避这些情形。

## 5. 同一 C10 mesh 与真实 Medium 消费者

由于公开参数与 C11 完全一致，它可对 C10 已选的同一个 mesh、rank 和 atom 直接实例化。保持 `ell := nu * epsilon`；C10 的本地 `physicalResidual` 同名量不能替代 beta 指数。

实际消费者 `Part3.MediumAdmissible` 在三组 one-bounded 系数项中要求

```lean
d.gamma_i q ≠ 0 → Nat.Coprime q d.residue.natAbs
```

原应用取 `residue := (N : ℤ)`，其 `natAbs` 化简为同一个 N。候选的 `q.Coprime N` 与该口径一致，未换成 local scale x 或其他量。复数嵌入、dyadic piece 的非零传递属于后续直接实例化；本候选没有声称已经完成全 `MediumAdmissible`、signedError bound、PP 或 h₁₀₁₁。

## 6. 当前运行对象事实的限定表述

已读取主执行的 `work12/runtime-probe-20261208.txt`，没有重新运行 probe。该记录核实：

- C11 实际对象存在且 SHA 为 `b48274c9bc6f3ef4efe0f7c5985c8b61bd9f6c23fec6c202fba342faaff981b2`。
- **在本次所检查的 C11 依赖命名空间中**，`P5UniqueHalfOpenDyadicFactors` 和 `Part3E1MediumPhysical` 对象没有找到；同名当前源码存在。
- `Part3DistributionTargets` 的实际对象存在。

这里的两个 object-not-found 是这次局部依赖命名空间的可用性事实，**不推出全环境、其他归档或其他分支从未编译过它们**。候选没有 import 这两个模块，也不把其源码当作本轮已验收供应者。

同一 probe 中 `ActualSmallRosser` 与 `SmallRoughAttachment` 的实际对象仍是 C11 沿用的对象；后续验收应继续保留前轮的两项历史 compile-source 来源限制，不由本候选源码阅读反向消除。

## 7. 验收与终端记账边界

源码扫描未见 `sorry`、`admit`、`axiom`、`native_decide` 或 `unsafe`。这仅为文本检查，不能替代 actual axiom audit。

若最终 strict/audit/kernel 通过，可以计一项必要实际系数 coprime 支撑接口以及其两个私有 helper。不能计旧 four NumericGates、旧 scalar norm、旧 endpoint support 为新成果，也不能计同一 mesh 的完整 geometry、dyadic 库或完整 restricted-medium estimate 为已新验收。

物理 Squarefree、retained rough selector、原 wall/collision 预算、完整 same-family SW/PP/density 和原 h₁₀₁₁ 保持各自既有状态。本候选未删除或替换它们。F086、h₁₀₁₁、S1 根继续 OPEN；新增原公式闭合、新增 S1 终端闭合与新增有限数值覆盖均为 0。

本候选符合 `work12/scope-review.md` 的有界准入票，可以继续进行主执行负责的严格编译、真实声明依赖/公理审计和独立内核验收。
