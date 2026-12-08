# C12：实际 W 系数的 residue-coprime 支撑准入

日期：2026-12-08。当前续跑基底：`b546129051bd678c07405b962ed304dfad89c4c7`，原分支 `codex/mainline-c-f072-20261201`。

结论：**ADMISSIBLE_MINIMAL_ACTUAL_RESIDUE_COPRIME_ADAPTER，须以精确同对象供应者检索结果为前置。** 若已有验收定理覆盖下面的字面 C10/C11 对象，则直接复用；本记录不预先要求新增声明。

本次为本地只读范围审核。没有编写 Lean 证明、改动现有源码、运行编译或远端 probe，也没有推送。当前声明的编译、依赖、公理与内核状态由主执行者核定；本报告本身不产生形式化验收数。

## 1. 已完成项与仍真实开放的消费者

C10 已验收同一实际 W atom 族的物理恒等式、三组 one-bounds 和在 N 之前固定的总绝对 scalar norm。C11 已验收原实际 `gamma1/gamma2/rho3` 非零支撑的正性与三个 `betaEndpointFactors` 上界。C11 源码 SHA 为 `4cc23ce85017d7e9135ac70803276140316df21d08350385311b80d37fdddb63`。这些成果全部保留、直接复用。

真实本地消费者是 `ImbalancedChen.Part3.MediumAdmissible`。其最后三项不仅要求 one-bounded，还明确要求原 factorCarrier 上的非零系数满足：

```lean
d.gamma1 q ≠ 0 → Nat.Coprime q d.residue.natAbs
d.gamma2 q ≠ 0 → Nat.Coprime q d.residue.natAbs
d.gamma3 q ≠ 0 → Nat.Coprime q d.residue.natAbs
```

对应当前读取的 `Part3DistributionTargets.lean` 第 143–148 行。C11 的大小支撑定理没有导出这些 coprime 结论；C10 的公开结论也没有包含它们。`MediumAdmissible` 还含 complete scale、medium alpha 的 roughness/one-bound、complementary beta 的 divisor bound 等真实条件，不能由本候选一并宣称闭合。

末端仍是 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的同一 `h₁₀₁₁`：

\[
\forall\delta>0,\quad \forall^{\mathrm{eventual}}N,\quad
\mathrm{Even}(N)\Longrightarrow
\Upsilon_{10}(N)+\Upsilon_{11}(N,E(N))
\le (b_{1011}+2\delta)\,\mathrm{singularNormalization}(N).
\]

该终端是已存在的条件组合 API，不应再建一条假设同样解析上界的 wrapper 链。

## 2. 原稿依据与精确目标

冻结稿 `coefficient-appendix.tex` 第 303 行（medium checks 表的 **Three modulus factors**）要求 normalized group convolutions separate、one-bounded，且保留 **residue-coprimality support**。第 295 行指定 complete scale 为 `x = U V`，residue 为原目标 `N`；第 193–216 行固定原 group/factorial/beta 归一化。该要求属于原系数许可的一部分，不是新解析假设。

本候选应沿用 C11 的完整 literal 参数和 lets，保留：

- `P := atomSlotSets N cap w Z aP bP aR bR labels`；
- `Q := labelSet N cap w Z aP bP aR bR`；
- 原 `out := groups N B eta bP (fun i => bR (labels i)) A` 和三个 `groupBlocks`；
- `G := smoothWeight N aP bP inner deltaSmooth fine cell`；
- `gamma1/gamma2/gamma3 := fun q => G q * gamma Q gi q`；
- `small := actualSmallRosserSupport N cap w`、`betaLevel := (N : ℝ)^ell`；
- 原 `Even r` 对 `actualSmallRosserPlus` / `actualSmallRosserMinus` 的选择；
- `rho3 := smallRoughRho small R3 gamma3 beta beta`，其中 `R3` 仍为原 right group 的实际 product image。

唯一需要的新结论是：

```lean
(∀ q : ℕ, gamma1 q ≠ 0 → Nat.Coprime q N) ∧
(∀ q : ℕ, gamma2 q ≠ 0 → Nat.Coprime q N) ∧
(∀ q : ℕ, rho3 q ≠ 0 → Nat.Coprime q N)
```

这里的三因子是 C10/C11 的同一实际物理族。公开命题不应替换成任意三系数族、任意 beta 或任意 group partition 的接口。必要的有限 tuple/product 辅助运算可保留私有。

### 精确 residue 口径

原 MediumAtom 应取 `residue := (N : ℤ)`，因此消费者中的 `d.residue.natAbs` 化简为同一个自然数 `N`。不能把 residue 改成 complete scale `x`、rough residual 或某个 beta-level。公开结论的方向 `Nat.Coprime q N` 正好对应 `MediumAdmissible`。

将原实系数嵌入复数并取半开 dyadic piece 后，非零 piece 先给出原实系数非零，便可消费上述 coprime 结论。不得因此再把 `Nat.Coprime q N` 作为真实 atom 的未证 caller 前提。

### 同一 mesh 与 beta 参数

上述 coprime 属性只来自实际 prime carrier 对 `N` 的排除和 small-prime support，不需要 endpoint mesh budget、Trace、disjointness、order/cube 条件或新的 `N` 下界。因此它应能直接用于 C10 已选的同一个 mesh，不必另选 mesh，也不必从 C10 不公开的 `hmesh` 中取信息。

仍按 C11 的字面接口取 `ell := nu * epsilon`。C10 的局部 `ell := physicalResidual ...` 属另一用途，不应混同。虽然 coprimality 本身不依赖 beta-level 的数值，这一实例化仍需保持实际系数身份。

## 3. 已有供应者与只需补的差异

本地实读表明以下原材料可直接复用：

| 原供应者 | 已有内容 | 对本候选的作用 |
| --- | --- | --- |
| `RoughPrimeUniverse.mem_roughPrimeFinset` | 原 member 同时有 `p.Prime` 和 `¬ p ∣ N` | 每个原标记或 rough prime slot 与目标 N 互素 |
| `PresievedFineLabelPrimeBoxes.finePrimeSet` | 仅对同一个 `roughPrimeFinset N ...` 加半开 endpoint filter | fine-label membership 保留同一目标排除 |
| `OriginalWWholeAtomNormalized.labelSet` | 标记标签取原 roughPrimeFinset，其他标签取原 finePrimeSet | 所有实际 normalized group 所用 prime labels 都保留目标排除 |
| 原 `actualPrimeSlotBox` / raw tuple fibre | 原 gamma 的分子就是实际 finite fibre cardinality | 非零 gamma 可回到某个原 tuple product；因子互素在有限乘积下保持 |
| `actualSmallRosserSupport_coprime_target` | `e ∈ actualSmallRosserSupport N cap w → e.Coprime N` | 原 small 因子与同一 N 互素；无需另证明 beta cutoff |
| 原 `smallRoughRho` 有限 pair fibre | 一个非零值来自某个原 pair term，乘积满足 `e*d=q` | 把原 small 因子和 actual right-group product 的 coprime 结论相乘 |

复用时先查精确 slot-product/coprime 或 gamma/coprime helper；若已经存在，不复制 elementary product 证明。C11 的旧 helper 返回 size/positivity，并非一个 coprime supplier，不能从大小界推出互素。

`P2OriginalLowerWMediumCoefficients.carrier_group_nonzero_coprime_target` 和 `attached_W_group_nonzero_coprime_target` 已有相近功能，但它们的系数分别为 `carrierGroupCoefficient` 与 `attachedThirdCoefficient`，使用 rounded/carrier mask 的另一套实际定义。当前没有读到一条已验收的字面身份把它们变成 C10 的 `G * gamma` 和 `smallRoughRho`；因此不能仅凭名称相似直接计为本候选已证，也不应为强行复用而新建整条系数同一性框架。

这是对实际相关文件集合的有界核对，不是对全仓库“没有精确供应者”的穷尽断言。根执行者仍应使用当前对象和必要文件核实有无 exact supplier。

## 4. 为什么不先新增 dyadic / whole-family 包装

现有 `P5UniqueHalfOpenDyadicFactors.lean` 已有 `reconstruct`、`piece_support`、`piece_unit`、`piece_coprime`、`active_length_le`、`length_one_le`、`block_bank_card` 和 `numeric_downward`。因此 support 完成后，单纯将 C11 与这些声明拼成一个公共 wrapper，不自动形成新的必要数学闭合。

该文件的本地副本仍有 source-only 标头；本审核没有检查它的实际编译对象。应由主执行按真实缓存与回执判断可直接复用还是仅需对已有源码作必要验收，不能凭标头回退已有验收，也不能凭源码直接给形式化 credit。

`piece_coprime` 本身明确接受一个 `hc : ∀ n, f n ≠ 0 → Nat.Coprime n N`。正是当前实际三组需要供给的原始 premise；再定义一个同样接受 `hc` 的 wrapper 没有消除这个缺口。

旧 `exists_actual_W_whole_box_medium_threshold` 已提供原 `betaEndpointFactors` 的四项严格 NumericGates，但仍保留原 local-scale、`A = innerQuery ...`、endpoint ordering 和 rough whole-cell 几何条件。C11 的点态 support 可用 `active_length_le` 与 `numeric_downward` 向下运输，不能据此宣称这些几何前提或同一 witness 的全族 MediumAdmissible 已自动满足。

## 5. 不得跨越的原范围边界

1. 保留实际标记/rough carrier 中的 `¬ p ∣ N`；不新加一个任意 coprime mask 来替换原系数。
2. 保留原 beta parity、smooth weight 和每标签 factorial。证明非零乘积导致相应原 gamma 非零，不必另要求 G 非负或 G 不消失。
3. coprime 性质在 small carrier membership 上确实成立，这是 `actualSmallRosserSupport_coprime_target` 的已有结论；不同于 C11 的 beta-level 上界，后者必须从非零 beta 获得。不能混淆这两类依据。
4. 物理 `Fret q := if Squarefree q then retainedRoughTest ... H q else 0` 保留。得到 `(q,N)=1` 不意味着 global Squarefree 或 rough selector 可删除。
5. 原稿 223–231 只允许在 analytic tensor expansion 中移除 squarefreeness，并单独支付 collision、exact-product-zero 与 divisor 成本。outer/inner cell 差异仍需原 wall 支持与算术预算；连续零测性不能删去 boundary primes。
6. 原稿 295–308、511–639 中的 common complete scale、alpha auxiliary SW、complementary divisor/mixed-moment 截断、moving-residue phase、Fourier norms、prime-power/trim/no-medium/low-rank 分支均不由此闭合。
7. `RestrictedMediumObligation` 保留固定 family 常数和 UniformAuxiliarySW 的原量词顺序。本地目标定义文件不提供该全局估计的证明；其他已有 B 线真实供应者可直接复用，但不得把所缺解析估计塞进新的公开 caller 假设并称为本轮进展。
8. C11 的 21 个 source/object 绑定与 2 个 inherited runtime-only 来源边界继续保留。复用这些对象的后续新定理核验不应反向虚认两个历史对象的编译源码绑定。

## 6. 有界准入票与成本选择

| 项目 | 本轮允许的范围 |
| --- | --- |
| 稿内 exact goal | 同一原 W gamma1/gamma2/rho3 的非零值仅出现在与 N 互素的模数上 |
| 真实直接消费者 | `MediumAdmissible` 的三项 `gamma ≠ 0 → Coprime q residue.natAbs`；既有 dyadic `piece_coprime` |
| 更远的原消费者 | 同一有限物理 coefficient family 的 restricted-medium/PP 连接，最后进入原 `h₁₀₁₁` |
| 优先复用 | 原 prime carrier target exclusion、slot-product/fibre、Rosser-support coprime 与 Nat product coprime API |
| 最小新增接口 | 若 exact supplier 缺失，只导出上述三组 actual coprime 支撑；必要私有 helper 不推广公开族 |
| 新 caller 假设 | 0；尤其不添加 hmesh、hdis、analytic bound 或已假设的三组 coprime |
| 原 completion 路线 | 解析与 selector/wall 等成本仍未知，不在本候选中展开 |
| 直接复用/适配路线 | 预期一个局部实际系数适配；既有四 gates、C8/C10/C11 与 dyadic 库均不重写 |
| reduced-budget 路线 | 无需改变 S1 精度、原公式、beta 参数、支持或数量范围 |
| 验收计划 | exact final public type + helper/value edges、公理检查、strict compile、独立 kernel，沿用既有增量归档恢复 |
| 停止信号 | 发现同 actual exact theorem 则改为直接复用；需要新解析/geometry 假设才可成立则停下重审，而非塞入公开前提 |

新增证明与编译成本在本报告时尚未支付；最终耗时和声明数量须按真实执行记录，不在此预测为已完成。

## 7. Terminal delta

- **Active phase/root：** S1，原 b=3/4 正性根；原 F086 仍 OPEN。
- **Goal：** 同一实际三组系数的 residue-coprime support。
- **Before：** C10 norm/identity/one-bound 与 C11 endpoint support 已验收；实际三组的 Medium coprime premise 尚未由本次所读 exact API 导出；其余原 geometry、selector/wall 与解析义务保持原状态。
- **Reused：** 原 carrier 排除、原 Rosser support coprime、原 tuple/fibre 和有限乘积性质；不重证旧四 gates 或 norm。
- **Verified progress in this review：** 找到明确稿内来源与实际消费者 premise，完成有界范围准入；没有新 Lean 验收。
- **After successful candidate acceptance：** 仅删去上述 actual coprime premise；不删去其余 Medium、SW/PP、selector/wall 或 h₁₀₁₁ 义务。
- **New finite coverage：** 0。
- **Root closed：** 否；新原公式闭合、新 S1 终端闭合仍为 0。
- **Next indispensable action：** 精确检索同实际 coprime supplier；若缺，仅证明这一实际支撑接口，并通过原 `(N : ℤ).natAbs = N` 口径接入消费者。

## 8. 本地实读来源身份

| 文件 | SHA-256 |
| --- | --- |
| `recovery7/research_scope/coefficient-appendix.tex` | `267af54481f344e806d4cb3ad602aa7f32020b930845e2aa152b7daaa2f9a440` |
| `recovery7/repo/ImbalancedChen/P5OriginalElevenEventualAssembly.lean` | `fe9f3612342efd20a130513ea43343bb72818a54b4a53493546d562126aa63dd` |
| `work11/src/ImbalancedChen/P5OriginalWPhysicalSupport.lean` | `4cc23ce85017d7e9135ac70803276140316df21d08350385311b80d37fdddb63` |
| `work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean` | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| `work11/reuse-sources/Part3DistributionTargets.lean` | `a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc` |
| `work11/reuse-sources/P5UniqueHalfOpenDyadicFactors.lean` | `e9cd584e309c1f9e7c1fc44e33a2c1387bf266b11d7402d77049dfb94a1a5fd0` |
| `work11/runtime-sources/P5OriginalWWholeAtomMediumGates.lean` | `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2` |
| `recovery7/research_scope/P2OriginalLowerWMediumCoefficients.lean` | `8ac13f5e94e0e7fea399063f52261b2e49b6c68e86c68ad4f340c7d41488bf3d` |
| `work11/reuse-sources/RoughPrimeUniverse.lean` | `3d716d89548e2e453e96c598481db2f62ae1c76e7f092a960e490a4b70688e58` |
| `work11/reuse-sources/ActualSmallRosser.lean` | `0dbcd4e45ededb9edfb601d8249cc554b3e53291985c09557ed2a9f5d4fb2cdf` |
| `work10/old-sources/P5OriginalWWholeAtomNormalized.lean` | `c8a806e82942e8dda10a2e78ca643b61a76fa645ad31faef16a5c2065aadabbe` |

这些 SHA 证明本审核读取的文本身份；除已有验收记录明确绑定的项目外，不自动赋予上述文件新的 source/object provenance。
