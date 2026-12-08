# C11 support-only 目标准入

日期：2026-12-08。基底：`b7044b14ba9b7fbe6bfa2d576e5142aa10b3bb4a`。

结论：**ADMISSIBLE_MINIMAL_ACTUAL_SUPPORT_ADAPTER**。本轮新数学目标只限原 W atom 的实际 `gamma1/gamma2/rho3` 非零支撑到既有 `OriginalWWholeAtomMediumGates.betaEndpointFactors` 的坐标上界。它不包括重证 monomial/four gates、dyadic 框架、SW/PP 或任何解析根。

本记录为只读数学与范围建议；没有写 Lean proof、编译、改旧模块或推送。

## 1. 原稿来源与真实消费者

冻结 `coefficient-appendix.tex` 272–278 行要求：支付小素数附着与原 reserves 后，真实三个 modulus factors 满足 restricted medium 的四项 strict size tests。既有

```lean
OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold
```

已经为原 fixed W whole-box groups 的 endpoint triple 证明四项 `NumericGates`，其中

```lean
betaEndpointFactors N B eta u v A ell
= (wp weight out.left,
   wp weight out.middle,
   (N : ℝ) ^ ell * wp weight out.right)
```

使用的 `out` 正是 `OriginalWWholeAtomGroups.groups N B eta u v A`。新目标只需证明 C8/C10 里真实非零系数出现的整数因子落在这个 endpoint triple 以下。

已有 `UniqueHalfOpenDyadicFactors.numeric_downward` 接受三个非负实际长度、各自 endpoint 上界及旧 `NumericGates`，直接输出相同四项 gates。该 monomial 单调性不需重证；后续 dyadic lower lengths 也可以消费这些同一上界。这里的实际缺口是 coefficient support 与 endpoint supplier 的连接，不是另一个 monomial 算法。

## 2. 建议的精确公开 type

建议一个公开定理，仅保留真实对象的参数：

- `N cap : ℕ`、`B : Box`、`eta : ℚ`；
- `w Z A ell : ℝ`；
- `aP bP : Fin 4 → ℝ`、`aR bR : ℕ → ℝ`、`labels : Fin r → ℕ`；
- 原 `smoothWeight` 的 `inner`、`deltaSmooth`、`fine`、`cell`。

各 `let` 定义沿用原实际对象：

```lean
out := OriginalWWholeAtomGroups.groups N B eta bP (fun i => bR (labels i)) A
Q := OriginalWWholeAtomNormalized.labelSet N cap w Z aP bP aR bR
g1 := groupBlocks (out.left.map (occurrenceLabel labels))
g2 := groupBlocks (out.middle.map (occurrenceLabel labels))
g3 := groupBlocks (out.right.map (occurrenceLabel labels))
G := smoothWeight N aP bP inner deltaSmooth fine cell
gamma1 q := G q * gamma Q g1 q
gamma2 q := G q * gamma Q g2 q
gamma3 q := G q * gamma Q g3 q
beta e := if Even r then actualSmallRosserPlus N cap w ((N : ℝ)^ell) e
          else actualSmallRosserMinus N cap w ((N : ℝ)^ell) e
small := actualSmallRosserSupport N cap w
R3 := (actualPrimeSlotBox (atomSlotSets N cap w Z aP bP aR bR labels) out.right).image List.prod
rho3 := smallRoughRho small R3 gamma3 beta beta
abc := OriginalWWholeAtomMediumGates.betaEndpointFactors
  N B eta bP (fun i => bR (labels i)) A ell
```

所需结论恰为三个并列支撑陈述：

```lean
(∀ q : ℕ, gamma1 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.1) ∧
(∀ q : ℕ, gamma2 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.1) ∧
(∀ q : ℕ, rho3 q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ abc.2.2)
```

此处 `1 ≤ q` 是自然数条件；它服务后续 dyadic positive-integer coverage，也自然处理空 group 的 unit mass at one。若当前消费者只需上界，主执行可不另导出多余版本。

直接令 betaLevel 为 `(N : ℝ)^ell`，避免额外加入 `betaLevel = N^ell` 的调用者证明。对 C10 原实例取 `ell := nu * epsilon`，所有 beta 值与 `betaEndpointFactors` 第三坐标即定义相同。

这仍然只关于固定 slot 类型 `Fin 4 ⊕ Fin r`、实际 W `groups`、原 `groupBlocks`/factorials、原 smooth weight 和原 beta parity。不要把公开参数替换成任意 partition、任意 group word、任意 G 或任意 beta 系数。必要的一般 list/product 运算可以留在私有 helper 中。

## 3. 最小必要假设与同一 mesh

支撑证明只使用每个实际 prime slot 的 upper endpoint 和有限 fibre 的真实定义。它不需要 `Trace`、alphabet disjointness、rough ordering/cubes、capacity eligibility 或 mesh reserve。因此不应加入 `hdis`、`hcut`、`htrace`、`hmesh`、`Antitone` 或新的 selected-row 几何假设。

是否连 `1 < N` 都可省略，取决于复用到的底层 product lemma 的实际 type；直接按 Nat cast 与 `Real.rpow_nonneg` 的证明原则不需要更强 N 条件。若现成精确 supplier 要求 `1 < N`，保留 C10 已有的这一个条件即可，不为移除它另建通用 API。

**此目标对任意 `aR/bR/labels` 成立，所以尤其对任意 mesh 成立。** 对 C10 的 witness mesh 直接代入其 `logPrimeMeshPoint`、successor upper endpoints 和 `labels r J := (J ·).val` 即可。无需从 C10 导出 hmesh，也无需重新选择 mesh、修改 C8/C10 或复制其恒等式/norm 证明。

与 selected-row/C10-mesh 特化型公开陈述相比，上述真实-object 参数型避免几十个不参与支撑推导的 row/budget 前提，直接与既有 `betaEndpointFactors` 的实际签名对齐，未引入其他 policy 或替代系数。可在实际验收文件中加入同一 C10 `let` 身份的直接实例化核对，不另开发新 wrapper 链。

## 4. 复用边界与未被覆盖的具体差异

本次检视了已取回的相关源码：

- `P5OriginalWWholeAtomMediumGates.lean`：给 endpoint triple 的四 gates，没有引用实际 `gamma`、`smallRoughRho` 或它们的非零支撑。
- `P5OriginalWWholeAtomNormalized.lean`：公开 `actual_group_gamma` 将 one-bound 与 raw fibre identity 合并，并带 hdis；其 raw identity 部分并不使用 hdis。`occurrence_set_eq`、`slotBox_map`、`groupBlocks_word`、`raw_coefficient_perm` 已经私有证明了必要字面运输。
- `P5OriginalWWholeAtomBetaConvolution.lean`：给原卷积恒等式和 one-bounds；其中 `group_product_rough` 给 prime cutoff 支撑，没有 endpoint product 上界。
- `P5ActualNormalizedPrimeLabelCoefficient.lean`：`gamma` 是原 raw tuple coefficient 除以原 within-label factorial；这使 gamma 非零推出实际 tuple fibre 非空，不需要 disjointness 的 one-bound 理论。
- `ActualSmallRosser.lean`：`actualSmallRosserPlus_active` 和 `actualSmallRosserMinus_active` 均给出实际非零 beta 的 `e < L`、原 small support 和 small-prime 支撑。精确端点已确认是严格 `< L`，可以取 `.le` 接入 endpoint 上界。
- `SmallRoughAttachment.lean`：`smallRoughRho` 是实际有限 fibre sum；非零总和只需提取一个非零 summand。此支撑推导无需先使用 cutoff-separated uniqueness。
- `ActualSmallRoughAttachment.actualSmallRoughRho_ne_zero_factors` 针对的是 `fixedRoughCoefficient` 的另一实际 coefficient，不是当前 grouped smooth gamma。可复用已有 elementary pattern，不能把其 type 视为当前结论。
- `Part3ActualWSmallThirdAttachment` 的 row4/keyword 支撑使用另一套原第三出口和整数 fine-label upper endpoints；不能把它冒充本轮 `OriginalWWholeAtomGroups` + real `betaEndpointFactors` 的现成结论。

因此，在这些与当前消费者实际相关的文件中没有发现已经覆盖的同一公开支撑定理。这个结论是限定集合的复用核对，不宣称已穷尽整个仓库。

可以 `open private` 复用 old normalized 的四个已证身份 helper，从字面 gamma 得到同一原 slotBox 的 raw fibre identity；原 MediumGates 自身已有 `open private ... from ...` 的使用先例。应记录实际旧源码/对象绑定和真实 proof edges，不复制或重新证明排列理论。

## 5. 必须保留的严格边界

1. `rho3 q3 ≠ 0` 是自然的实际支撑条件。只由 `q3 ∈ smallRoughModuli` 不能推出 betaLevel 上界；该候选集合包括系数为零的项。
2. `G q * gamma ... q ≠ 0` 只需推出 gamma 非零；不用额外假设 G 非负、one-bounded 或非消失。保持 G 的原 literal smoothWeight 定义。
3. 原 residual scalar、三个 factorial、beta parity 和物理 `Squarefree/retainedRoughTest` 都不改。这个支撑定理既不移除 retained selector，也不支付 wall/collision。
4. 公理/依赖/内核验收必须覆盖新实际支撑结论；旧 endpoint gates、旧 norm 与旧排列事实只记复用。
5. F086、h1011、S1、新有限数值覆盖本项均不自动闭合。不得把 endpoint support 说成已应用 restricted medium 或已证明 signed PP。

## 6. 剩余成本选择

直接复用 old monomials/four gates、原 gamma fibre 身份、beta active lemma 和有限 nonzero summand 提取，只补三坐标实际支撑接口。它避免重付 greedy grouping、monomial reserves、C8 finite assembly、C10 fixed norm、dyadic monotonicity以及任何解析证明成本。支撑验证的具体编译耗时尚未知，最终由主执行记录。

本候选关闭后，下一步才可直接用旧 `numeric_downward` 消费该支撑；实际 same-family geometry、rough-wall/selector 误差和 SW/PP/density 输入仍须保持各自原缺口与验收状态。
