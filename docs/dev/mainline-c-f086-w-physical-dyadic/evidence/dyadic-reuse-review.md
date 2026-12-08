# C13：原 W 的整数 dyadic 重组复用与真实消费者

日期：2026-12-08。主执行核定基线为 `2cf074f26dafbb756cf4fdfc6c3110afc9ccaf01`，分支 `codex/mainline-c-f072-20261201`。用户约束是继续主线 C，不扩大证明范围。

本子任务读取本地已取回的源码、C11/C12 报告及实际运行对象检查记录，并按主执行确认的最小目标写候选。没有调用远端编译、网络查找、Git 写操作或修改已验收源文件。候选的编译、依赖、公理、独立内核与交付状态由主执行的实际回执决定。

## 1. 决策与原稿必要性

**选择：验证现有 `P5UniqueHalfOpenDyadicFactors` 的缺失验收证据，然后仅将原实际 `Wsum` 精确改写为 Part3 的三因子 dyadic carrier 求和。**

分类为 `VERIFICATION_ONLY` 加 `MINIMAL_ADAPTER / SOURCE_INSTANTIATION`。既有单系数 dyadic 重构源码不能重新计作新数学；真正新增消费连接是把 C10 所用的原产品 carrier 转成 `Part3.factorCarrier`，并保留每个有符号项。

冻结稿 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/coefficient-appendix.tex`：

- 第 272–281 行：第三组附着小 beta 后，以 dyadic subdivision 得到 restricted Medium 的三个长度；原 scalar norm 在 N 增长前固定。
- 第 300 行：完整卷积尺度 `x=UV` 与 residue `N`。
- 第 303 行：三独立 normalized group convolutions、一界、保留 residue-coprimality support；marked multiplicities 在外部 scalar。
- 第 304 行：四个严格 size tests 来自原 monomials、容量、beta attachment 及 rescaling。
- 第 306 行：对数个 charts 的求和误差须由更强的局部对数精度支付；prime powers、squarefree collision 和精确 product=N 分开处理。

因此，本轮有限精确重组是原 coefficient 到 Medium 的必要步骤，但不能据此宣称 dyadic chart 渐近误差已支付或 full Medium 已完成。

## 2. 原消费者和确切类型差异

`OriginalWScalarNorm.exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm` 的实际 atom summand 是：

```lean
∑ a ∈ R1, ∑ b ∈ R2, ∑ q ∈ smallRoughModuli small R3,
  scalar * gamma1 a * gamma2 b * rho3 q * Fret (a * b * q)
```

`R1/R2` 是真实 `actualPrimeSlotBox` 的 `List.prod` image，第三因子是原 `smallRoughModuli`。C11 已证实际非零系数支撑在原 `betaEndpointFactors` 以下，但这种全局上端支撑并非一个固定 `factorCarrier [Q,2Q]`。

`Part3.MediumAtom.signedError` 则是：

```lean
∑ q1 ∈ factorCarrier d.Q1, ∑ q2 ∈ factorCarrier d.Q2,
  ∑ q3 ∈ factorCarrier d.Q3,
    d.gamma1 q1 * d.gamma2 q2 * d.gamma3 q3 * d.discrepancy (q1 * q2 * q3)
```

必要连接是原 W 的有限三系数和可以按独占 dyadic blocks 重组为这一 carrier 形状。重组不更换 `Fret` 为 discrepancy，不声称已提供真实 signed discrepancy；alpha/beta、完整尺度、SW、phase、selector removal、wall/collision 和误差连接保持各自边界。

`Part3.exists_physicalS2_medium_gevreyWindow` 还要求完整 `MediumAdmissible`、辅助 split D、Rs/H、lambdaTrim、原 Gevrey cutoff 和 primitive support。它证明的是实际 S2 减零模，并不是原 W 的全部 signedError 或 PP。不能把这个已有 theorem 用作本轮不存在的完整解析终点。

## 3. 既有 dyadic 供应者足够覆盖的部分

现有 `P5UniqueHalfOpenDyadicFactors.lean` 的内容为：

| 既有声明 | 可直接复用的确切事实 |
| --- | --- |
| `piece_nonzero` | 非零 piece 推出原 f 非零、正整数和唯一 `Nat.log2` 索引 |
| `half_open`、`upper_boundary_zero` | `[2^k,2^(k+1))` 独占；闭 factorCarrier 的上边界在本 piece 中为零 |
| `piece_support` | 非零 piece 位于原 Part3 的闭包络 carrier |
| `active_index_bound`、`active_length_le` | 实际非零 q 的索引位于有限 indices；dyadic 下端长度不超过原 endpoint |
| `reconstruct` | 从 f0=0 和原 endpoint 支撑给出精确有限函数重构 |
| `piece_unit`、`piece_coprime` | 已有一界和对同 N 互素性直接限制到 piece |
| `length_one_le`、`piece_one` | dyadic 长度至少1，单位因子1留在 k=0 |
| `block_bank_card` | 精确有限三索引 bank 基数；没有渐近 logarithmic payment |
| `numeric_downward` | 由非负且不超过原 endpoint 的下端长度，继承原四个严格 gates |

故本轮不新增上述性质的公共 wrappers，不重证原四 gates/monomials，也不造另一套 dyadic partition。

实际证据限制：`work12/runtime-probe-20261208.txt` 记录当时检查的 C11 donor namespace 没有 `P5UniqueHalfOpenDyadicFactors.olean`，当前源码 SHA 为 `e9cd584e…`。这不是整个环境或所有历史归档都不存在对象的结论。源码头的 `SOURCE ONLY` 注释也不能独自证明全局未验收。主执行若经有界相关对象/历史检查仍无可用证据，可只对这份不变源码进行必要核验。

`ActualExtendedThirdDyadicCoverage` 的 dyadic 指三维原 prefix exponent cell 的所有权、直径和 wall strip；它不提供整数模数 q 的 `Nat.log2` 拆块或真实三系数重组，因此不纳入本轮依赖。

## 4. 候选公开接口

文件 `work13/src/ImbalancedChen/P5OriginalWPhysicalDyadic.lean`，namespace `ImbalancedChen.P5Z.OriginalWPhysicalDyadic`，唯一公开声明：

```lean
actual_W_atom_dyadic_reassembly
```

C11/C12 的原参数顺序和 15 个 literal lets 全部保留：

```lean
P Q out R3 g1 g2 g3 G gamma1 gamma2 gamma3 small betaLevel beta rho3
```

只补充实际 `R1/R2`、`abc := betaEndpointFactors ... ell`、原 signed c 和三组 factorial scalar、原 `Fret`。新参数 `(L : ℝ) (H : ℕ → ℝ)` 是原 retained test 所需参数，应用中 L 仍取原 rowD；不是增加假设。`ell` 在 C10 应用仍取 `nu*epsilon`，不是局部 rough-region residual。

公开结论为：

```lean
(∑ a ∈ R1, ∑ b ∈ R2, ∑ q ∈ smallRoughModuli small R3,
  scalar * gamma1 a * gamma2 b * rho3 q * Fret (a * b * q)) =
  ∑ k1 ∈ indices abc.1, ∑ k2 ∈ indices abc.2.1, ∑ k3 ∈ indices abc.2.2,
    ∑ a ∈ Part3.factorCarrier (length k1),
      ∑ b ∈ Part3.factorCarrier (length k2),
        ∑ q ∈ Part3.factorCarrier (length k3),
          scalar * piece gamma1 k1 a * piece gamma2 k2 b * piece rho3 k3 q *
            Fret (a * b * q)
```

其中：

```lean
Fret q := if Squarefree q then retainedRoughTest N cap w Z L H q else 0
```

没有额外 caller 支撑、hmesh、hdis、Trace、analytic 或 coprimality 假设；没有重新选择 mesh。该点态有限恒等式适用于 C10 同一个 witness，连 rank=0/空 group/unit factor 都由原对象和旧 dyadic API 处理。

## 5. 两个必要私有步骤

### `actual_group_gamma_mem_carrier`

原 gamma 的非零分子需要对齐实际 occurrence word 的 slot box。复用已验收 `P5OriginalWWholeAtomNormalized` 内的 `occurrence_set_eq`、`slotBox_map`、`groupBlocks_word`、`raw_coefficient_perm`，得到原 raw product fibre 非空，从而给出真实 `List.prod` image membership。

这与 C11 的 endpoint 上界不同：consumer 此处需要在更换有限求和 carrier 时证明原系数在 carrier 外为零。旧公开 `actual_group_gamma` 虽提供 raw-factorial identity，但绑定了 hdis；本轮直接复用其已证内部身份事实，避免为这项纯有限身份额外要求 hdis。没有复制 permutation 的证明。

第三系数无需新增 off-carrier 证明：`smallRoughRho_eq_zero_of_not_mem` 已直接给实际 `smallRoughModuli` 之外为零。

### `sum_actual_carrier_eq_dyadic`

这是同一个必要有限运输步骤，分别用于三实际系数。它先用旧 `reconstruct` 展开唯一 piece，再用 `piece_support` 和实际 carrier 支撑，通过交集的有限求和补零把原 carrier 换为 `factorCarrier`。最后主 theorem 仅作有限和交换和环乘法重排。

私有参数化仅为在同一证明内复用三次；公开 theorem 的支撑和 carrier 均由 C11 原实际声明及上述原身份事实供应，不转嫁给调用者。

## 6. 成本、验收和剩余边界

| 路线 | 判断 |
| --- | --- |
| 重写四 NumericGates 或 whole-W monomials | 已有原证明，拒绝重复 |
| 给旧 piece/reconstruct/unit/coprime 再加公开 wrappers | 缺乏新增消费价值，拒绝 |
| 重做 prefix dyadic geometry 或换 mesh | 与当前有限重组无关，排除 |
| 旧 dyadic 缺证据核验 + 原 Wsum 精确 carrier 重组 | 本轮最小实际连接，采用 |
| 同一 mesh 几何输出和完整 Medium / PP | 真实后继义务，当前不展开 |

候选统计：新增公开 theorem 1、私有 theorem 2、新定义0、新 caller 假设0。候选最初版本 SHA-256 `29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19`，235行、11517 bytes；本报告记录写入时的候选身份。若编译需修正，最终 hash 和轮次以主执行回执为准。

验收需区分旧源码核验和新适配编译；审计新声明全部 type/value 直接边及传递公理，独立 kernel replay，并记录真实 source/object binding。C11/C12 及其旧依赖不需机械重编译。旧两个 runtime-only provenance 限制仍保留。

本轮有限重组即使通过，也不支付随 N 增长的 dyadic chart bank 的对数误差，不把 C10 的原固定 scalar norm 声称为 dyadic bank 的固定 scalar norm；不删除 Fret 的 retained 或 Squarefree 条件。完整 same-mesh 数值连接、alpha/beta、UniformAuxiliarySW、signed Medium / PP、wall/collision 和 density 支付仍 OPEN。F086、h1011、S1 root 闭合数保持0，新增数值覆盖0。

## 7. 本地读取身份

| 文件 | SHA-256 |
| --- | --- |
| `work11/reuse-sources/P5UniqueHalfOpenDyadicFactors.lean` | `e9cd584e309c1f9e7c1fc44e33a2c1387bf266b11d7402d77049dfb94a1a5fd0` |
| `work11/reuse-sources/Part3DistributionTargets.lean` | `a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc` |
| `work11/reuse-sources/Part3E1MediumPhysical.lean` | `195c3da246c2066b298dcfde6a2c537686cd1bc50510ec2016a38d25e97fcb72` |
| `work11/geometry-sources/ActualExtendedThirdDyadicCoverage.lean` | `2f4d8ee167d08cc3a279cda02d47e17a68d130d70c62fd9ba570bcb7f9d905ad` |

终端增量：S1 原根/F086 → 原实际 W 三因子表示 → 从原 product carrier 到 restricted Medium 的 dyadic carrier 精确身份 → 原 h1011 所需消费链。本轮只关闭这一有限表示缺口；其余真实解析和几何前提没有被隐去。
