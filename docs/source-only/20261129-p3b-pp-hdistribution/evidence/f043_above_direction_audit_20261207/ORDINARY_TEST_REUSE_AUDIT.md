# 主线 B：F041 ordinary test 供应者复用审计

日期：2026-12-07。只读审计基线：`5a93693fc75782f6a4cf210e48c669ce2bcdfb9d`。

**2026-12-08 续推更新：第 10 节沿原引用链补齐小尺度高尾；原低/高两项的源层应用推导现已完整核对，可统一取固定模式权 `J₀ = 4`。这是 SOURCE_DERIVATION_COMPLETE，不是 Lean 验收；原合同、F041 与 S1 闭包状态不变。第 9 节保留上一轮部分结果。**

**2026-12-08 补充：已核对原引用中的有限四阶变换条件，完成低段及 `Y₀ ≥ 1/2` 高段的实际适用性计算；小尺度高尾与完整 Lean 实例化仍 OPEN。详见第 9 节。原八字段合同、F041 与 S1 验收状态不变。**

## 结论与范围

在该固定 HEAD 的原八字段 `ClassicalInputs` 合同、实际消费者、直接祖先和相关既有测试变换源码中，没有找到一个尚未接入、且能直接消除现有 F041 ordinary test 消费前提的已验收供应者。**本轮不新增 Lean helper，不新增数学假设，不改合同，不重证外部经典定理。数学证明增量和冻结公式 closure 增量均为 0。**

正号 Maass 中心延拓，以及实际 `spectralTest` 的支撑、端点 jets、导数代价和联合预算，已有供应者与历史验收。当前实际 `multiplier` 已使用包含该中心值的 `signedRegularTransform`。剩余缺口是原合同 `ClassicalInputs.test` 对所有实际模式、尺度和谱点给出的统一定量实例化。

本审计仅检查必要性和复用边界；未创建新定理、未修改 Lean 源码、未发起编译或内核回放。以下“已验收”均指列出的既有证据，不表示本轮重新验收了这些模块。没有把文件存在或源码可读本身当作验收。

审计输入：

- 原合同：`docs/source-only/20261129-p3b-pp-hdistribution/B_EXTERNAL_INPUTS.json` 与同目录的 `B_EXTERNAL_INPUTS.md`。
- 固定 HEAD 源码目录：`docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/`。
- 仓库：`UyNewNas/goldbach-formalization`。
- 下文所有仓库源码与证据路径均相对于该仓库根目录，均按上述固定 HEAD 读取。

## 1. 精确实际消费者

声明：

```text
ImbalancedChen.Part3.M001.F041Drappeau20261203.
  f041RestrictedMedium_of_classical_spectral_inputs
```

源码路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean
```

Git blob：`3176576378d6e4c145794a96984889b78229c589`。

该消费者的入口保留同一真实谱族的原合同：

```lean
theorem f041RestrictedMedium_of_classical_spectral_inputs
    {ι : Type*} (F : ι → MediumAtom) (B C₀ J₀ : ℕ) {σ κ c₀ : ℝ}
    (hJ : 2 ≤ J₀) (hσ : 0 < σ) (hσmax : σ < 1 / 100) (hκ : 0 ≤ κ)
    (hκmax : κ ≤ σ / 100) (hc₀ : 0 < c₀)
    (hAdm : ∀ i, MediumAdmissible B σ κ c₀ (F i)) (hSW : UniformAuxiliarySW F C₀)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (hClassical : ClassicalInputs M H E t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) (((σ / 280) / 8) / (44 * (κ + 120))))) :
    RestrictedMediumTarget F
```

实际包内选取的对象为：

```lean
let Y₀ := ActualPoissonNormalizedFSourceOnly.spectralScale
  (a.residue.natAbs : ℝ) P₀ Y Z C
let TF (z : ℕ+) := multiplier (z := z.val) (t z) (khol z) opp l Y₀
let Ctest := Creg * testWeight J₀ (l 0)
```

普通谱低段与高段前提直接由以下两行支付：

```lean
· intro v hv
  exact (hClassical.test z opp l hY₀ v).1 hv
· intro v hv
  exact (hClassical.test z opp l hY₀ v).2 hv
```

它们进入既有 `f041ActualFullCusp_packet_estimate_of_native_classical_losses` 的实际包普通谱输入，再由现有物理回代链用于 `RestrictedMediumTarget F`。因此实际缺口不是一个尚未使用的抽象中心值 wrapper。

消费者及输入登记的既有证据路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_classical_medium_20261203/README.md
docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_classical_input_registry_20261203/README.md
docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_native_classical_losses_20261203/README.md
```

## 2. 尚欠前提的原类型与量词顺序

唯一合同为：

```text
ImbalancedChen.Part3.M001.F041Drappeau20261203.ClassicalInputs
```

其参数顺序为：

```lean
structure ClassicalInputs (M H E : ℕ+ → Type)
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSpace (H z)] [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (k : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (J₀ : ℕ) (δ : ℝ) where
```

其中 `Creg : ℝ≥0` 是结构中已经固定的常数。以下是原 `test` 字段的完整类型，不是本轮建议新增的声明：

```lean
test : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y₀ : ℝ}, 0 < Y₀ →
  ∀ v : Index z (M z) (H z),
    (|regularHeight (t z) (k z) v| ≤ regularBase Y₀ →
      ‖multiplier (t z) (k z) opp l Y₀ v‖ ≤
        (Creg * testWeight J₀ (l 0)) * (1 + |Real.log Y₀|) / (1 + Y₀)) ∧
    (regularBase Y₀ ≤ |regularHeight (t z) (k z) v| →
      ‖multiplier (t z) (k z) opp l Y₀ v‖ ≤ (Creg * testWeight J₀ (l 0)) *
        (1 / (|regularHeight (t z) (k z) v| ^ 2 *
          Real.sqrt |regularHeight (t z) (k z) v|) +
          Y₀ / |regularHeight (t z) (k z) v| ^ 3))
```

必须保持先固定 `Creg`，再量化 `z、opp、l、Y₀、v`。固定测试或固定尺度后另选的常数不能替代它。该字段同时涵盖 Maass、全纯和连续谱三个分支；仅证明正号的一个中心值，也不能构造整个字段。

合同 `B-EXT-S08` 将该字段登记为 Pascadi Lemma D (3.20)–(3.21) 的实际应用：

- `external_body = OUTSIDE_FORMALIZATION_SCOPE`。
- `application_status = OPEN_OR_PARTIAL`。
- 应用要求为实际 `spectralTest` 支撑、jet 常数、同号/异号、低段零值延拓和高段界。
- 已证异常测试界及相关中心延拓须直接复用；剩余适用性不能自动视为已验证。

同一谱族、原 Fourier 行和正测度归一化仍属原合同：Maass 质量 `1/cosh(πt)`、全纯质量 `1/(2π)`、连续谱 `dt/π`。本审计没有改变这些约定。

## 3. 已有且应复用的实际中心供应者

源码路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3OriginalPositiveMaassCentralTransform.lean
```

Git blob：`c5a6d1b60f3a773649f6c9a5cb23ccb037282172`。

命名空间：

```text
ImbalancedChen.Part3.OriginalPositiveMaassCentralTransform20261110
```

关键声明原类型：

```lean
theorem plusTransform_eq_printed (ell : D4 → ℤ) (Y : ℝ) {t : ℝ} (ht : t ≠ 0) :
    plusTransform ell Y t = printedPlus ell Y t

theorem plusTransform_zero (ell : D4 → ℤ) (Y : ℝ) :
    plusTransform ell Y 0 = -8 * orderDerivativeIntegral ell Y

theorem printedPlus_tendsto_zero (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Tendsto (printedPlus ell Y) (𝓝[≠] 0) (𝓝 (-8 * orderDerivativeIntegral ell Y))

theorem signedRegularTransform_zero (negative : Bool) (ell : D4 → ℤ) (Y : ℝ) :
    signedRegularTransform negative ell Y 0 / (Real.cosh (Real.pi * 0) : ℂ) =
      (if negative then 8 * KIntegral ell Y 0 else -8 * orderDerivativeIntegral ell Y)
```

同文件还提供 `KIntegral_eq_complexOrderK`、`KIntegral_integrable` 和 `orderDerivative_integrable`，保留物理阶 `2it` 与同一 `spectralTest ell Y q / q`。正号中心极限来自真实 J 阶导数和支配收敛；没有重证经典迹公式。

历史验收证据路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_original_positive_maass_central_20261202/README.md
docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_original_positive_maass_central_20261202/compiler/final_verification_receipt.json
docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_original_maass_central_k_20261202/README.md
docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_original_maass_central_k_20261202/compiler/final_verification_receipt.json
```

对应 README 记载严格编译、公理审计和独立内核回放，并明确 F041 仍为 OPEN。它们证明的是原中心标量、积分和极限，不能被解释为整个实际普通乘子定量界已经实例化。

## 4. 中心值已经进入实际 multiplier

源码路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualSquareE2W4DrappeauSignedTrace.lean
```

Git blob：`fcd1b015e6ca2bfed6361dead6adca27e8a36ced`。

当前实际定义为：

```lean
def multiplier {z : ℕ} {M H : Type*} (t : M → ℝ) (k : H → ℕ)
    (opposite : Bool) (l : D4 → ℤ) (Y₀ : ℝ) : Index z M H → ℂ
  | .inl v => signedRegularTransform opposite l Y₀ (t v)
  | .inr (.inl v) =>
      if opposite then 0 else 2 * I ^ k v * moment (k v - 1) (spectralTest l Y₀)
  | .inr (.inr b) => signedRegularTransform opposite l Y₀ b.2 / 4
```

被调用的定义为：

```lean
def signedRegularTransform (negative : Bool) (ell : D4 → ℤ) (Y t : ℝ) : ℂ :=
  if negative then 8 * (Real.cosh (Real.pi*t) : ℂ) * KIntegral ell Y t
  else plusTransform ell Y t
```

因此不存在一个尚未完成的“把正确中心定义接入 actual multiplier”步骤。连续项的 `/4` 也已在实际定义中保留。

历史验收与归一化说明路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_drappeau_signed_trace_20261203/README.md
```

## 5. 实际测试支撑、jets 和联合预算已经存在

### 5.1 全模数实际测试 jets

源码路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3OriginalFullModulusTestJets.lean
```

Git blob：`ae2ca6dea93aef5ff94d51ce26152c42b3813c84`。

命名空间：

```text
ImbalancedChen.Part3.OriginalFullModulusTestJets20261102
```

关键声明原类型：

```lean
theorem spectralTest_tsupport_strict (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    tsupport (spectralTest ell Y) ⊆ Ioo (Y / 16) (16 * Y)

theorem spectralTest_all_endpoint_jets (ell : D4 → ℤ) {Y q : ℝ} (hY : 0 < Y)
    (hq : q ≤ Y / 16 ∨ 16 * Y ≤ q) (n : ℕ) :
    iteratedDeriv n (spectralTest ell Y) q = 0

theorem spectralTest_div_q_integrable (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Integrable (fun q : ℝ => spectralTest ell Y q / (q : ℂ))

theorem spectralTest_jet_bound (n : ℕ) (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y)
    (q : ℝ) :
    ‖iteratedDeriv n (spectralTest ell Y) q‖ ≤
      testJetConstant n * (1 + |(ell 0 : ℝ)|) ^ n / Y ^ n
```

该文件还提供 `spectralTest_iteratedDeriv`、`actual_weighted_test_jets_summable` 和 `actual_weighted_test_jets_budget`。每个固定导数阶的测试代价已有实际源供应者。

### 5.2 占据的实际 cusp 包

源码路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualCuspTestBudget.lean
```

Git blob：`26948be8bad0fab037d574d5d95f595531cbc7fb`。

精确声明名：

```text
ImbalancedChen.Part3.M001.f041ActualCuspTests_admissible_and_budget
```

该声明的量词顺序是先固定有限阶 `d` 和 `ε > 0`，再取得统一的 `K、x₀`，最后遍历实际原子、所有者参数、Fourier 块、两个符号及 dyadic 频块。对两个原实际 carrier 非空的包，它给出：

- 实际 `Y₀ = spectralScale A P Y Z C` 为正。
- 所有模式 `ell` 的 `spectralTest ell Y₀` 光滑、紧支撑于 `(Y₀/16,16Y₀)`、`dq/q` 可积，且所有端点 jets 消失。
- `‖actualCoeff (P*D/C) σ ell‖ * f041CuspModeJetSeminorm d ell Y₀` 可求和。
- 对上述模式加权和的平方给出 `K * a.scale^ε` 预算。

这里的实际 seminorm 定义为：

```lean
def f041CuspModeJetSeminorm (d : ℕ) (ell : D4 → ℤ) (Y₀ : ℝ) : ℝ :=
  ∑ n ∈ range (d + 1), Y₀ ^ n *
    sSup (Set.range (fun t : ℝ => ‖iteratedDeriv n (spectralTest ell Y₀) t‖))
```

历史验收证据路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/evidence/b16_f041_cusp_test_and_frame_20261202/README.md
```

上述测试合格性和预算不等于 Bessel 变换的完整低段/高尾估计。当前合同没有一个已验收的中间调用入口，把这些前提直接转成原 `ClassicalInputs.test` 字段。

## 6. 已核对的近似供应者及其精确不足

### 6.1 固定测试的快速衰减

源码路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3ActualPrescribedPositiveJ.lean
```

Git blob：`51c1a09d0d9d7ddd4e3e93f901289788edb1da5c`。

原声明：

```lean
theorem fixed_regular_decay (ell : D4 → ℤ) {Y : ℝ} (hY : 0<Y) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t : ℝ,
      ‖positiveWeight (spectralTest ell Y) t‖*(1+|t|)^n≤C
```

这里先固定 `ell、Y、n`，再选择 `C`。合同需要先固定 `Creg`，再量化所有 `ell、Y₀、v`。不能交换这两个量词次序，也没有从该声明获得消费者所需尺度依赖的证据。

### 6.2 有界高度窗内的 J 核对数上界

源码路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3ActualJCriticalLogBound.lean
```

Git blob：`8f35b48b5f61481c6ab2bc068d8365dbf66ac793`。

原声明：

```lean
theorem exists_criticalJRealKernel_log_bound {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∀ t : ℝ, |t| ≤ T →
      ‖criticalJRealKernel q (t : ℂ)‖ ≤ C * (1 + |Real.log q|)
```

常数可随固定高度窗 `T` 改变。该结果用于中央极限中的支配收敛，没有消费者要求的统一 `1/(1+Y₀)` 衰减，也没有统一高谱尾。

### 6.3 固定测试的全纯阶乘界

源码路径：

```text
docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/Part3ActualPositiveHolomorphicWeights.lean
```

Git blob：`8f588385dfcf48605e660d77fabee15b75eeb614`。

原声明：

```lean
theorem moment_factorial (ell : D4 → ℤ) {Y : ℝ} (hY : 0<Y) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      ‖moment n (spectralTest ell Y)‖≤C*(8*Y)^n/(n.factorial:ℝ)
```

它也在固定 `ell、Y` 后选择常数，不能代替原合同中统一的普通测试字段。

以上三项是当前源码中的实际声明。本审计没有为这些单项追加独立验收，也没有将其弱于目标的类型宣传为 full ordinary test 的供应者。

## 7. 零值扩张为什么不是本轮可准入的新 helper

正号中心大小界在原合同中的具体目标是：

```text
‖-8 * orderDerivativeIntegral ell Y₀‖
  ≤ (Creg * testWeight J₀ (ell 0)) * (1 + |Real.log Y₀|) / (1 + Y₀).
```

已证的 `printedPlus_tendsto_zero` 可以将一个统一的、非零参数处成立的低段界延拓到该中心目标。但当前八字段接口没有一个独立的、已验收的“非零版 Pascadi 界”供应者；现有 `test` 字段已经包括零点。

因此：

1. 若使用完整 `hClassical.test` 再推出中心大小界，只是重复现有输入。
2. 若为新 helper 另加 uniform 非零低界假设，则该假设没有当前实际消费者可用的既有供应者；这不会减少现有缺口。
3. 若重新从实际 J/K 核证明完整 uniform ordinary bound，则会进入原合同排除的外部经典定理本体范围。

既有登记已明确区分了这两件事：正号中心延拓已核验，但整套实际常规乘子和统一测试常数仍须实例化。

## 8. 本轮决定与继续工作的必要条件

本轮拒绝新增重复中心值、支撑或条件型扩张 helper。保持原八字段合同、同一真实谱族要求及 F041 OPEN 状态。

只有发现一个原准入外部输入的精确 Lean 应用入口，能够以现成实际测试支撑、jets、归一化和中心结果产出第 2 节的原 `test` 字段，才形成可直接接入当前消费者的新最小目标。目前已检查材料没有提供该入口。

本审计结论是有限范围的供应者/消费者核对，不是对全部数学可能性的否定，也不是将外部定理未形式化本体改列为本轮待证工作。

最终增量：新增审计记录 1 份；新增 Lean 声明 0；新增数学证明 0；新增冻结公式 closure 0。

## 9. 2026-12-08 补充：原引用中的有限四阶应用与精确剩余范围

本补充固定源码基线为 `543aee20a8493768f901efeac3df120da9fd55ca`。
第 1–8 节的 Lean 供应者、原八字段合同及历史验收边界保持有效。
本次新增的是**原外部输入的部分适用性推导**；不是新 Lean 供应者，不把整个
`ClassicalInputs.test`、F041 或 S1 根结论标为 PASS。

### 9.1 原文有限阶条件

核对同一已登记 Drappeau 论文的 Lemma 4.4、(4.9)–(4.12)：
[S. Drappeau, arXiv:1504.05549v4](https://arxiv.org/abs/1504.05549v4)，
44 页排版的第 11–12 页（[PDF](https://arxiv.org/pdf/1504.05549v4)）。
同时直接视觉核对既有[作者 PDF](https://drappeau.perso.math.cnrs.fr/documents/divtm-siegel.pdf)
的第 13 页（48 页排版，SHA256
`d729c2e418200873286c1e8365ca9f3c02affcbe45bba1a017c29e2b5d77443d`）。
两份排版的上述公式与四阶条件相同；不将其声明为相同 PDF 二进制。
这篇论文已用于原合同的迹公式和普通谱大筛；这里只补充 S08 的原应用说明，
不增加第九个输入，不替换 Pascadi Lemma D 的原低段/高段目标。
原文明确要求导数阶数 $0\le j\le4$，并在证明中说明衰减因子只需这四阶。

固定支撑比较常数及上述导数上界后，令 $C_D>0$ 表示原引理的统一常数。
对 $Y>0,T\ge0$，记其主界为

$$
D(Y,T)=\frac{1+|\log Y|}{1+Y}
       \min\left\{1,\frac{1+Y^{3/2}}{1+T^3}\right\}.
$$

分母为 $1+T^3$。原文左侧包括
$|\dot\varphi(t)|+|\widetilde\varphi(t)|/(1+|t|^{\kappa_D})
 +|\check\varphi(t)|$；
在当前平凡特征的 $\kappa_D=0$ 下，正号变换须吸收因子 $2$。
这里 $\kappa_D$ 仅指原论文的奇偶参数，不改变 Medium 参数。

### 9.2 直接复用实际测试的四阶预算

令 $f=\texttt{spectralTest}\ \ell\ Y$、
$W=1+|\ell_0|\ge1$，以及
$M_4=1+\sum_{j=0}^{4}\texttt{testJetConstant}(j)>0$。
第 5 节既有 `spectralTest_jet_bound` 给出

$$
Y^j\|f^{(j)}\|_\infty
 \le \texttt{testJetConstant}(j)W^j
 \le M_4W^4 \qquad(0\le j\le4).
$$

故 $f/(M_4W^4)$ 满足原引理的有限四阶条件，常数先于 $\ell,Y$ 固定。
既有 `spectralTest_tsupport_strict` 给出固定比例支撑
$(Y/16,16Y)$；该比例可统一吸收到 $C_D$，不依赖模式或尺度。
光滑性、紧支撑及端点 jets 直接复用第 5 节供应者。
这里没有要求以一个 $W^4$ 同时控制所有阶导数。

实际三个普通谱分支与原文 (4.9)–(4.11) 的比较为：

| 实际分支 | 与原文的关系及常数 |
|---|---|
| 正号 Maass | 非零谱参处为 $\widetilde\varphi(t)$，引理左侧的分母带来因子 $2$。零点复用 `printedPlus_tendsto_zero` 和 `plusTransform_zero`，将同一非零处低界取极限。 |
| 异号 Maass | 为 $\check\varphi(t)$，无需新增归一化因子。 |
| 连续谱 | 为相应实际 Maass 变换的 $1/4$，保持现有正测度与定义。 |
| 全纯谱 | 异号时为零；同号范数为原文 $\dot\varphi(k')$ 范数的 $1/2$，其中 $k'=(k-1)_{\mathbb N}+1$。 |

全纯分支取 $k'$ 是为匹配当前 `moment (k - 1)` 的自然数截断减法。
有 $k'\ge |(k:\mathbb R)-1|$，包括 $k=0$ 时两者均为 $1$；
可能不同的 $i$ 的相位只比较范数，不声称两个复值表达式恒等。
由于 $D(Y,T)$ 随非负 $T$ 不增，可用消费者的原高度。
以上归一化沿用现有 signed trace 和中心延拓源码，不改实际谱族。

因此，在这项原文应用计算中，各实际分支具有共同主界

$$
\|\texttt{multiplier}\|
 \le 2C_DM_4 W^4 D(Y,T),
\quad T=|\texttt{regularHeight}|.
$$

`testWeight 4 (ell 0)` 正是 $W^4$。
此处局部计算允许取 $J_0=4$，或任何 $J_0\ge4$；
它不是整个八字段合同均能取 $J_0=4$ 的证明。

### 9.3 已落实的低段与 $Y\ge1/2$ 高段计算

实际阈值为 $\texttt{regularBase}(Y)=\max(1,2Y)$。

定义依据是既有 `Part3RegularCumulativeShellPayment.lean` 源文件
（本地内容 Git blob `5a5d0572e4db2a9825523f8cc8e89b92bfe2170b`）；
当前基线的 `P3BM001ActualSquareE2W4RegularFiniteLoss.lean`
（blob `27bb5b251bfd3937fb225a51f286b3faa87018d9`）在 `hK` 中直接
展开此定义并按 `max 1 (2*Y₀)` 支付。这里分别记录既有定义来源与当前消费者，
不声称已在当前树中定位前者的独立源码路径，也不新增其编译验收。
`testWeight` 则直接核对当前基线的 `Part3ActualSampledFourierLattice.lean`
（blob `2aee85f44d0e05011d133865cf746b1688e1c98e`）。

低段直接由 $D(Y,T)\le(1+|\log Y|)/(1+Y)$ 得到；
因此可保持第 2 节的原低段目标、统一常数和零值延拓。

高段令
$A(Y)=(1+|\log Y|)(1+Y^{3/2})/(1+Y)$。
当 $Y\ge1$ 时，

$$
\frac{1+Y^{3/2}}{1+Y}\le\sqrt Y,\qquad
1+\log Y\le2\sqrt Y,
\quad\text{故 }A(Y)\le2Y.
$$

第二个不等式由 $\log u\le u-1$、$u=\sqrt Y$ 得到。
当 $1/2\le Y\le1$ 时，第一个比值不超过 $1$，且
$1+|\log Y|\le1+\log2<2\le4Y$。
所以 $Y\ge1/2$ 时始终有 $A(Y)\le4Y$。
在原高段 $T\ge\max(1,2Y)$ 上，

$$
D(Y,T)\le\frac{A(Y)}{T^3}
 \le\frac{4Y}{T^3}
 \le4\left(T^{-5/2}+YT^{-3}\right).
$$

因此共同常数 $8C_DM_4$ 支付本节低段及 $Y\ge1/2$ 的高段；
对 $J_0\ge4$ 可直接用 $W^4\le W^{J_0}$。
这是原实际测试族的定量应用计算，不是 Lean 编译或内核验收。

### 9.4 剩余范围及不能使用的推断

本路线尚未覆盖的尺度与谱高恰为

$$
0<Y<1/2,\qquad T\ge1.
$$

取 $T=1$（确实属于该范围的原高段），则

$$
D(Y,1)=\frac{(1+|\log Y|)(1+Y^{3/2})}{2(1+Y)}
 \longrightarrow\infty\quad(Y\downarrow0),
$$

而原高段主界 $T^{-5/2}+YT^{-3}=1+Y$ 有界。
所以不存在统一常数将这份印刷主界直接压入原高段主界。
这只排除了该主界比较步骤，**不说明真实变换估计或原 `test` 字段为假**。

现成的小参数供应者仍不能替代这一步：

| 既有声明 | 不足 |
|---|---|
| `exists_generalJ_imaginary_small_q_bound` | 常数在固定 $t$ 后取得，没有对全部 $T\ge1$ 的统一衰减。 |
| `actual_normalized_K_small_argument_bound` | 仍含 $1-\log(q/2)$；原实际变换还有 $\cosh(\pi t)$。 |
| `exists_criticalJRealKernel_small_q_bound` | 保留有界高度窗的常数及对数因子。 |
| `fixed_regular_decay` | 常数在固定 $\ell,Y$ 后取得，量词顺序不足以供应原共同 `Creg`。 |

下一必要应用条件是：从原准入文献/既有供应者中落实这个小尺度范围的
统一高谱尾及某一固定有限阶依赖 $J_*$，常数先于模式、尺度与谱点。
不要求 $J_*=4$；若 $J_*>4$，已有任意固定阶实际 jet 预算仍可复用。
不可额外假设实际 $Y\ge1/2$，不可改写原高段目标，也不可把所需结论
新增为结构字段。外部 Bessel 估计的证明本体仍在原范围之外。

### 9.5 本次验收边界与 terminal delta

| 项目 | 本次结果 |
|---|---|
| Active phase/root | S1 $b=3/4$ 的 B 线实际上界；原冻结公式及 S2 不变。 |
| Goal / real consumer | 原 S08 `ClassicalInputs.test` → `f041RestrictedMedium_of_classical_spectral_inputs`。 |
| Missing before | 全模式/尺度/谱点统一测试界的实际实例化；现有接口缺少可直接调用的变换证明入口。 |
| Reused accepted suppliers | 第 3–5 节中心延拓、原 actual multiplier、支撑、jets 与实际加权预算。 |
| New source-application progress | 有限四阶依赖已核对；完成原低段和 $Y\ge1/2$ 高段的常数、归一化与量词计算。 |
| New verified Lean ancestors / finite coverage | 0 / 0。 |
| Missing after | 小尺度 $0<Y<1/2,T\ge1$ 的统一高尾应用及完整 Lean 输入构造；其他原八字段应用、`hAbove` 和原 A 上界整合义务未改变。 |
| Root / F041 / S08 acceptance | 均不因本补充关闭；S08 维持 OPEN_OR_PARTIAL。 |
| Build / axiom / kernel evidence | 本次没有新 Lean 源码、声明或编译对象；没有发起编译、公理审计或内核回放，也没有追加验收标签。 |
| Next indispensable action | 精确落实原小尺度高尾的固定有限阶应用依据，并接回同一实际输入；不重证外部定理本体。 |

剩余成本选择：直接复用现成实际 jets、中心值与 signed trace，补充原文适用性，
无需重建任何依赖。单独新增“有统一非零界则有中心界”或归一化 wrapper
不会减少缺失输入，仍不准入。把高尾改成只覆盖 $Y\ge1/2$ 也不能供应当前消费者。
本次原冻结公式新增闭包 **0**，S1 根结论新增闭包 **0**。


## 10. 2026-12-08 续推：补齐小尺度高尾的原输入应用

本节固定工作基线为 `b4eb5a319c94ab555e4bf6c81430309f2d36e86e`。
本节补齐第 9 节留下的小尺度**源层适用性推导**：原实际普通测试的低段和高段
均可统一由 `testWeight 4` 支付。尚未生成 `ClassicalInputs.test` 的 Lean
证明项；原接口仍按既有八字段显式输入使用，正式验收保持 OPEN_OR_PARTIAL。
F041、其他原字段、实际 `hAbove` 和 S1 根不因本节关闭。

### 10.1 同一原引用链中的参数化估计

Drappeau Lemma 4.4 的证明直接指向 BHM07b Lemma 2.1。
核对 Blomer–Harcos–Michel，*A Burgess-like subconvex bound for twisted
L-functions*，[作者 PDF](https://users.renyi.hu/~gharcos/burgess.pdf) 第 6–7 页，
Lemma 2.1、(2.9)–(2.14) 与 Remark 2.1。
已读 PDF 为 31 页、613598 bytes，SHA256
`269dd6bf9e482bf79036c560645fe34f47e6dba12e1df8c401e43b071b70830c`。
引用范围是该原变换引理及其归一化；不引入该论文其余定理或谱假设。

令 $\varphi\in C_c^\infty((X,2X))$。若 $Z\ge1$ 且每个整数 $m\ge0$ 有
$\|\varphi^{(m)}\|_\infty\ll_m(Z/X)^m$，原式 (2.14) 对任意固定实数 $p>1$
给出

$$
|\widehat\varphi(t)|,\ |\check\varphi(t)|,\ |\widetilde\varphi(t)|
 \le C_p\left(\frac Zt\right)^p
       \left(t^{-1/2}+\frac Xt\right),
\qquad t\ge\max(2X,1).
$$

这里把原文的衰减指数 $k$ 记为 $p$，与全纯权区分。
原 PDF 字形已经直接核对：$Z\ge1$、$m\ge0$、$p>1$，
并且 $t\ge\max(2X,1)$ **包括等号**。
原文第 7 页明确保留这一门限，本应用也逐片支付它。
没有使用未经核对的“所有 $t\ge1$、所有 $X$”版本。

与第 9 节的四阶除幅不同，这里直接保留实际导数尺度
$Z=2W$，$W=1+|\ell_0|\ge1$。
原引理仍使用全阶条件；固定 $p=2$ 得到的是二次**模式损失**，
不是声称只需二阶或四阶导数。

### 10.2 同一实际测试的 17 片固定分割

记 $f(q)=\texttt{spectralTest}\ \ell\ Y\ q$，已有支撑包含于
$(Y/16,16Y)$。取 $a=\sqrt2$，并固定一个光滑非增 cutoff $\vartheta$，
在 $u\le1$ 时等于 $1$，在 $u\ge11/10$ 时等于 $0$。
该 cutoff 在全部实际参数之前固定；可由通常的光滑阶跃函数构造。

对 $j=-8,\ldots,8$，定义

$$
\eta_j(u)=\vartheta(u/a^j)-\vartheta(u/a^{j-1}),
\qquad c_j=\frac23a^j,\qquad X_j=c_jY.
$$

因为 $2/3<1/\sqrt2$ 且 $11/10<4/3$，

$$
\operatorname{supp}\eta_j
 \subset [a^{j-1},(11/10)a^j]\Subset(c_j,2c_j).
$$

这组支撑具有固定重叠，不是不相交的 dyadic 开区间。
在 $1/16\le u\le16$ 上，有限和精确望远镜化：

$$
\sum_{j=-8}^{8}\eta_j(u)
 =\vartheta(u/16)-\vartheta(16\sqrt2\,u)=1.
$$

第一项为 $1$；第二项的参数至少为 $\sqrt2>11/10$，故为 $0$。
因此

$$
f=\sum_{j=-8}^{8}f_j,\qquad
f_j(q)=\eta_j(q/Y)f(q)\in C_c^\infty((X_j,2X_j)).
$$

这是原实际测试函数的有限线性分解；actual coefficients、Fourier 模式、
谱标签、原 rho/keep/tag 和 owner 均不改变。

### 10.3 全阶条件及常数先后顺序

既有 `spectralTest_jet_bound` 给出一列先于 $\ell,Y$ 固定的
$C_m=\texttt{testJetConstant}(m)$，使
$\|f^{(m)}\|_\infty\le C_mW^mY^{-m}$。
令 $A_r$ 为 17 个固定 $\eta_j$ 的 $r$ 阶导数范数的最大值。
Leibniz 公式给出固定常数

$$
E_m=\sum_{r=0}^{m}\binom mr A_r C_{m-r},
\qquad
\|f_j^{(m)}\|_\infty\le E_m(W/Y)^m.
$$

这里用了 $W^{m-r}\le W^m$。
又因 $c_j\le c_8=32/3$，取 $Z=2W$ 得到

$$
E_m(W/Y)^m
 =E_m(c_j/2)^m(Z/X_j)^m
 \le E_m(16/3)^m(Z/X_j)^m.
$$

故原 BHM 全阶条件被直接满足。每阶隐常数只依赖该阶及固定 cutoff；
没有把先依赖 $\ell,Y$ 选择的常数移至量词之前。
固定 $p=2$ 后，原引理常数 $C_B>0$ 对全部片及所有实际参数统一。

### 10.4 小尺度高尾及真实变换归一化

设 $0<Y<1/64$，原高区为 $T\ge\max(1,2Y)=1$。
逐片有

$$
2X_j\le(64/3)Y<1/3<1\le T.
$$

所以 (2.14) 的门限被完整支付；取 $p=2$ 后，每片满足

$$
|\mathcal Bf_j(T)|
 \le4C_BW^2\left(T^{-5/2}+c_jYT^{-3}\right).
$$

原定义与 BHM 的转换如下。记全纯标签为 $k_{\rm hol}$，
$n=(k_{\rm hol}-1)_{\mathbb N}$。

| 实际分支 | 与 BHM 的关系 |
|---|---|
| 正号 Maass，非零 $t$ | `printedPlus` 为 $4\widehat f(t)$。 |
| 异号 Maass | 原生变换为 $2\check f(t)$。 |
| 全纯同号，$k_{\rm hol}\ge2$ | $n=k_{\rm hol}-1=T$，原生变换为 $2\widetilde f(n)$。 |
| 连续谱 | 相应实际 Maass 变换再除以 $4$。 |
| 全纯异号 | 为零。 |

正号采用原文 Remark 2.1 的 J 核表达式。对负实谱参，
正号核的奇分子和奇分母相抵，异号核使用 $K_{-\nu}=K_\nu$，
故可以取 $T=|t|$。本高区没有零谱参；原低区零点继续复用第 9 节的中心延拓。

17 片的线性求和、$c_j<16$ 和最大原生因子 $4$ 给出保守共同界

$$
\|\texttt{multiplier}\|
 \le4352C_BW^2\left(T^{-5/2}+YT^{-3}\right).
$$

其中 $4352=17\cdot4\cdot4\cdot16$。
这是统一常数的明确吸收，不是新增数值证书。

### 10.5 泛型全纯零阶边界

不额外假设抽象全纯标签至少为 $2$。
当 $k_{\rm hol}=0$ 时，当前自然数减法给出 $n=0$，但原高度为 $T=1$，
不能将 $\widetilde f(0)$ 当作 BHM 的 $t\ge1$ 情形。

既有历史源码 `Part3ActualJImaginarySmallQBound.lean` 的精确声明为：

```lean
theorem exists_generalJ_imaginary_small_q_bound (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Ioc (0 : ℝ) 1,
      ‖generalJ (2 * I * (t : ℂ)) q‖ ≤ C
```

命名空间为 `ImbalancedChen.Part3.ActualJImaginarySmallQBound20261026b`；
本地内容 Git blob 为 `2a7b7f82b530e38a21c0426b9d0e624a86faa362`。
本次只核对该既有源码及数学使用方式，未确认其当前 B 树路径或新增验收；
历史 SOURCE_ONLY 文件头不作为已验收证据。

该既有论证是在固定阶的整个函数核上使用紧区间连续有界性。
这里先固定调用 $t=0$，取得与全部 $\ell,Y$ 无关的 $C_J>0$；
再由零阶测试界 $\|f(q)\|\le C_0$ 和 $16Y<1$，得到

$$
\|\operatorname{moment}(0,f)\|
 \le C_JC_0\int_{Y/16}^{16Y}\frac{dq}{q}
 =C_JC_0\log256.
$$

原生因子 $2$ 后记 $K_0=2C_JC_0\log256$。
由于 $T=1$ 时 $T^{-5/2}+YT^{-3}=1+Y\ge1$ 且 $W^4\ge1$，
该分支也由 $K_0W^4(T^{-5/2}+YT^{-3})$ 支付。
这没有将固定 $t$ 的结果误用为所有谱高的统一界。
当 $k_{\rm hol}=1$ 时原高度为 $0$，高区前提不成立；其低区已在第 9 节覆盖。

### 10.6 合并全部尺度，保持原字段量词

中间尺度 $1/64\le Y<1/2$ 使用第 9 节的 Drappeau 主界。
此时

$$
\frac{(1+|\log Y|)(1+Y^{3/2})}{1+Y}\le1+\log64,
$$

故在 $T\ge1$ 上，

$$
D(Y,T)\le(1+\log64)T^{-3}
 \le(1+\log64)T^{-5/2}.
$$

于是中间尺度的实际高尾由
$2C_DM_4(1+\log64)W^4(T^{-5/2}+YT^{-3})$ 支付。
结合本节及第 9 节：

| 原要求／范围 | 统一支付 |
|---|---|
| 全部 $Y>0$ 的原低区 | 第 9 节有限四阶预算、实际归一化及中心延拓。 |
| $Y\ge1/2$ 的原高区 | 第 9 节，常数 $8C_DM_4$。 |
| $1/64\le Y<1/2$ 的原高区 | 本节有界对数比较。 |
| $0<Y<1/64$ 的原高区 | BHM 参数 $Z=2W,p=2$、17 片分割及零阶边界。 |

因为 $W^2\le W^4$，可先固定

$$
C_*=
1+2C_DM_4+8C_DM_4+
2C_DM_4(1+\log64)+4352C_B+K_0,
$$

再量化全部 $z,\mathrm{opp},\ell,Y>0,v$。
取 $C_{\rm reg}=C_*$，原 `test` 的两项界在**源层应用计算**中均成立，
其模式权可取 $J_0=4$，也可取任意更大的固定 $J_0$。
没有改变谱高 $\texttt{regularBase}(Y)=\max(1,2Y)$、
原高尾形状、实际归一化或常数先后顺序。
此结论只处理 `test` 字段，不声称其他七字段已经实例化或同一真实谱族已全部绑定。

### 10.7 验收层级、剩余成本与 terminal delta

| 项目 | 本轮结果 |
|---|---|
| Active phase/root | B 线 S1 $b=3/4$ 的实际上界。 |
| Goal / real consumer | 原 S08 `ClassicalInputs.test` → `f041RestrictedMedium_of_classical_spectral_inputs`。 |
| Missing before | 小尺度 $0<Y<1/2,T\ge1$ 高尾的统一源层适用性；原完整 Lean 输入的构造/绑定。 |
| Reused sources | 已登记 Drappeau 估计的原 BHM 引用链；既有实际支撑、每阶 jets、signed multiplier、中心延拓和零阶源码。 |
| Necessary progress | 小尺度源层应用已补齐，低/高两项统一常数及固定模式权 $J_0=4$ 的推导已完整核对。 |
| New verified Lean ancestors / finite coverage | 0 / 0。17 个固定 cutoff 不计为有限数值认证覆盖。 |
| Missing after | 原合同下的完整 Lean 输入构造/绑定及其他原字段适用性；实际 `hAbove`、原 A/B 整合与根义务保持不变。 |
| Source / formal status | SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED；S08 正式 application_status 保持 OPEN_OR_PARTIAL。 |
| Root / F041 closures | 0 / 0；不是无条件 `hUpper`。 |
| Compilation / axioms / kernel | 本轮没有新 Lean 源码、对象、编译、公理审计或内核回放。 |
| Next indispensable work | 以这份完整源层应用为依据核对原显式输入的实际绑定，继续其余真实必要前提；不再把小尺度对数比较列为未解决的源层问题。 |

复用选择保持最小剩余成本：使用现成每阶 jets 和原引理的参数 $Z$，
完成实际应用；没有重证 BHM/DI 的 Bessel 估计本体，也没有新建替代合同。
外部定理证明本体仍按原政策保留在范围之外，不能为构造证明项而偷偷增设假设。
本次未启动依赖重建；原冻结公式与 S1 根的新增验收闭包均为 **0**。

