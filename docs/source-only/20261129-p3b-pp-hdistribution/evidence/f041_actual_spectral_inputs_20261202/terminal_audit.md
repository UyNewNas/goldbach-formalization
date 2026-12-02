# B 主线：F041 与实际 hUpper 的 terminal cut 审查

## 证据状态与版本

- 状态：**SOURCE_REVIEWED**。本记录来自本轮对声明类型和证明体的只读审查，不是本轮新编译、kernel replay 或最终 compiled dependency graph 认证；不能把本记录计作新增 F 根。
- 工作分支：`codex/line-b-m001-actual-s1-20261201`。
- 审查工作提交：`ce41e7e9851e421fa41462e9483e19a39d2abdcf`，仓库 `UyNewNas/goldbach-formalization`。
- 校准锁表：`short@e139be53476233d7e0c41ca452fbce04f9b2045c` 的 `docs/FORMULA_LOCK_1106.md`；blob `ede7cb601ddd34ef54df660cf9fac2aaf4dcd375`。
- 冻结手稿：`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/argument.tex`；blob `90234d94460f1d7d59982635d7bf54c9b19250da`。
- 下文 Lean 文件除另述外，均位于工作提交的 `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/`。

## 1. 冻结 F041 根与量词

F041 / `eq:current-medium-conclusion`：

\[
\sum_{q_1,q_2,q_3}\gamma_1(q_1)\gamma_2(q_2)\gamma_3(q_3)
\Delta_{q_1q_2q_3}=O_A\!\left(x(\log x)^{-A}\right),\qquad x=UV.
\]

这里的真实偏差保持原始 coprime mean：

\[
\Delta_\ell=\sum_{n,m}\alpha_n\beta_m
\left(\mathbf1_{nm\equiv\mathfrak a\pmod\ell}
-\frac{\mathbf1_{(nm,\ell)=1}}{\varphi(\ell)}\right).
\]

冻结命题的固定参数为 \(\vartheta=7/32\)、\(0<\sigma<1/100\)、\(c_0>0\)、固定 divisor 次数 \(B\)、\(0\le\kappa\le\sigma/100\)。保留 \(U,V,Q_1,Q_2,Q_3\ge1\)、\(c_0x\le|\mathfrak a|\le x^{1+\kappa}\)，以及全部四个原始门：

\[
\begin{aligned}
Q_1&<Ux^{-\sigma},\\
U^2Q_2Q_3^2&<x^{1-8\sigma},\\
|\mathfrak a|^{7/32}UQ_1Q_2^5Q_3^2&<x^{2-15\sigma},\\
U^{1+2\vartheta}Q_1Q_2^{5-2\vartheta}Q_3^{2+2\vartheta}&<x^{2-15\sigma}.
\end{aligned}
\]

\(\alpha\) 在 \([U,2U]\) 的同一个 individual interval 上一有界，非零处保留 \(P^-(n)>x^{1/(\log\log x)^3}\)；\(\beta\) 在 \([V,2V]\) 上满足 \(|\beta_m|\le\tau(m)^B\)；三个独立 \(\gamma_i\) 在 \(q_i\asymp Q_i\) 上一有界并保留 \((q_i,\mathfrak a)=1\)。物理模数是 \(q_1q_2q_3\)，不能以辅助长度替代。

原始辅助 SW 使用同一个 \(\alpha\) 区间：对每个精度，常数和阈值先于 family member、辅助因子 \(k\)、模数 \(q\) 和约化余数选择；\(C_0\) 固定。F041 的结论也必须是 family-uniform，不能每个 atom 各取常数。

`Part3DistributionTargets.lean`（blob `296ba221e4ee57fbfcd1ec31f0f91cfb61991662`）的准确根类型：

```lean
def RestrictedMediumTarget {ι : Type*} (F : ι → MediumAtom) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧
    ∀ i : ι, x0 ≤ (F i).scale →
      ‖(F i).signedError‖ ≤ C * (F i).scale / (Real.log (F i).scale) ^ A

def RestrictedMediumObligation {ι : Type*} (F : ι → MediumAtom)
    (B C0 : ℕ) (σ κ c0 : ℝ) : Prop :=
  0 < σ → σ < 1 / 100 → 0 < c0 → 0 ≤ κ → κ ≤ σ / 100 →
  (∀ i : ι, MediumAdmissible B σ κ c0 (F i)) →
  UniformAuxiliarySW F C0 → RestrictedMediumTarget F
```

这些是义务定义，不是已证明 F041 的定理。

## 2. 最近的实际 Cauchy 消费者

准确声明：

```text
ImbalancedChen.Part3.M001.exists_fixedCutoff_cauchy_E2_of_uniformAuxiliarySW
```

文件 `P3BM001AuxiliarySWConsumer.lean`；blob `3d5db13ecf1e35c3c3343e5ec14f834c5d9161e0`。

在原始 `MediumAdmissible`、`UniformAuxiliarySW` 前提下，对每个自然数预算精度统一选择 \(C>0\)、`sep : ℕ`、\(x_0>1\)，再量化实际 atom \(d=F(i)\) 与 \(j,k\)。令 \(T=U/(\log x)^{\mathrm{sep}}\)，其结论为：

\[
\begin{aligned}
&\left\|\operatorname{actualDyadicSignedBlock}(d,j,k)
-\operatorname{actualDyadicExactProductCorrection}(d,j,k)\right\|^2\\
&\quad\le 4VQ_1 2^j(1+\log(2V))^{2^{2B}-1}
\left[V\Re\bigl(\operatorname{actualSquareE2}(d,j,k,T)\bigr)
+\frac{CVU^2}{Q_1 2^j(\log x)^A}\right].
\end{aligned}
\]

**同 sep 要求：**E2 supplier 必须适用于这个 consumer 选出的同一个 `sep` 与 \(T\)，或二者联合选择。不能把两个互不相干的存在 `sep` 结论直接拼接。最终 F041 的 \(A:\mathbb R\) 还需从自然数预算通过最终 \(\log x\ge1\) 的精度提升支付，不能把固定精度当作全 A 根。

consumer 表层结论只暴露 `actualSquareE2` 和 \(T\)，不暴露光滑 profile 参数。已记录的实际定义入口为 `actualSquareE2 → actualSquareRetainedE3FixedD`，使用 `actualSquareE2Cutoff a j k`。谱实例化若需要 `CommonSmoothCutoff.dyadicCutoff`，须在实际定义链上验证 profile 身份；本审查不以 `fixedCutoff` 命名代替这个证明。

## 3. 已有实际 supplier：不重新记作缺口

以下均为 **SOURCE_REVIEWED，非本轮新编译**。

| 已付项 | 准确声明 / 使用位置 |
|---|---|
| SW principal variance | `uniformAuxiliarySW_actualPrimitiveDyadicPrincipalVariance`，已被上述实际 Cauchy consumer 的 proof 消费 |
| 实际 E1 | `exists_actualDyadicRetainedCrossE1_power_saving`，已被上述 consumer 的 proof 消费并作统一 log 支付 |
| 原始全局 smooth tail | `exists_actualSmoothTailSignedError_log_saving`，`P3BM001ActualSmoothTailLogSaving.lean`，blob `f145cfbc1dfd6982f7e8aad85dafca3c3e20eaee` |
| 全部原始 exact-product entrance corrections | `actualExactProductCorrections_log_saving`，`P3BM001ExactProductPayment.lean`，blob `fdad8eb218ba2de125827daa9839fec1cc5d8d4a` |
| signedError 的已付分解余项 | `signedError_sub_tail_sub_deleted_sum_norm_le`，同上 `P3BM001ExactProductPayment.lean` |

smooth tail 已有统一 \(Cx/(\log x)^A\) 界。exact-product supplier 已对全部原始 \(j,k\) 的修正范数和给出 \(x/(\log x)^A\) 界，阈值先于 \(c_0\) 和实际 atom；不是只付一个 block。

## 4. 当前 F041 最小实质未证 cut

1. 对实际 W4 / 实际有限算术 kernel 的谱估计，保留原系数、共同变量/profile、所有 coprimality、独立 rectangular 长度及原始谱输入边界。
2. 将该估计通过实际 normalization 返回 `actualSquareE2`，取得上节同 sep、同 T、统一于 atom 和 \(j,k\) 的足够强任意 log-saving。
3. 消费既有 Cauchy、tail、corrections，并支付必要的全局 dyadic 求和和预算，返回原始 `MediumAtom.signedError`，最终得到 `RestrictedMediumTarget`。

`SpectralReturn25` 的标量成本代数不能提供实际算术 kernel 的谱范数不等式。实际 kernel 恒等式、有限 Fourier/Cauchy 恒等式和区间延拓也不能单独代替该谱估计。不能新增任意谱界假设后把 F041 根标为完成。

## 5. 实际 hUpper terminal 与边界

准确 compact-policy consumer：

```text
ImbalancedChen.P3BActualRetainedModeUpperTerminal.
eventually_RealB_le_currentK_log_of_compact_retained_modes
```

文件 `P3BActualRetainedModeUpperTerminal.lean`；blob `c0df8618619b9d336ab47a275caf67473158a0f1`。

除固定参数门外，真正未供给的算术前提为：

- `hDensity`：同一 `actualExtendedThirdCompactUpperPolicy`、`roughPrimeCap`、`attachedUpperCoefficient` 的实际密度上界，即 A 的同系数终端输入。
- `hModes`：同一实际系数与实际 chart/order/occupied block pair，对所有 \(\|\xi\|\le1+\log N\) 的 `modeBlockMass` 误差给出 \(D N/(\log N)^{17}\)；统一 \(D\) 位于 eventual N 与全部实际模式之前，保留宽度的原量词次序。

该 proof 已实例化 cap 与 coarse active support，实际调用 `P3BProjectedUpperTerminal.eventually_RealB_le_currentK_log_of_actual_projectedOrders`（文件 blob `89cf264f6b41925361754bbcb8dbcf2887e023c9`）。后者消费已付 physical strips / proper-power composition。不能将较泛型 `P3BSmoothOuterTerminal` 的 `hThreeStrips` 重新列为此 compact terminal 的独立缺口。

结论为每个 tolerance > 0，eventually even N：

\[
B_b(N)\le\bigl(\mathrm{currentK}\log(1/b)+\mathrm{tolerance}\bigr)
\operatorname{singularNormalization}(N).
\]

F043 全根要求同一真实 rho、真实光滑 W 的全部 \(A>0\) uniform prime-product 误差。这个目标强于上述 hUpper 所需的固定 log^17 模式输入，二者完成度不能混计。

## 6. 本次记账

- 新闭合 F 根：**0**；本次为只读 terminal cut 校准。
- F040 的实际 owner-atom 有限恒等式已有源码，不重新计数。
- 未发现仅由现有 W4 前置恒等式即可直接新增闭合的另一条同链 F 根。
- 后续只补充实际谱缺口的精确来源、类型与验收证据；不扩展任务树，不重做已付 E1/variance/tail/corrections 或 hUpper 框架。

本地控制参考已读取：`/home/agent/.codex/plugins/cache/created-by-me-remote/goldbach-lean-accelerator/0.1.3/references/terminal-closure-and-defensive-proof-control.md`。
