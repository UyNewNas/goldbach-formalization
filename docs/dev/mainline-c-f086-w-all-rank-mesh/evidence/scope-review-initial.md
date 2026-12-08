# C7 后继最小范围审查（只读，2026-12-08）

## 结论

建议本轮只选 **同一 selected W 行、同一 C7 mesh 的全 retained-support 有限 rank 求和恒等式**。它应直接消费已验收的 C7 `exists_actual_outerSigma_uniform_rank_mesh_W` 两个组成部分，并在同一实际 `outerSigma` 上把左侧 `rough.filter (fun d => d.primeFactors.card = r)` 恢复为全部 `rough`。这是原稿有限 atom 表示的必要汇总，属于最小适配；不需要新的普遍 rank 理论、替代系数、full-Dwell 条件或 caller 提供 rank bound。

此次审查只读现有源码，没有改证明、提交编译任务或修改 Git。已核对的来源是当前 C7 文件 `work7/src/ImbalancedChen/P5OriginalWUniformRankMesh.lean`、其 `stage8/docs/dev/mainline-c-f086-w-uniform-rank-mesh/checkpoint.json`、原稿 `recovery7/research_scope/coefficient-appendix.tex`、锁文件，以及 `recovery7/repo/ImbalancedChen/P5OriginalElevenEventualAssembly.lean`。远端 HEAD 的核实由父代理完成，记录为 `93160e383ea16a4a8cfe5bfdf74c8d9a1e71fe29`；本审查不把本地不完整源码快照当成全仓库复用搜索。

## 稿内来源与真实消费者

冻结 F086 要求联合 `U10 + U11` 的完整必要负域有效上包络。锁定消费者 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁` 完整语义为：

```lean
∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
  currentChenUpsilon10 N + currentChenUpsilon11 N (E N) ≤
    (b₁₀₁₁ + 2 * δ) * singularNormalization N
```

其后 `eventual_D12_of_joint_suppliers` 结合其余九项与原 signed coefficient 给出下界。因此一次 selected W 行的有限分解是解析供应链中的必要局部祖先，既不是这个 `h₁₀₁₁` 本身，也不是完整 F086。

原稿 `coefficient-appendix.tex` 的相关步骤如下：

- 255–257 行先固定粗 rank 上界 J，再选 `(J+2)τ` 小于原 reserve 的 endpoint mesh，N 最后增长。C7 已验收这一顺序，不能另造 mesh 选择链。
- 279–281 行明确写出：dyadic subdivision 后有有限 atoms，且在 N 增长前有固定 total absolute scalar norm；由此得到实际有限系数族的 uniform three-factor representation。
- 204–210 行保留 marked convolution 的实际 multiplicity，只有 residual slots 除阶乘，external scalar 不保证 ≤1。
- 223–234 行 global squarefreeness 仍在物理系数及 density 中；仅 analytic tensor expansion 可以按另证 collision bound 移除。不能在这次有限求和中删除。

## 现有 C7 精确覆盖与缺口

C7 现有主定理的开头是 `∃ mesh, (∀ N>1, ∀ d∈rough, omega(d)≤J) ∧ ∀ N>1, ∀ r≤J, ...`，然后给出逐 rank 的三系数 one-bound 和固定 rank 恒等式。完整前缀端点、`xi`/width、A、原 common beta、smooth 参数以及 H 均仍显式量化。

右侧每 rank 的 atom 集是 `outerCells r rho zeta ell mesh`，取决于已固定参数和 r，**不依赖 N**。左侧实际小/粗 support 及 gamma 的取值依赖 N，这是应有的物理含义，不得以 N-independent primes/support 替换。共同 finite rank range 应为 `Finset.range (J + 1)`，必须包括 `r=0`；不能使用 range J 遗漏最大阶，也不能从 1 起步遗漏 d=1。

C7 不给出把所有 rank 的等式求和后的单一原系数恒等式；它也不提供总 scalar norm。因此这些是不同的真实缺口。选第一项可直接消费 C7，而不重验不变模块。

## 允许的最小新陈述

保持 C7 的参数假设不变，仍为 **一个已选中且 `boxPolicy = wPolicy` 的行**。先量化 `∃ mesh`，然后 `∀ N>1`、全部原 `aP,bP,width,A` 约束与 smooth/H 参数。保留与 C7 字面一致的局部定义；只有 `labels, P, out, R1/R2/R3, g1/g2/g3, gamma1/gamma2/gamma3, c, beta, rho3, atoms, Wsum` 必须显式带 rank 参数以便有限求和。

主要结论为：

```text
sum e in small, ts in TP, d in rough:
  outerSigma(..., ts.prod * (e*d)) * F(ts.prod * (e*d))
=
sum r in range(J+1), Jword in outerCells r rho zeta ell mesh:
  Wsum r Jword
```

其中每 rank 的 `Wsum` 和 C7 完全相同，包括 `(-1)^r`、residual-label factorial denominator、三个实际 group-block factorials、even/odd 的 beta 选择、`Fret` 中原 retainedRoughTest 以及全模数 Squarefree。可同时保留 `∀ r≤J,∀ Jword∈atoms r,∀q` 的原 one-bound 结论；不要把它冒充外 scalar 的 one-bound。

证明只需要 C7 已验收的 rank coverage 与固定 rank identity，再用既有 `Finset.sum_fiberwise_of_maps_to`（同仓库 `P5OriginalOrdinaryPresievedSigma.exact_pushforward` 已使用该 API）和有限求和交换。映射 `g d = d.primeFactors.card` 的 maps-to 由 C7 第一分量和 `Finset.mem_range.mpr (Nat.lt_succ_of_le ...)` 给出。不需要新增通用求和定理。

## Total scalar norm 的后续边界

总 scalar norm 也确实在原稿中必须，但本地 `P2OriginalLowerWRoundedScalarBound.original_rounded_W_abs_scalar_le` 不是当前 C6/C7 系数的直接供应者。它针对普通 lower retained owner 的原 rough word、`roundedWBins`、full Dwell support 和 rough-only factorials；当前对象有四个 marked prefix occurrences、`groups`、`groupBlocks` 和 residual-only 分母。不能仅因二者名字均含 W 就直接复用，不能给当前 padded outer box 添加原 tuple/full-Dwell 归属来强行调用。

若父代理另行确认实际 group partition 的可复用来源，最小可能界是从总 occurrence 数 `r+4` 及 residual factorial denominator≥1 得到每 atom 的 `(r+4)!^3` 粗上界，再以 `outerCells` 的有限标签总数汇总到只依赖 J 和 mesh 的常数。这只是在同一个原 atom 族上的必要界，不应另建一般 scalar-norm 框架。相关 partition/factorial 供应者尚未由本审查核对，不视为已证明。若新总 norm 证明与 all-rank identity 在同一精确原族上直接连接，可作为同一原稿有限表示步骤；它不是 all-rank 等式可省略或已经包含的结论。

## 不得随本轮加入的范围

不得改动任一 frozen F 的定义、常数、符号、正负项和 external-input 边界。不得推广到所有 policy、全前缀覆盖、全相邻盒、所有 marked families。不得删除 crossing cells/order/rough-wall 误差或 Squarefree/retainedRoughTest。不得把 C7 的 actual retained-rank 结论替换为调用者 `hRank`。不得从此有限恒等式推出 SW、PP、density、BV、h₁₀₁₁ 或 F086 已闭合。

## Terminal delta（范围建议，非验收回执）

- Active root: S1 / 原 F086 共享供应链。
- Before: 同一 W 行只有共同 mesh 下逐 rank 的实际 atom 恒等式；缺完整 retained-support 求和，总 norm、全前缀/policy 覆盖及解析预算仍缺。
- Reused: C7 3 个已验收声明；它们不计本轮新数学，也不应机械重编译。
- Proposed necessary progress: 直接消费 C7，给出该实际行所有 rank 的一个精确有限系数恒等式。
- New finite numeric coverage: 0。
- After if this local target passes: 全 rank 求和已验收；总 scalar norm、prefix/policy 全域连接、crossing/order/rough-wall 与真实 SW/PP/density/h₁₀₁₁ 仍 OPEN。
- Root / original F086 closure: 0；S1 terminal closure: 0。
- Cost decision: 原完整 h₁₀₁₁ 的剩余解析成本未知；这一步复用已付的 C7 数学，新增成本仅为一项必要有限汇总及其 strict/audit/kernel 验收；不要求数据/盒批量运行或全项目 rebuild。
