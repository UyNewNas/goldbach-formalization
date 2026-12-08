# C7 后的有限秩重组：复用审查（2026-12-08）

本次只读审查以已核验 C 分支 HEAD `93160e383ea16a4a8cfe5bfdf74c8d9a1e71fe29` 为准。未改证明、运行编译或推送 Git。结论是源级准入建议；新证明验收须以 root 的实际回执为准。

## 选定的最小目标

同一原 selected W row，复用 C7 一次选择的 mesh，保持 mesh 在所有 N 之前。将 C7 的逐秩恒等式在 `Finset.range (rankBound nu epsilon + 1)` 上求和，左侧恢复全部原 `rough`，右侧为原 `Wsum` 对 rank 和 outer mesh atom 的两重有限求和。同时保留每个 atom 的 gamma1/gamma2/rho3 一有界结论。

无需新的公开定义、抽象重组框架、caller `hRank`、Dwell 或 tuple 成员假设。C7 提供的实际 retained rank bound 是本次局部证明内的 maps-to 依据。r=0、d=1 和 rho=zeta 均保留。

## 直接复用的准确声明

1. `ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_actual_outerSigma_uniform_rank_mesh_W`。
   - 源码：`docs/source-only/20261208-f086-w-uniform-rank-mesh/src/ImbalancedChen/P5OriginalWUniformRankMesh.lean`。
   - 精确 blob：`270c44bbbd9be50d9f8b8daa9599638de782770e`；源码 SHA256：`772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2`。
   - 前半合取给每个实际 retained d 的 card ≤ rankBound；后半给每个 r≤rankBound 的原 C6 完整恒等式和 atomwise bounds。
   - C7 已有验收；本轮不重新编译它。
2. Mathlib `Finset.sum_fiberwise_of_maps_to`。
   - 工程内现成用法：`ImbalancedChen.P5Z.OriginalOrdinaryPresievedSigma.exact_pushforward`，`ImbalancedChen/P5OriginalOrdinaryPresievedSigma.lean` blob `a840ccb60f4f7fa37157113429bdd14cafb12189`。
   - 已读实际调用确认等式方向为 fiber 总和 = 原有限和。新证明在 e/ts 固定后使用 `.symm`。
3. `Finset.sum_comm` / `Finset.sum_congr`。原有 finite-sum API 直接支付换序；不需新增工程级 helper。

## 具体证明体建议

设 `R := rankBound nu epsilon`。从 C7 取 `⟨mesh, hRank, hFamily⟩`。在其他原参数固定后，对每个 e、ts：

```lean
have hsplit (e : ℕ) (ts : List ℕ) :
    (∑ d ∈ rough, f e ts d) =
      ∑ r ∈ Finset.range (R + 1),
        ∑ d ∈ rough.filter (fun d => d.primeFactors.card = r), f e ts d := by
  exact (Finset.sum_fiberwise_of_maps_to
    (s := rough) (t := Finset.range (R + 1))
    (g := fun d => d.primeFactors.card)
    (fun d hd => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hRank N hN d hd)))
    (fun d => f e ts d)).symm
```

这里 f 必须是原 `outerSigma ... (ts.prod*(e*d)) * F (ts.prod*(e*d))`；它本身不依赖 r，故直接按 d 的真实 rank 分纤维。

依次做有限等式链：

1. `∑e ∑ts ∑d∈rough` → `∑e ∑ts ∑r≤R ∑d∈rough.filter(rank=r)`：两层 `sum_congr` 后用 hsplit。
2. `∑e ∑ts ∑r` → `∑e ∑r ∑ts`：在 e 下 `sum_congr` 后 `exact Finset.sum_comm`。
3. `∑e ∑r ∑ts` → `∑r ∑e ∑ts`：`exact Finset.sum_comm`。
4. 对每个 `r ∈ range (R+1)` 用 `Nat.le_of_lt_succ (Finset.mem_range.mp hr)`，直接调用 `hFamily N hN r ...` 的等式合取。
5. 新结论的 atomwise bounds 对同一 r/J/q 使用 `hFamily ...` 的第一合取。

避免 `simp_rw [Finset.sum_comm]` 无选择地改写全部嵌套和；明确两步换序即可。

## 保留和未闭合项

所有原 selected-row/prefix/width/xi/endpoint/A 假设、符号 `(-1)^r`、rank parity 的 beta、smooth 权、原 rough-label 分母、三组 within-label factorial、Squarefree 与 retainedRoughTest 均原样保留。本目标仅消除固定秩过滤的完整有限重组前提。

原稿 `coefficient-appendix.tex`（`chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`）参数次序段 255–257 先固定 J 与 mesh，279–281 说明 N 增长前的有限 atom 和固定总绝对 scalar norm。全秩有限重组属于其必要有限族接口；**总 scalar norm 本轮仍 OPEN**。

已有 `P2OriginalLowerWRoundedScalarBound.original_rounded_W_abs_scalar_le` 处理的是 `roundedWBins`、`label`、`ordinaryNu` 和完整 Dwell 前提；C7 使用 `groups`、`groupBlocks`、`occurrenceLabel`。两者的字面对象和前提不同，不能直接把旧 bound 当成本次 actual atom scalar bound，也不能为套用它新增 Dwell 假设。root 已决定本轮不做 factorial/norm 新定理。

本审查读到的 `P5ZU1011ActualSigmaBoxAtomAssembly.actual_sigma_eq_physical_tests` 等全 native sigma 拆分是另一层消费者，源码自身标 source-only；本次不扩展到完整 prefix/policy 覆盖，也不据此断言已验收闭包。

最终 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的真实 h1011 仍需同一系数的全域覆盖、独立误差/墙估计、SW/PP/density 等。有限和恒等式本身不证明渐近上界。新增原 F086 / S1 公式或终端闭合数仍应记 0。
