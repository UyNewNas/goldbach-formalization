# C7 窄范围复用审查：原 W 行的实际 rank 与共同 mesh

## 结论

建议本轮只实现 **同一原 selected W row 的 retained rough rank 上界，并在 N 之前选取一个 mesh，使 C6 对所有实际 rank 的 hmesh 前提成立**。这是原 F086 所需的一个必要祖先，属于 `MINIMAL_ADAPTER / COMPLETE_ORIGINAL`；不需要重写已有 rank 工具，不需要新的 caller `hRank`。

不在本轮接入全 rank 求和、总 scalar norm、prefix/policy 全族覆盖、collision 或 SW/PP/density。这些都不是当前窄目标的前提。

审查基线：`UyNewNas/goldbach-formalization@7b1e17c71f6ba93bd84c31d7493e6a0a621e9e66`。C6 源 SHA-256 已再次读取并核对为 `6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a`。C6 已有 strict/audit/kernel 记录；其新对象归档未确认，本报告没有提升该状态。

## 精确原稿锚点与真实消费者

冻结稿：`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/coefficient-appendix.tex`。

- 5–8 行：finite partitions、levels、approximation tolerances 均在 N 趋于无穷前选定。
- 255–257 行：若 rough-rank bound 为 J，选 endpoint mesh τ 使 `(J+2)τ` 小于每个剩余 reserve。
- 279–281 行：整个有限家族最终有固定 total absolute scalar norm。这是后续要求，本轮只处理其 rank/mesh 前置条件。
- 223–234 行：物理系数与密度中的 global squarefree 保留；analytic tensor 去除需要独立 collision 支付。C7 不涉及这一步。

直接消费者为 C6：

`ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W`

其 `hmesh` 类型恰为

```lean
((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon ^ 2)
  (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ≤
    (delta wPolicy (gridBox n j) eta : ℝ)
```

后续终端仍是 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁`，其实际类型在同文件 169–171 行，是同一偶数 N 上 `currentChenUpsilon10 + currentChenUpsilon11 ≤ (b₁₀₁₁ + 2δ) * singularNormalization` 的 eventual 解析估计。C7 rank/mesh 供应者不能替代它。

## 推荐的精确目标

固定 C6 的 `n, eta, nu, epsilon, j`，保留 `heta, hnu, heps, heBudget, hj, hp`。写

\[
\rho=\nu\epsilon^2>0,\quad
J=\operatorname{actualRoughVectorRankBound}(\rho)
 =\left\lfloor\frac{5/8}{\rho}\right\rfloor_+,
\]

\[
\zeta=\operatorname{cutoffExponent}(W,B,\eta),\quad
\ell=\operatorname{physicalResidual}(W,B,\eta),\quad
\delta=\operatorname{delta}(W,B,\eta),\quad B=\operatorname{gridBox}(n,j).
\]

1. 对任意 `N > 1` 和同一原
   `d ∈ fixedRoughSupport (ordinaryRetainOdd (rowD W B eta N)) N (ceil (rowZ W B eta N)) (N^rho) (rowZ W B eta N)`，证明 `d.primeFactors.card ≤ J`。
2. 在 N 之前证明 `∃ mesh`，使 `(J+2) * logPrimeMeshStep rho zeta mesh < delta`（或 ≤）；从而对所有 `r ≤ J`，得到 C6 的逐 rank `hmesh`。实际 retained `d` 的 rank 由第 1 项供给，不由调用者假设。

mesh 的存在量词应置于 `∀ N` 之外，或显式证明所选 mesh 仅依赖前述固定行参数。不能在给定 N 后选 mesh 再声称它与 N 无关。

本轮无须把任意 `r` 的 C6 左端合成无 rank 条件的总和。固定 rank 原定理保持原样。

## 复用审查与最短推导

### 已有 actual_rough_rank_bound 不能直接套在 padded 行

`P5OriginalPresievedRoughRank.actual_rough_rank_bound` 已采用同一个原 `rankBound nu epsilon`，但它的前提含 `t ∈ tuples n N E`，行参数为真实 tuple 的 Z/D。C6 的任意 padded prefix 未保证属于这个 tuple carrier。直接调用它会引入未经证明的 source membership；不得以 caller `ht`、`hRank` 或新全族覆盖假设掩盖接口差异。

### 不需要重新证明 full Dwell 支持

`ActualRoughVectorEndpointBudget.actualRoughPrimeVector_length_le` 是现成长度工具，但要求 full `actualDwellSupport`。当前最短推导只需要原 retained coefficient 的严格 total cutoff；额外建立 full Dwell 不是必要步骤。

| 已有供应者 | 精确用途 |
| --- | --- |
| `OriginalPresievedRoughPrimeSlots.canonicalSlots_original_upper_gates`，70–82 行 | 原 retained support 在 `hL : 1 < L` 下给 canonical list 的严格总积 `< L`。 |
| 同模块 `canonicalSlots_prod`，46–53 行 | canonical list 的乘积就是原 d。与 `List.prod_reverse` 合用得到 `(d:ℝ) < L`。 |
| `P4ASpliceDifferenceLowerModulus.retained_pow_primeFactors_card_le`，22–25 行 | 给出 `(N^rho) ^ d.primeFactors.card ≤ (d:ℝ)`，直接消费原 support。 |
| `U1011OriginalSixteenNearCapBoxProfiles.rational_parameters`，160–179 行 | 从原 selected-box certificate 给 `nu_profile < capLower`、`delta > 0`、`physicalResidual > 0`。 |
| `U1011OriginalSixteenPolicyBank.BoxCertificates.capLower`，158–161 行 | W 分支为 `153/256 - (3/8)*B.hi 2`。由原 grid 正性得到它 ≤153/256。 |
| `NearCapBoxProfiles.physicalResidual` 与 `Tplus_eq_sum`，50、111 行 | `ell = nu_profile - Tplus - 20delta`，且原 grid 上 `Tplus≥0`，故 `ell <153/256<5/8`。 |
| `ActualRoughVectorEndpointBudget.actualRoughVectorRankBound`，25 行 | 保持现有 `floor ((5/8)/rho)` 定义；无需新 rank 定义。 |
| `LogPrimeBoxMesh.tendsto_logPrimeMeshStep`，163–167 行 | 固定 rho/zeta 后 mesh step 趋于0；乘以固定正数 J+2，选一次 mesh。 |

严格总积路径是

\[
N^{\rho\,\omega(d)}\le d < N^\ell\le N^{5/8}.
\]

由于 `N>1`、`rho>0`，取 `Real.rpow_le_rpow_left_iff` 后用 `Nat.le_floor_iff` 得原 J 上界。`d=1`/rank=0 自动覆盖，不需要排除空 rank，也不需要非零 β 或非零 outerSigma。

### mesh 单调所需 rho≤zeta 也由现有参数供给

`OriginalCommonBetaActualParameters.cutoffMin_le_cell`（61–64 行）给 `cutoffMin ≤ cellCutoff`；原 `epsilonBudget`（68–70 行）给 `epsilon≤1/8` 和 `nu*epsilon≤cutoffMin`。因此 `epsilon²≤epsilon` 推得 `rho≤zeta`，无需 N、tuple 或附加 cutoff 假设。

由此 mesh step 非负，`r≤J` 推出 `(r+2)*step≤(J+2)*step≤delta`，精确匹配 C6 的 `hmesh`。选 mesh 时可以直接复用现有 `tendsto_logPrimeMeshStep`，无需开发新 mesh/coverage 算法。

## 前后缺口与验收边界

| 项目 | 本轮前 | 本轮窄目标完成后 |
| --- | --- | --- |
| 固定 rank 原 W 恒等式 | C6 已有源码与 strict/audit/kernel 记录 | 原样复用 |
| padded selected W row 的实际 retained rank | tuple 版本不能直接使用 | 由原 total cutoff 导出同一原 J |
| 共同 mesh 对实际 ranks 的预算 | C6 逐 rank 接收 hmesh | N 前选一次，并实际供给同一 hmesh |
| C6 对象归档/恢复 | 未确认 | 仍需实际工具结果，数学代码不得抬高状态 |
| 全 rank 总和、总 scalar norm、prefix/policy 覆盖 | 未闭合 | 不在本轮完成范围 |
| SW/PP/density、h₁₀₁₁、完整 F086/S1 | 未闭合 | 不变 |

如果编译环境仍不可用，代码只能记为 `SOURCE_ONLY / UNCOMPILED`。这份审查只证明目标来自冻结稿并有可信最短推导，不是 Lean 编译或内核验收。新增完整原式闭合和 S1 终端闭合均为 0。

## 成本比较

- 重建已有 rank 理论或 full Dwell：增加无必要的支持证明与缓存核验成本，应避免。
- 复用 tuple 专用 rank theorem 并额外证明所有 padded prefix 属于 tuples：该命题一般不成立，路径不可取。
- 直接消费 canonical strict total cutoff、原 rough lower bound、原 W 参数：仅有 selected-row 接口适配与共同 mesh 选择，沿用现有 rank/mesh 定义；这是当前剩余成本最低的可信路径。
- 因六个编译服务当前不可用，不应另开大范围依赖重建。预计编译成本未知，不能填写假想 PASS 或时间。

本审查没有创建 Lean 候选、运行编译、写远端仓库、修改其他工作目录或尝试登录。
