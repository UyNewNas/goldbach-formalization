# C7 scope admission — 原 W 行实际 rank 与 N 前共同 mesh

**决定：允许窄范围 SOURCE_ONLY 候选，分类 MINIMAL_ADAPTER。** 仅补同一原 selected W row 的实际 rough rank 界、在 N 之前选定 mesh，以及直接复用 C6 的原完整固定 rank 消费者。不求全 rank 总和、总 scalar norm、prefix/policy 全族覆盖或任何外部解析输入。

基线为 `UyNewNas/goldbach-formalization@7b1e17c71f6ba93bd84c31d7493e6a0a621e9e66`。C6 精确源码 SHA-256 为 `6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a`；其 strict/audit/kernel 旧记录保留，归档状态仍 UNCONFIRMED。新 C7 未经编译，不能记新增 verified ancestor 或 root closure。

## 原稿和消费者

冻结论文 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/coefficient-appendix.tex`：

- 5–8 行规定 finite partitions、levels 与 approximation tolerances 均在 N 趋无穷前固定。
- **255–257 行**明确给定 rough-rank bound J 后选 mesh τ，使 `(J+2)τ` 小于剩余 reserves。
- **268–270 行**的 complete carrier `599/1000` 与后续 local-rescaling 条件，本轮不改常数、不自动接入。
- 279–281 行的固定有限家族和 total scalar norm 是后续义务，本轮不宣称闭合。
- 223–234 行要求物理/密度保留 global Squarefree；C7 直接复用 C6，因此 `Fret = if Squarefree q then retainedRoughTest ... H q else 0` 保持不变。

直接消费者：`OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W` 的 `hmesh : (r+2)*logPrimeMeshStep rho zeta mesh ≤ delta`。最终消费者仍是 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的真实 `h₁₀₁₁`（169–171 行）；C7 不能提供该 eventual analytic bound。

## 必要接口差异与最短复用

`OriginalPresievedRoughRank.actual_rough_rank_bound` 已有原 `J=actualRoughVectorRankBound(nu*epsilon²)`，但它要求真实 `t∈tuples`。C6 的 padded prefix 不能推定该条件，因此不能直接套用，也不能把 `hRank` 留给调用者。

最短 selected-row 适配不建立 full Dwell：原 `canonicalSlots_original_upper_gates hL hd` 和 `canonicalSlots_prod hd` 直接给 `d<L=N^ell`；`retained_pow_primeFactors_card_le` 给 `N^(rho*card)≤d`。W 行原 `rational_parameters` 与 W 的 `capLower=153/256−3B.hi2/8`、`Tplus≥0` 给 `ell≤5/8`。所以原 rpow 单调及 floor 接口给 `card≤J`，包含 `d=1`，无新的非空/rank正性或系数非零前提。

`epsilonBudget` 与 `cutoffMin_le_cell` 已给 `rho≤zeta`，只需实例化原 selected W row。`tendsto_logPrimeMeshStep` 选一次 `(J+2)*step≤delta` 的 mesh，step≥0 后覆盖每个 `r≤J`。**存在 mesh 的量词必须在 ∀N 之前**；实际 retained rank 界必须由支持证明，而非 caller hRank。

原供应者路径均相对于固定 C HEAD 的 `ImbalancedChen/`：

| 供应者文件 | Git blob |
| --- | --- |
| P5OriginalPresievedRoughRank.lean | `405be8a2a1f1727547dd00122de010174a10878a` |
| P5OriginalPresievedRoughPrimeSlots.lean | `372f8d4fe33135f96ee899654d11131e903a5c1e` |
| P4ASpliceDifferenceLowerModulus.lean | `e1649dbcfea3fb028e7728166ee69786aeae3554` |
| ActualRoughVectorEndpointBudget.lean | `62775dbc066976070a446d13f11d754c6307fe47` |
| P5ZU1011OriginalSixteenNearCapBoxProfiles.lean | `fc82222ff5366acb27562951519cfe920950ffc8` |
| P5ZU1011OriginalSixteenBoxCertificates.lean | `c2ababe249940afa7d9f2a6713eda5fc7245886d` |
| P5OriginalCommonBetaActualParameters.lean | `34c2aaf463973481c0f3d3f0561a5604ad4d3fd7` |
| LogPrimeBoxMesh.lean | `aa71d706a9f559e18fedfa77566012a310edc0db` |

C6 消费者位于 `docs/source-only/20261207-f086-w-physical-family-w/src/ImbalancedChen/P5OriginalWPhysicalAtomFamilyW.lean`，Git blob 为 `785863a2f13a04f58a42ca8c3ba81345e3cfeb85`。终端原文件 `P5OriginalElevenEventualAssembly.lean` 的 Git blob 为 `d5639f38d8c3c55b4fce6138ce5a2a1671e10571`。

## Terminal delta 与成本

`S1 / 原 hLower 路径 | F086 coefficient ancestor | C6 hmesh | before: padded-row实际rank接口 + N前单mesh未连接 | reuse: 原rough支持、canonical total cutoff、rank定义、mesh收敛、C6 | after(仅候选): 源码补齐这两项并调用C6 | new certified coverage:0 | root closed:false | next: 恢复可用编译环境后按固定源码/对象验收，先补C6归档状态。`

相比建立 full Dwell、证明所有 padded prefix 属于原 tuples 或重建 rank/mesh 理论，窄适配减少了无必要证明与对象重验。编译成本当前未知，不另开全工程重建，不将源级推导记录成已验证结果。完整原式闭合、S1 终端闭合及新认证有限覆盖均为 0。

详细读取与推导见同目录 `C7_SCOPE_REUSE_REVIEW.md`；本审查只读，没有运行 Lean 或推送。
