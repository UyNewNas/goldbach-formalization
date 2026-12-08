# C12：原 W 数值供应者及同一 mesh 的只读复用核对

日期：2026-12-08。基线由主执行固定为 `b546129051bd678c07405b962ed304dfad89c4c7`，分支 `codex/mainline-c-f072-20261201`。

本报告只读本地已取回源码和前轮验收材料，没有编译、远端 probe、修改 proof 或推送。源码审阅不能代替实际对象/公理/内核验收。本轮主执行已选择更前置且明确必要的 **actual residue-coprime 支撑**；下述 mesh / dyadic 发现只保留为既有消费者边界，不据此扩大本轮证明任务。

## 1. 原 whole-W Medium 供应者可以复用的精确内容

`OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold` 已有完整原证明，使用的三个端点恰为

```lean
betaEndpointFactors N B eta u v A ell
= (wp (weight N u v) out.left,
   wp (weight N u v) out.middle,
   (N : ℝ)^ell * wp (weight N u v) out.right)
```

其中 `out := OriginalWWholeAtomGroups.groups N B eta u v A`。这与 C11 的实际系数支撑端点字面对应，因此无需重证 allocator、三个 monomial reserves、小 beta 第三组附着或四项 `NumericGates`。

该原 theorem 的参数顺序及前提不可略去：

| 阶段 | 实际原前提 / 结论 |
| --- | --- |
| 固定行族小参数 | `heta`、`hnu`、`heps`、`epsilon < epsilonBudget n eta nu0` |
| 固定尺度常数 | `0<c`、`0<C`、`0<kappa`、`kappa≤sigma n eta/200`、`0<kappa0<kappa/(4*(1+kappa))` |
| 统一阈值 | 先得 `∃ N0, 2≤N0`，再对所有 `N≥N0`、`x` 工作 |
| 原局部尺度窗 | `c*N^(1-kappa0)≤x≤C*N`；输出 `1<x`、`C⁻¹*x≤N≤x^(1+kappa)` |
| 原 HB 长度窗 | `x^(2*zeta n eta)≤U≤x^(1/3+zeta n eta/2)` |
| 原选中 W 行 | `j∈selectedCells n`、`boxPolicy (gridBox n j)=wPolicy` |
| Prefix 上端点 | 原 lower/padded upper box 条件；`0≤u 2`、`u 1≤u 0`、`u 3≤u 2` |
| Rough 上端点 | `∀i,0≤v i`、`Antitone v`、`∀i,v i≤u 2` |
| Rough reserve | `roughWidth≤delta`，且每个偶位置有 `cube v i<physicalResidual+roughWidth` |
| 精确应用点 | **`A := innerQuery x U (zeta n eta)`；`ell := nu0*epsilon`** |
| 已证结论 | 三端点各自 `≥1`，以及这三个原端点的全部四项严格 `NumericGates` |

因此 C11 的 `support ≤ betaEndpointFactors` 可以被原消费者使用，但不能仅凭这个 support 结论就宣称已经完成整个 `MediumAdmissible` 或真实解析应用。

## 2. C10 同一 witness mesh 的公开接口边界

已验收 `OriginalWUniformRankMesh.exists_selected_W_row_uniform_mesh_budget` 的公开结论为

```lean
∃ mesh, ∀ r ≤ OriginalPresievedRoughRank.rankBound nu epsilon,
  ((r:ℝ)+2) * logPrimeMeshStep (nu*epsilon^2) cutoff mesh ≤ delta
```

`exists_actual_outerSigma_uniform_rank_mesh_W` 的 proof 从这个 theorem 选择该 mesh，并把预算交给旧 C6 `actual_outerSigma_fixed_rank_mesh_W`。然而这个 C7 consumer 的公开结论没有再次输出 `hmesh`；C8 `exists_actual_outerSigma_all_rank_mesh_W` 和 C10 `exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm` 也没有重新输出它。

另一方面，已验收 `OriginalWWholeAtomGeometry.actual_W_halfopen_atom_preconditions` 的 proof 内确实推导了 `hv0`、`hvanti`、`hlate`、`hcubes`，最后调用 `actual_W_whole_atom_monomials`。其公开结论只保留 alphabet disjointness、小素数分离及实际 `Trace`，没有输出上述 rough geometry 或 monomial bounds。

**由现有 C10 existential 公开 type 本身，不能直接读取同一 witness 的 `hmesh`。** 再独立调用 mesh-existence theorem 会得到另一个存在 witness，不能自动认作原 C10 witness。这个事实是消费者接口中的信息未被输出，不是原 mesh 构造失效，也不是允许添加 `hmesh` 调用者假设的理由。

如果以后确需接通 full same-mesh numeric theorem，应先比较必要的信息传递适配成本并保存原已证 API，不复制 greedy grouping、monomial 证明，也不把几何前提藏到调用者。**本轮的 residue-coprime 支撑无需这项工作。**

## 3. 现有 dyadic 源码及证据限制

`P5UniqueHalfOpenDyadicFactors.lean` 已有可复用源码：

- `piece_nonzero`、`half_open`、`piece_support`：正整数以 `Nat.log2` 唯一归入半开块，输出原 `factorCarrier (length k)` 的包含关系。
- `active_index_bound`、`active_length_le`：非零 piece 的索引属于有限 `indices Q`，其 dyadic **下端长度**不超过原 endpoint `Q`。
- `reconstruct`：在 `f 0=0` 和实际非零 support 上界下，给出精确有限函数重构。
- `piece_unit`、`piece_coprime`：将既有一界或 residue-coprime 事实传给实际 piece。
- `numeric_downward`：在 `U≥0`、三个下端长度非负且各自不超过原端点时，直接保留原四个严格 gates；不需要两倍 endpoint 膨胀。

本地这份源码头仍写 `SOURCE ONLY / UNCOMPILED / ZERO FORMAL CREDIT`。前轮 `work11/geometry-reuse.md` 也明确没有核定其对象/验收状态。本子任务没有远端检查，因此**这里只计已存在源码，不计已验收供应者**；主执行若取得实际对象、源码绑定与核验证据，应在本轮独立记录，不能依据代码或注释直接升级状态。

单独把 C11 支撑代入上述 `active_length_le` / `reconstruct` 生成新的通用 wrapper，并不自动带来必要消费者闭合。真正后继仍须保留原系数、非零 carrier、局部尺度及完整实际解析实例；本轮不开展新的 dyadic 框架。

## 4. 当前选定 residue-coprime 目标的精确原消费者

`Part3.MediumAdmissible` 对 `gamma1/gamma2/gamma3` 的三项系数条件，都明确要求

```lean
gamma_i q ≠ 0 → Nat.Coprime q d.residue.natAbs
```

当前 W 原 residue 为原目标 `N`。C11 已给端点支撑，C10 已给同一系数的一界，但这两项结论并不在公开 type 中输出对 `N` 的互素性。因此实际 W 的 `gamma1/gamma2/rho3` 非零互素支撑是更直接的必要 coefficient gate，且不需要先处理第 2 节的 mesh/geometry 信息传递。

本子任务额外核实的最小复用点：

1. `mem_roughPrimeFinset` 给出每个真实 slot prime 的 `Nat.Prime p` 和 `¬p∣N`，故可直接用 `hp.2.1.coprime_iff_not_dvd.mpr hp.2.2.1` 得到 `p.Coprime N`。Fine slot membership 先取其 underlying roughPrimeFinset membership。
2. `actualSmallRosserSupport_coprime_target (N cap) w hd` 已给所有 `e∈actualSmallRosserSupport N cap w` 的 `e.Coprime N`。
3. 对原 `rho3`，非零有限 fibre sum 可提取实际 pair `(e,d)`；pair membership 本身就给 `e∈small`。为了互素性无需重取 beta cutoff，不必引入新的 level 假设；再与原 rough group product 对 `N` 互素及 `q=e*d` 合成。
4. 本地已读 `ActualFrozenSlotCoefficientRegrouping.lean` 有 slotBox prime、length、product-upper 与重排恒等式，但没有看到 slotBox-product-coprime 公共 theorem。限定本地已取回 Lean 集合的搜索也没有找到已写好的同一 literal gamma-coprime wrapper；这不等于宣称整个仓库无可复用 theorem。

以上只是源码层复用建议。`ActualSmallRosser` 本身沿用前轮明确的 runtime-only 来源边界；没有把同名当前源码反向认证为历史编译输入。主执行应按实际解析对象及 declaration audit 记录本轮验收。

## 5. 本地读取版本

| 文件 | SHA-256 |
| --- | --- |
| `work11/runtime-sources/P5OriginalWWholeAtomMediumGates.lean` | `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2` |
| `work11/reuse-sources/P5UniqueHalfOpenDyadicFactors.lean` | `e9cd584e309c1f9e7c1fc44e33a2c1387bf266b11d7402d77049dfb94a1a5fd0` |
| `work8/c6/downloaded/objects/round/evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean` | `eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb` |
| `work7/src/ImbalancedChen/P5OriginalWUniformRankMesh.lean` | `772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2` |
| `work9/src/ImbalancedChen/P5OriginalWAllRankMesh.lean` | `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328` |
| `work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean` | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| `work11/reuse-sources/ActualSmallRosser.lean` | `0dbcd4e45ededb9edfb601d8249cc554b3e53291985c09557ed2a9f5d4fb2cdf` |
| `work11/reuse-sources/Part3DistributionTargets.lean` | `a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc` |

结论：旧 four-gate/monomial 证明无需重做；同 C10 mesh 的几何信息输出及 dyadic 对象验收是独立记录的后继边界。本轮可先只补原实际三系数对 residue `N` 的互素支撑，继续保持原 F086 / h1011 / S1 根 OPEN。
