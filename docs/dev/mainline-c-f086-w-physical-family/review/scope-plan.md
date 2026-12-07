# C5：固定 rough rank 下的原标签家族精确分解

## 结论

父任务核实本轮基线为 `cce2685d5117853afc4d92690a767bda026a6232`。C4 已把一个固定 label word 的原 retained rough 整数单计数有限和，逐项绑定为同一 selected-row 的 literal `outerSigma`，并接到原 W 三组卷积。

**下一条最小主声明应为：固定 r 时，将原 `rough.filter (rank=r)` 的实际 outerSigma 有限和，精确分解为原 `outerCells r rho zeta ell mesh` 各 cell 的 `rough ∩ DR_J` 有限和。** 这些右端恰是 C4 的 fixed-atom 左端。证明中的唯一归属、弱降 labels 和 raw product-image rank 只作为内部供应；不以孤立存在性或一个 caller 的 coverage 假设替代主目标。

这先完成“整个标签家族在固定 rank 下”的精确对应。全 rank 的统一有限界、全部 prefix/profile 家族及解析墙面预算是后续连接；本轮不将它们一并展开。

## 1. 本轮读取及现有接口判定

已读取冻结稿 `audit/src/manuscript/paper/release-20261106/en/coefficient-appendix.tex` 的 finite approximation、whole-atom W、coefficient identity 和 parameter order 段，并核对当前 C5 HEAD 新取的：

- `work5/reuse-src/LogPrimeBoxMesh.lean`
- `work5/reuse-src/P5PresievedRoughGateMeshReserve.lean`
- `work5/reuse-src/P5PresievedRoughSmoothCover.lean`
- `work5/reuse-src/P5JointPresievedSlotAffineRealization.lean`

另对照 C4 最终源码及已有 canonical、fine-label、fixed-word normalization 接口。

**在这些已读取源码中，没有可直接调用的原 retained d 全标签家族有限和 decomposition。** 已有供应足够完成下一步，但尚未组合成该声明：

| 接口 | 已有精确内容 |
| --- | --- |
| `PresievedRoughSmoothCover.retained_rough_point` | 原 retained d 的 canonical slot log vector 同时属于原 `[rho,zeta)` product box 与 `roughRegion`；原 strict total/cube/order gates 均在其中 |
| `exists_logPrimeMeshCell` | 该 product box 内每个点存在原半开 cell；不需要丢弃 arithmetic endpoint |
| `logPrimeMeshCell_unique` | 在 `rho≤zeta` 下，原 cell 所有权唯一，包括内部公共端点 |
| `PresievedRoughGateMeshReserve.outerCells` | 原 family 是 cell 与真实 roughRegion 有交的有限 grid；不是另造的 atom family |
| `roughRegion_dictionary` | roughRegion 恰为原 upper-gate region 与 StrictAnti，不只是 padded endpoint 测试 |
| `fine_box_log_dictionary`、`mem_primeSlotBox_ofFn` | log cell 对应同一带 cap/w/Z/target exclusion 的实际 fine prime slot box |
| `canonicalSlots_prod`、`canonicalSlots_length`、`ofFn_slotVector` | 同一原 d 的 canonical product、物理 rank 和 literal vector/list 对应 |
| C4 `actual_outerSigma_fixed_atom_W` | 每个固定 J 的 `rough ∩ DR_J` 实际 σ 有限和已经有 W consumer |

`literalCover_at_cell`、`literal_sandwich` 只是几何点的 exact ownership/sandwich；没有完成实际整数 product image 的去重。`actual_rough_smooth_sandwich` 也是 smooth 上下夹逼，不是可以直接插入 σ 的等式。旧 `ActualPrimeFineWord*` 处理固定 word，且部分绑定旧 τj 网格；本轮无需迁移该网格。

## 2. 必须使用的原家族与支撑

对同一 selected row，保持：

```text
p       = boxPolicy (gridBox n j)
rho     = nu * epsilon^2
zeta    = cutoffExponent p (gridBox n j) eta
ell     = physicalResidual p (gridBox n j) eta
w       = N^rho
Z       = N^zeta = rowZ p (gridBox n j) eta N
L       = N^ell  = rowD p (gridBox n j) eta N
cap     = ceil Z
rough   = fixedRoughSupport (ordinaryRetainOdd L) N cap w Z
small   = actualSmallRosserSupport N cap w
```

固定 `r` 和原 mesh 参数 `m`，取原 family：

```text
J ∈ PresievedRoughGateMeshReserve.outerCells r rho zeta ell m
J : Fin r → Fin (m+1)
aR k = logPrimeMeshPoint rho zeta m k
bR k = logPrimeMeshPoint rho zeta m (k+1)
labels_J i = (J i).val
DR_J = (actualPrimeSlotBox
          (fun k => finePrimeSet N cap w Z (aR k) (bR k))
          (List.ofFn labels_J)).image List.prod
```

这是 C4 的原实际 fine sets 和相同 DR 定义。原 retention 始终在 `rough.filter (fun d => d∈DR_J)` 内；不从 `J∈outerCells` 推出整个 Cartesian box 满足原 retention。

粗 rank 与 mesh、selected row exponents 均固定后再量化 N。当前只处理固定 r，因此不借一个 N-dependent rank enumeration 冒充稿内 uniform finite rank family。

## 3. 单一建议主声明及实际消费者

建议名：`actual_outerSigma_fixed_rank_mesh_decomposition`（名称可由实现方按现有命名调整）。

保持 C4 前四个 prefix slot carrier 的列表表示 `TP`；它的内容只依赖同一 N/aP/bP，不依赖 rough J。不同 J 写出的 `atomSlotSets ...` 在这前四个 occurrences 上定义相同，可直接展开，不需要整套 `Fin 4 → ℕ` 有限和重索引。

令 `q(ts,e,d)=ts.prod*(e*d)` 仅作此处展示记号，`F(q)=if Squarefree q then H q else 0`。主结论为：

```text
∑ e∈small, ∑ ts∈TP, ∑ d∈rough.filter (fun d => d.primeFactors.card=r),
  outerSigma n eta j N w (nu*epsilon) aP bP inner delta fine cell q(ts,e,d)
    * F(q(ts,e,d))
=
∑ J∈outerCells r rho zeta ell m,
  ∑ e∈small, ∑ ts∈TP, ∑ d∈rough.filter (fun d => d∈DR_J),
    outerSigma n eta j N w (nu*epsilon) aP bP inner delta fine cell q(ts,e,d)
      * F(q(ts,e,d)).
```

右端每一项直接对齐 C4 `actual_outerSigma_fixed_atom_W` 的左端。没有替换 σ，没有改变原 β/smooth factors，也没有新增“所有 family atoms 已可 W 分解”假设。原 W geometry 的 hdis/htrace 仍应由其已有具体 supplier 在实际 W selected row、原 endpoint/mesh 条件下供应；不能把一个新的 `∀J, htrace` caller premise 当作本轮完成品。

如果实现时先在内部证明任意 `K(d)` 的原 rough finite-sum 分解，再取 `K(d)=outerSigma(q(ts,e,d))*F(q(ts,e,d))`，这是同一主目标的证明组织；无需新建抽象 partition 框架或额外公共系数定义。

实际 row 的 `1<L` 与 `rho≤zeta` 应从旧 selected-row 参数供应者推出。固定-rank decomposition 本身不需要非零 β、非零 σ、正 rank 或单独的 label-order 假设。

## 4. 最小证明供应：存在与唯一 DR 归属

### 存在性

对 `d∈rough` 且 `d.primeFactors.card=r`：

1. 用 `canonicalSlots_length` 将同一 canonical slots 长度对齐 r。
2. `retained_rough_point` 给同一 canonical log point 位于原 box∩roughRegion。
3. `exists_logPrimeMeshCell` 给一个原 J；原点本身就是 `J∈outerCells` 的 witness。
4. `fine_box_log_dictionary`、`ofFn_slotVector`、`canonicalSlots_prod` 给 d∈DR_J。

不能把“canonical vector 有唯一 cell”直接当成“任意 Cartesian product image 有唯一 J”；后者需要下面的去重连接。

### 唯一性

对 J、K∈原 outerCells 及 d∈DR_J∩DR_K：

1. 从每个 outerCells 的真实 roughRegion witness 导出 J、K 的 label words 弱降。若 i<k 而 J_i<J_k，半开 mesh 的端点分离强迫该 witness 的第 i 坐标小于第 k 坐标，与原 StrictAnti 冲突。此结论来自原 family，不作为新增前提。
2. 从两份 DR membership 取实际 prime lists。同产品的 prime lists 由 `Nat.primeFactorsList_unique` 得 Perm；不需要 β≠0。
3. 可只在唯一性证明内部使用局部选择：

   ```text
   owner p := if h : ∃ i : Fin(m+1), p∈actualFineSet i
              then h.choose else 0
   ```

   原 mesh 不交给 `owner_of_mem`。只对已知 slot members 使用它，无需为所有自然数证明 coverage，也无需新增公开 classifier 定义。
4. 将 prime-list Perm 映射到 owner labels；实际 slot membership 给映射后的 lists 恰为 J、K 的原 label words。
5. 两个弱降 label words 的 Perm 强迫相等，因此 J=K。重复 labels 保留；同一个 label 内交换不同素数只影响 C4 已处理的原 Mres，不产生新 family index。

从 `d∈rough∩DR_J` 到 `rank(d)=r` 则用实际 prime product length 与 rough squarefreeness的现成证明模式即可；该结论不作为 caller 许可证。最后以有限 sum_fiberwise／sum_eq_single 将唯一 DR 归属用于实际 σ 主和式。

## 5. 边界与排序审查

- lower endpoint 保留原 `w≤p`；upper endpoint 保留原 `p<Z`。
- 每个内部 mesh face 通过 `[lo,hi)` 的唯一所有权分到右侧相应区间，不使用连续零测度删除 arithmetic primes。
- 这里只需要原 `rho≤zeta` 的 mesh monotonicity 与 uniqueness。`exists_logPrimeMeshCell` 本身不要求严格间距。不要为了调用包含 wall 分支的较强 theorem 而无故新增 `rho<zeta` 假设。
- 当 `rho=zeta`，正 rank carrier 为空；rank 0 的空向量/空 word 与 d=1 仍按原 support 和 `1<L` 处理。
- canonical primes 严格下降；labels 仅弱降，重复 rough labels 必须允许。不能用严格 label ordering 去掉同一 fine interval 内的多个不同素数。
- 原 outerCells 包含 crossing cells。只要仍保留原 rough membership，精确 finite partition 可以使用这些 cells；这不等于已支付 wall approximation 或 smooth surplus 的误差。
- 完整 Sf 测试仍留在同一 F 上；C4 的实际 coefficient、sign、β、smooth 与阶乘均原样接受，不重新定义。

## 6. 本轮不应声称关闭的项目

完成上述声明后，可以记录“固定 rank 的原 half-open rough-label family 已对实际 retained d 精确分割，并已对齐 literal σ 的 C4 atom 消费者”。仍不能记录：

- 整个 rank 范围的统一有限界及其所有独立 frozen-row 支撑实例；旧 `actual_rough_rank_bound` 要求原 tuple provenance，不能直接套给独立 outer row；
- 全部 original prefix/profile/rank 家族的完整原式组装；
- crossing/order/rough-wall 的全族近似误差与预算；
- 解析 SW、signed PP、density/fallback 的同系数供应，或 h₁₀₁₁、最终下界。

直接由原 upper gates 得 d<L，再由 rough cutoff 得 rank≤floor(ell/rho)，可能是后续完整 rank family 的短供应路径；它不需要在当前固定-rank 唯一标签目标中提前实现。

现有 `RoughLogGridSmoothTensorPartition.sum_tensors_eq_one` 只在明确 interior reserve 上成立。不能把它当作全实际 rough support 的无误差分解，也不能把原 sharp mesh family 改为另一套 smooth coefficient 来回避端点。

本报告为只读范围与实现计划：未编译、未改已有源码、未推送；不将建议声明记为已实现或已验收。F/S1 terminal closure 增量仍为0。
