# C5：固定 rank 原标签家族的语义审查

## 审查结论与证据范围

**当前实际源码未发现数学方向、原支撑或证明范围方面的阻止项。** 它在一个固定 rough rank 上给出原 retained 整数的唯一 half-open outer-cell 所有权及精确有限和分解，并把该分解实际用于同一 selected-row 的 literal `outerSigma`。

审查对象：`work5/src/ImbalancedChen/P5OriginalWPhysicalAtomFamily.lean`，391 行，1 个任务专用 product-image 定义、3 个公开定理、2 个私有辅助定理。

读取时源码 SHA-256：

```text
60757ed21622a3470ff4b0f149321d3e09835e0bff9284dddb4277173654d077
```

相对已审候选，实际文件仅修正 dependent length 的 `cases`、StrictAnti 的显式参数引入，以及 consumer 中 physicalResidual 从有理数到实数的显式目标展开；原数学陈述、假设、集合和系数未改变。

父任务已报告 core strict PASS，并已修正 consumer 的上述实数展开接口。本报告没有运行编译、远程作业或修改 Lean 源码。**语义审查不是编译、kernel、公理或恢复验收**；这些状态应由各自真实 receipts 单独记录。

## 1. 原支撑及数学方向

`meshRoughProducts` 是同一实际 `finePrimeSet N cap (N^rho) (N^zeta)` 在原 `logPrimeMeshPoint` 半开端点上的 slot box 产品 image。它只是 C4 的 DR 的具体命名，没有改变 cap、target exclusion、rough cutoff、端点或 coefficient。

`retained_mesh_ownership` 的对象仍是：

```text
d∈fixedRoughSupport (ordinaryRetainOdd (N^ell)) N cap (N^rho) (N^zeta)
d.primeFactors.card=r
```

其结论在**原** `PresievedRoughGateMeshReserve.outerCells r rho zeta ell mesh` 内唯一取到 J，并且同一 d 属于该 J 的真实产品 image。

存在性由原 canonical slots 的 product/rank、严格降序、原 upper-gate log region、原半开 mesh 存在性与实际 fine-prime dictionary 提供。canonical 点本身是 outerCells 的 witness；没有构造替代 family。

唯一性的方向也正确：outerCells 的真实 roughRegion witness 先推出 label word 弱降；同产品的两个 prime lists 由 unique factorization 得 Perm；证明内局部 `owner` 经原 mesh disjointness 将它运输为 label-word Perm；两个弱降 label words 因而相同。没有把“canonical 点的 cell 唯一”直接误当成“任意 raw Cartesian 产品的 cell 唯一”。

`owner` 仅是私有证明中的局部选择，不是新增公共 classifier。排序和 coverage 都在证明内由原对象导出，未作为 caller 假设加入。

## 2. 固定 rank 有限和的完整性

`retained_fixed_rank_mesh_sum` 准确证明：

```text
∑ d∈rough.filter (rank(d)=r), F(d)
  = ∑ J∈原outerCells, ∑ d∈rough.filter (d∈DR_J), F(d)
```

每个原 retained rank-r 整数恰出现一次。若 rank(d)≠r，则同一原 rough support 给 d squarefree，而实际 DR 中 prime product 的长度给 rank(d)=r，故这些分支准确为零。该分支没有依赖 β 或实际 coefficient 非零。

F 是任意实值函数，符号、β、smooth weights 和其他 product tests 不被取绝对值、替换或重新选择。所有 crossing outer cells 仍保留；每个 cell 内仍与原 rough support 相交。代码没有由 outer-cell witness 推出整个 Cartesian box 被原 retention 接受。

## 3. 边界与重复 labels

- **r=0：** 无正 rank 假设。空向量、空 word 和产品1按原定义进入证明；d 是否计入仍由原 retained support 决定。
- **rho=zeta：** 假设只有 `rho≤zeta`，没有增强为严格间距。正 rank 的半开空区间情形与 rank0 情形均保留。
- **内部 mesh 端点：** `[lo,hi)` 保证唯一所有权，不依赖连续零测度删除 arithmetic primes。
- **prime 排序与 label 排序：** canonical primes 严格下降，但 labels 仅弱降；相同 fine interval 内的不同 primes 和重复 labels 没有被排除。
- **原 strict gates：** 仍在 roughRegion 与原 retained support 中；不会把 equality face 误算为通过 strict gate。
- **零项：** 不要求 β、smooth factor 或 outerSigma 非零。

## 4. 同一 actual outerSigma consumer 与准确终点

`actual_outerSigma_fixed_rank_mesh_decomposition` 两端直接使用已有的 literal `outerSigma`，并保留：

- 同一 selected j、boxPolicy、rowZ、rowD、cap；
- `rho=nu*epsilon²`、`w=N^rho`、原 `nu*epsilon` common-beta 参数；
- 同一 aP/bP、inner、delta、fine、cell、原 prefix/small carriers；
- 同一完整模数 `F(q)=if Squarefree q then H q else0`。

`1<N^ell` 从旧 `rational_parameters` 推出；`rho≤zeta` 从同一 selected-row `common_parameters_on_selected_cell` 的 w≤Z 与 rpow 单调性反推。没有把这两个事实新增为该实际 consumer 的 caller 假设。

每个 J 的前四槽 TPJ 与共同 prefix carrier 定义相同；DR 与 `meshRoughProducts` 定义相同。代码只按 d 的精确分割重新排列有限和，没有修改 σ 的值或将其替换成新 coefficient。

**当前结论终止于各个 C4 固定原子的物理左端。** 本文件没有在 proof value 中调用 `actual_outerSigma_fixed_atom_W`，也没有给出整族 W trace 或对整个 fixed-rank family 的 triple-convolution 改写。C4 定理的 hsep/cut、alphabet hdis 与实际 W htrace 在下一步应用时仍须由原供应者满足；本轮 decomposition 本身没有假装提供它们。

## 5. 最少必需 type / value 依赖检查

完整类型打印负责核对具体参数与同一 j；以下直接常量边负责核对实际供应链。通用 arithmetic、sum_comm 等无需另设硬性消费检查。名称以真实审计输出中的完整常量名匹配。

| 公开定理 | 最少 type 常量 | 最少 value 消费边 |
| --- | --- | --- |
| `retained_mesh_ownership` | `fixedRoughSupport`、`ordinaryRetainOdd`、`outerCells`、`meshRoughProducts`、`Nat.primeFactors` | `canonicalSlots_prod`、`retained_slots_log_region`、`exists_logPrimeMeshCell`、`fine_box_log_dictionary`、私有 `meshRoughProducts_unique` |
| `retained_fixed_rank_mesh_sum` | `fixedRoughSupport`、`ordinaryRetainOdd`、`outerCells`、`meshRoughProducts`、`Nat.primeFactors` | `retained_mesh_ownership`、私有 `meshRoughProducts_rank`、`fixedRoughSupport_squarefree` |
| `actual_outerSigma_fixed_rank_mesh_decomposition` | `outerSigma`、`rowZ`、`rowD`、`actualSmallRosserSupport`、`fixedRoughSupport`、`outerCells`、`Squarefree` | `retained_fixed_rank_mesh_sum`、`rational_parameters`、`common_parameters_on_selected_cell` |

两个 private 常量应从实际输出按声明后缀找到真实完整名称，不硬编码 Lean 生成的 private 编号。不要要求一个实际不存在的 consumer→C4 W theorem value-edge，也不要把 import 关系当成定理已被应用。

## 6. 本轮范围与未闭合项目

准确进展是：**在固定 rank 上，原 retained rough 整数已由原 half-open outer-cell label family 唯一分割，且该精确分割已用于同一 actual outerSigma 有限和。**

仍未完成全 rank 的统一有限家族组装、全族 W 几何实例化、整个 original prefix/profile family 的原式装配、crossing/order/rough-wall 近似误差预算、同一实际系数上的 SW/PP/density/fallback，或 h₁₀₁₁ 与最终下界。

冻结稿、原公式锁和稿外输入边界没有改变。固定-rank arithmetic partition 不等于全族 smooth approximation 或解析 coverage；F/S1 terminal closure 增量仍为0。
