# 主线 C：本轮实际 smoothWeight / W 绑定的范围审查

父任务已核实 C HEAD `077b684a`。本审查只读取已有 `commit`、`audit` 和本轮 `work2` 源码，未启动远程任务、编译或修改现有证明。本文提到的本轮 Lean 候选仍以父任务实际编译、内核回放及审计结果为准。

## 结论

本轮最小合理目标是：**用同一个有界完全乘法权重 G，把上轮实际 outerSigma 的四个 prefix smooth 因子接到既有固定 W 三组 beta 卷积；原保留 rough 支撑继续显式存在。** 不另建 weighted-word/tensor 框架，也不证明全族覆盖。

具体交付应分清两条已经衔接但含义不同的等式：

1. 实际全 q 系数恒等式：`outerSigma q = G q * Σ(original t/e/d fibres)`。内层和仍逐字保留 `actualPrimeBoxTuples`、`actualSmallRosserSupport`、`fixedRoughSupport (ordinaryRetainOdd L)`、同一物理模数筛选、rank sign 和同一 beta。
2. 固定 W atom 的加权 regroup：在旧 theorem 的 `H` 中代入 `G * H`，得到 `gamma'_j = G * gamma_j`，第三组附着同一 beta 后 `rho'_3 = G * rho_3`。`H` 与全局 `Squarefree` 原样保留。

两者**尚不等于**“整个 outerSigma 已成为无 rough selector 的 W 卷积”。从实际原 rough 支撑的有限 fibres 到固定 rank/label Cartesian atom 族的完整对应、以及 crossing/order/rough-wall 覆盖预算，仍是后续任务。本轮新等式不需要提前完成这些任务，也不能把它们隐去。

## 一、原物理支撑与槽对应

令 `p = boxPolicy (gridBox n j)`，`Z = rowZ p ... N`，`L = rowD p ... N`，`w = N^(nu*epsilon^2)`，`betaLevel = N^(nu*epsilon)`。所有参数均来自同一 N、同一选中 box、同一 cutoff 和原 beta level。

| 实际对象 | 精确条件与既有供应者 | 不能替换成的条件 |
| --- | --- | --- |
| prefix `t : Fin 4 → ℕ` | `ht : t ∈ actualPrimeBoxTuples N aP bP`；`mem_actualPrimeBoxTuples_iff` 给四个原素数区间、`¬p ∣ N` 及半开端点 | 任意四素数或原 joint source membership；独立 outer box 并不自动是原 joint mark |
| small 因子 e | `he : e ∈ actualSmallRosserSupport N cap w`；`actualSmallRosserSupport_smallPrimeSupportedAt` 给 e 非零及所有素因子 `<w` | `beta e ≠ 0`；当前恒等式必须覆盖 beta 为零 |
| retained rough d | `hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z`；包括原 upper gates、平方自由、target exclusion、`w≤p<Z` | 仅满足 padded endpoint cubes 的任意 rough Cartesian tuple |
| canonical rough 槽 | `canonicalSlots N cap w Z d`；`canonicalSlots_length`、`canonicalSlots_prod`、`canonicalSlots_descending`、`canonicalSlots_original_upper_gates` | 根据某个 prime tuple 的临时 W 分组或丢弃 repeated-label multiplicity 的 quotient |
| 物理模数 | `(∏ i, t i) * (e * d)` | 省掉 e 的 complete modulus，或组内分别施加 squarefree 后替代全局 squarefree |

若要显式对齐固定 W 槽，取 `r = d.primeFactors.card`，把 canonical rough list 用其已证 length 转成 `s : Fin r → ℕ`。W 链原来使用 `Fin 4 ⊕ Fin r`，对应取值为 `Sum.elim t s`；原整词为 `wholeLabels r`。对应的数值列表是 `List.ofFn t ++ List.ofFn s`，乘积为 `(∏ i, t i)*d`。若别的接口写成 `Fin (4+r)`，只是四个 prefix 坐标在前、r 个 rough 坐标在后的固定重编号，不能随数值重新排序或改分组。

本轮乘法 G 的路线只用该完整乘积，故不需要为 `Fin (4+r)` 新造等价、tensor 定义、weighted Cartesian 计数或新的排列框架。之后需要具体 label membership 时，已有 `PresievedFineLabelPrimeBoxes.mem_primeSlotBox_ofFn` 与 `fine_box_log_dictionary` 可直接接入。

## 二、四个 smooth 因子如何进入 G

父任务当前定义：

`primeSmoothWeight p = ∏ i : Fin 4, if p ∈ prefixPrimeSet i then originalWeight_i(log p / log N) else 1`。

`smoothWeight q = 0`（q=0），否则对 `q.primeFactorsList` 的 **每次素因子出现**取上述因子的乘积。

该扩张保持以下事实：

- 原 smooth bounds 给 `0 ≤ f(p) ≤ 1`，故全整数上 `0 ≤ G(q) ≤ 1`。
- 必须用 `primeFactorsList` 保留 multiplicity，才能证明 `G(m*n)=G(m)*G(n)`，包括两个组共享素数的情形。不能偷换成去重 `primeFactors`。
- `G(1)=1`，所以 empty group、rough rank 0 的单位质量正确；`G(0)=0` 使完全乘法陈述覆盖所有自然数。
- 原 prefix prime sets 两两不交时，`f(t i)` 恰好是第 i 个原 smooth factor，其他三个因子都是 1。
- `common_parameters_on_selected_cell` 给 `w≤Z`；原 `hcut` 经 rpow 单调性给 `Z≤N^aP_i`。e 的所有素因子 `<w≤Z`，d 的所有素因子 `<Z`，因此它们都不落入任何 prefix prime set，`G(e)=G(d)=1`。
- 结合完全乘法得 `G((∏t_i)*(e*d))=∏ originalWeight_i`。此证明从 he/hd 出发，不除 beta、不要求 beta 或 smooth 因子非零。

已写候选 `work2/physical_bridge.snippet`，供父任务合并：

1. `prefixPrimeSet_disjoint_of_alphabet`：把旧 W `labelSet` 的自然数标签不交投影到前四个 `Fin 4` 标签。
2. `smoothWeight_actual_physical_product`：原 ht/he/hd 上的上述精确四因子恒等式。复用父任务已有 `primeSmoothWeight_on_prefix`、`primeSmoothWeight_of_below`、`smoothWeight_small`、`smoothWeight_mul/prime/one`。
3. `actual_outerSigma_eq_smoothWeight_rank_beta_fibres`：直接消费上轮 `actual_outerSigma_eq_rank_beta_smooth_fibres`，逐项按完整模数是否等于 q 分支，将 G(q) 提到三重有限和外。没有新增 unweighted coefficient 定义；原 rough selector 在和式中清楚可见。

## 三、W 几何实际供应了什么

`OriginalWWholeAtomGeometry.actual_W_halfopen_atom_preconditions` 的输入是选中 `wPolicy`、原 prefix 上下端点、width/xi reserve、固定 rough mesh `J ∈ outerCells`、mesh width reserve、固定 medium 长度 A。它供应：

- 同一半开字母表的 `labelSet` 两两不交；
- `w ≤ N^aP_i`；
- 在 **整 atom 的上端点** 上运行的同一个 W `Trace`。

它没有供应“整个 Cartesian rough box 都在原 retained support”。它从 `houter` 提取一个原区域 witness，并推出上端点的 **padded** cube 不等式。这个结论足以支付固定 W endpoint allocation，不足以删除物理 residual selector。

`PresievedFineLabelPrimeBoxes.original_upper_on_fine_box` 是另一个更强的桥：需要原 `htotal`、各偶槽的严格原 `hcubes`，以及所有不同 rough 槽间的 `b_j ≤ a_i`。有重复 rough labels 时，这种逐槽严格分离通常不能成立，不能为了调用它偷偷要求 labels 全部不同。原 within-label factorial 正是为保留这些 repeated labels 而存在。

冻结源稿 `coefficient-appendix.tex` 的 W 段落要求分组只依赖整 atom 的 endpoint 数据和 medium 长度，禁止依赖某一算术 tuple 或 discrepancy sign；当前 `groups ...` / `Trace` 的复用满足这个要求。所有三个组必须继续使用同一 `out.left/middle/right`，不能单独再跑一次 greedy allocation。

## 四、加权 regroup 的审查

已只读审查 `work2/src/ImbalancedChen/P5OriginalWWholeAtomSmoothConvolution.lean`：其路线是调用既有 `W_whole_atom_beta_regroup`，传入 `fun m => G m * H m`，再用完全乘法和 `G(e)=1` 改写。

该候选保持：

- 外部 scalar 仍为 `(-1)^r / M_res`，随后恰好乘一次原三个 `actualPrimeLabelBlocksFactorial`；没有改成 group length factorial。
- beta 在固定 rough rank r 上一次选择：r 偶用 plus，r 奇用 minus。不得依赖某组的长度或 weighted gamma 的符号。4+r 与 r 的偶性当然可证明相同，但物理定义仍明确使用 rough rank r。
- `rho'_3` 是对 `G*gamma_3` 附着原同一 beta 的真实 `smallRoughRho`；因两条 beta 分支传入的是同一已选 beta，`rho'_3=G*rho_3` 没有额外 sign 依赖。
- `F(m)=if Squarefree m then H m else 0` 保留在完整物理模数上。没有移除跨组 collision 或 β 因子与其他组的 collision。
- 全整数一界由旧 gamma/rho 界及 `0≤G≤1` 得出，不需要 squarefree 或 beta 非零。
- `H` 原样携带任何已经构造的原 residual selector。本 theorem 本身没有证明该 selector 已由 Cartesian box 自动满足。

该候选在语义上与实际 G 桥一致。本审查没有给它编译或内核 PASS。

## 五、可复用接口与不应重复的工作

既有 `P5LiteralWeightedPrimeWord.wordFunction_expansion` / `wordFunction_coefficient` 可表达任意索引类型的非负 prime weights；`P5WeightedLabelMultinomialComparison.original_normalized_coefficient_le_total` 保留原 per-label factorial。它们是有用的未来接口，但本轮 G 路线已经由当前 W `H` 参数直接支持，接入这些文件会引入 common-carrier indicator、NNReal 转换和新 normalization 对接，当前没有必要。

`P5RoughLogGridSmoothTensorPartition.sum_tensors_eq_one` 只有其写明的 endpoint reserve 内才能得精确一。`tensor_error_supported` / `prime_partition_error_supported` 只定位误差支撑，不能直接当作已支付 rough-wall 预算。因此本轮不把新的 rough smooth tensor 乘进现有 outerSigma，也不宣称所有 rough smooth labels 的和恒等于原 coefficient。

上轮 `actual_outerSigma_eq_rank_beta_smooth_fibres` 已解决实际 t/e/d 有限 fibres，本轮应直接消费；不再复制 `sum_smallRoughModuli`、factorization uniqueness、canonical rough slots 或新建泛化 weighted convolution 库。

## 六、验收文字边界

若父任务完成验收，可报告“实际 outerSigma 的四个 smooth 因子已绑定到同一个有界完全乘法权重，并通过既有固定 W regroup 保留原 beta 与 factorial scalar”。还应明确“全 q 物理 fibres 继续保留原 retained rough selector；固定 atom 覆盖、crossing/order/rough-wall、SW/signed PP、密度及最终 h1011 均未在本轮宣称闭合”。

## 读取依据

- `commit/docs/source-only/20261207-f086-physical-smooth-row/src/ImbalancedChen/P5OriginalPresievedOuterSmoothRow.lean`：上轮两条实际 outerSigma 恒等式。
- `audit/P5OriginalWWholeAtomGeometry.lean`：`actual_W_halfopen_atom_preconditions`。
- `audit/P5OriginalWWholeAtomBetaConvolution.lean`：`W_whole_atom_beta_regroup`。
- `audit/P5OriginalWWholeAtomNormalized.lean`：原 labelSet、occurrenceLabel、groupBlocks、actual_group_gamma。
- `audit/src/docs/source-only/20261207-f086-w16-whole-atom-groups/src/ImbalancedChen/P5OriginalWWholeAtomGroups.lean`：固定 W groups 与 monomial 供应者。
- `audit/src/ImbalancedChen/P5PresievedFineLabelPrimeBoxes.lean`：槽与对数区间字典、严格整盒原 upper-gate 定理。
- `audit/src/ImbalancedChen/P5OriginalPresievedRoughPrimeSlots.lean`：canonicalSlots 原支撑、rank 与 sign。
- `audit/src/manuscript/paper/release-20261106/en/coefficient-appendix.tex`：W 整 atom endpoint 算法、within-label factorial identity、共同 beta 附着与全局 squarefree 边界。
- 本轮 `work2/src/ImbalancedChen/P5OriginalWActualSmoothWeight.lean` 与 `P5OriginalWWholeAtomSmoothConvolution.lean`：当前候选定义及实际 W consumer。

## 七、验收源码的独立范围复核（strict compile2 后）

本节是上述草案阶段审查的补充。首次复核的 strict compile2 源码 SHA-256 与父任务提供值一致；之后的注释澄清版本见本节末尾，其新验收须绑定新字节：

| 模块 | 最终源 SHA-256 |
| --- | --- |
| `P5OriginalWActualSmoothWeight.lean` | `e0ba2a388cd9c236f79287516b1cd31e6813d0d6a5ef6bef1cc6d98dd2af0fe7` |
| `P5OriginalWWholeAtomSmoothConvolution.lean` | `9e80677ef83c254206b7efacc4c137480e9c74d466f96eff146d4297e7860272` |

父任务报告两模块 `strict compile2` 均 exit 0；本审查未重复编译，也未据此额外宣称内核回放或公理审计结果。

### 最小新增假设审查

`actual_outerSigma_eq_smoothWeight_rank_beta_fibres` 相比上轮实际 fibres，**显式新增的数学前提只有四个 prefix prime sets 两两不交的 `hdis`**。其余 hN、heta、hnu、heps、epsilonBudget、selected j、hsep、hcut 以及 same N/row/cutoffs 均保持。`G` 是源码中具体构造并证明有界、完全乘法的函数，不是外部假设。没有新增 beta 非零、smooth 因子非零、正 rough rank、不同 rough labels、整 Cartesian box 原 upper-gate admissibility、SW 或 PP 前提。

应准确区分“新定理仍有 hdis 参数”与“固定 W 场景已有供应者”：`prefixPrimeSet_disjoint_of_alphabet` 证明了从原 W common alphabet 不交到该 hdis 的投影；原 `actual_W_halfopen_atom_preconditions` 在其写明的 W 几何条件下供应完整 alphabet 不交。新 all-q theorem 本身没有在 proof 内直接运行几何 theorem，也不宣称仅凭其余旧参数便已自动取得 hdis。就原固定 W 目标而言，这是复用既有几何供应，不是新增未证明的解析输入。

`W_whole_atom_smooth_beta_regroup` 相比旧 `W_whole_atom_beta_regroup`，增加的是明确的 smooth 参数 `inner/delta/fine/cell` 与构造出的 G；数学前提仍只有原 `htrace`、整个 alphabet 的 `hdis`、`hcut`。证明实际调用旧 beta theorem 的 `H ↦ G*H`，随后使用 G 的完全乘法、small support 上 `G(e)=1` 和 `0≤G≤1`。原 `(-1)^r / M_res`、三个 group factorial、rank 固定后选定的 beta、同一 groups 与完整模数上的 squarefree test 均没有更换。全部自然数、zero beta、r=0、重复素数的中间 Cartesian fibres 都仍在定理范围中。

### 原公式范围与 H 注释的具体限定

**数学陈述与证明没有发现范围偷换；strict compile2 版本的说明文字需要明确限定。** 当时文件顶部写：

> The test H is carried unchanged, including any original rough retention selector supplied by the physical-row consumer.

当时 theorem 注释另写：

> No retained-rough selector is deleted from H.

这些句子可作条件性理解，但 `H : ℕ → ℝ` 的实际类型只允许它依赖**完整物理模数**。当前源码没有构造一个原 retained-rough selector 的具体 H，也没有证明原 `(t,e,d)` selector 在对应 W product fibres 上只依赖完整模数，更没有把新的 all-q 实际 fibre 和式具体改写成该 W atom 的 LHS。因此“supplied by the physical-row consumer”容易让读者误以为这项实际绑定已经存在。

建议父任务仅澄清说明文字，不改数学声明或 proof；例如顶部可写：

```text
The test H is an arbitrary function of the full physical modulus.
Any selector already proved to factor through that modulus is retained
when encoded in H. This file does not construct that encoding for the
original retained-rough selector or identify the complete outerSigma
fibre sum with this W atom.
```

theorem 注释可相应写：

```text
Any selector encoded as H(full modulus) is retained. The concrete
binding of the original retained-rough selector to H is not supplied here.
```

严格说来，本轮实际已经完成的是两件事：原 outerSigma 的全 q 有限 fibres 把原 rough selector 保留在求和域里，并提取同一个 G(q)；固定 W Cartesian atom 的旧 beta 卷积接受该 G 并保留任意完整模数 test H。二者使用同一个 G，仍没有声称原 selector 已被构造成 H 或 whole-family coverage 已完成。

后续若要作该实际绑定，至少需要明确目标 fixed rank/label atom 与原 residual d 的对应，并证明要放入 H 的 selector 在这些完整乘积 fibres 上有定义且取值正确。原 support 上的 factorization uniqueness 是可复用资源，但不能把“可能由唯一分解推出”记作本轮已经给出的 Lean 证明。尤其不能用 W 的 padded `houter` witness 代替这一步。

本审查只追加本节；未修改两模块源码、未启动编译。

### 注释收紧后的复核结论

父任务随后只收紧 W 文件两处注释。本审查已读回当前文件：顶部明确 `H : ℕ → ℝ` 只是完整模数函数，并写明原 retained-rough selector 的具体编码及其与 physical fibre sum 的对应 **are not supplied here**；theorem 注释也明确 **actual selector binding is a separate obligation**。

**这一修改已充分消除上述措辞歧义；当前声明、proof 和说明无需为本轮范围审查继续修改。** 不需要新增 selector 编码定理来完成本轮已授权的 smooth multiplier 传递，更不能把这个后续义务临时加进本轮证明范围。最终汇报仍应把实际全 q fibre 的 G 提取与固定 W 加权 regroup 分别陈述，不能把它们合并写成“原 retained-rough selector 已接入 W”。

当前只读 SHA-256：G 模块仍为 `e0ba2a388cd9c236f79287516b1cd31e6813d0d6a5ef6bef1cc6d98dd2af0fe7`；W 模块更新为 `9723b6a778f3e7a7240786927a63cfe073658caa259187a66782fcf97e445785`。父任务将重新 strict compile 并审计这些字节；之前 W 的 compile2 源哈希不是当前版本的新验收记录。
