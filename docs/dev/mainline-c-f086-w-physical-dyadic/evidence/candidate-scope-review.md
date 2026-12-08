# C13 候选范围审核：原 Wsum 的实际 dyadic carrier 重组

日期：2026-12-08。固定基线 `2cf074f26dafbb756cf4fdfc6c3110afc9ccaf01`，分支 `codex/mainline-c-f072-20261201`。

结论：**`PASS_SOURCE_SCOPE_AND_LITERAL_C12_IDENTITY`。** 候选符合 `work13/scope-review.md` 的最小准入目标：对同一原 W atom，证明从实际 product carriers 到三份 `Part3.factorCarrier` 的精确 signed 有限和恒等式。它不是只罗列已有 `reconstruct` / coprime 性质的重复 wrapper。

本报告只读候选和原 dyadic proof 修复 diff，只新写本文件；未编译、执行远端任务、修改 proof 或进行 Git 操作。strict/audit/kernel 与实际对象验收结果由主执行另行给出；本报告不预填其通过状态。

## 1. 审阅的准确候选

文件：`work13/src/ImbalancedChen/P5OriginalWPhysicalDyadic.lean`。

| 项目 | 本次读取结果 |
| --- | --- |
| SHA-256 | `29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19` |
| 大小 | 11,517 bytes，235 行 |
| Public theorem | `ImbalancedChen.P5Z.OriginalWPhysicalDyadic.actual_W_atom_dyadic_reassembly` |
| Private helpers | `actual_group_gamma_mem_carrier`、`sum_actual_carrier_eq_dyadic` |
| 新定义 | 0 |
| 新 caller proof 假设 | 0 |
| imports | `P5OriginalWPhysicalCoprime`、`P5UniqueHalfOpenDyadicFactors` |

静态去注释 token 检查未发现 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe`。这只是静态范围检查，不能代替实际编译、公理及依赖审计。

## 2. Literal 系数身份逐项核对

以 C12 公共 theorem 的 statement 为比较基准，在两个声明头中逐块提取 `let` 表达式，以下 **15 个 lets 全部逐字一致**：

```text
P Q out R3 g1 g2 g3 G gamma1 gamma2 gamma3 small betaLevel beta rho3
```

具体保持：原 `atomSlotSets`、`labelSet`、原 `groups` 和左右 occurrence words、`groupBlocks`、原 `smoothWeight`、三个 `G q * gamma Q gi q`、`actualSmallRosserSupport`、`(N:ℝ)^ell` betaLevel、按 `Even r` 选择 plus/minus 的原 beta、及 `smallRoughRho small R3 gamma3 beta beta`。

新增 statement 内的 `R1/R2` 是 C10 原 left/middle `actualPrimeSlotBox` 的 `List.prod` image。`abc` 正是 C11 已消费的 `betaEndpointFactors N B eta bP (fun i => bR (labels i)) A ell`；没有改用 dyadic 的两倍上端点或替代上包络。

原外部 scalar 保持为

```lean
c := (-1 : ℝ)^r / ((∏ i ∈ (List.ofFn labels).toFinset,
  ((List.ofFn labels).count i).factorial : ℕ) : ℝ)
scalar := c * factorial(g1) * factorial(g2) * factorial(g3)
```

这里 `factorial(gi)` 只是本文对原 `actualPrimeLabelBlocksFactorial gi` 的简写。候选使用的确切 Lean 表达式与 C10 固定 r、J 后的原 signed scalar 相同，包含所有 repeated-label 分母和三组分子，没有取绝对值、改号或删除乘数。

`Fret` 仍逐字为 `fun q => if Squarefree q then retainedRoughTest N cap w Z L H q else 0`。原 product 是 `a * b * q`，在等式两侧保持同一顺序。`L`、`H` 只是原 retained test 的值参数；没有把 test 换成随意的 analytic discrepancy。

**C10 实例化约束仍为 beta exponent `ell := nu * epsilon`，`L := rowD ...`。** C10 局部 `ell := physicalResidual ...` 只用于 rough mesh，不是当前 beta 指数。候选未重新选择 mesh，适用于 C10 已选择的同一 mesh 和每个原 atom；无 hmesh/Trace/disjointness/Nodup/analytic estimate 的新 caller 条件。

## 3. 实际 carrier 重组确有必要内容

原左端为 C10 固定原 atom 的 Wsum：在 `R1`、`R2`、`smallRoughModuli small R3` 上求和，乘原 scalar、原三个实际 coefficient 和完整 Fret。

右端按原三个 endpoint `abc.1/abc.2.1/abc.2.2` 的有限 `indices` 选 chart；每份整数求和改为实际 `Part3.factorCarrier (length ki)`；只把原 coefficient 变成既存半开 `piece`。这是原 `MediumAtom.signedError` 所规定 carrier 形状的必要有限表示准备。

两个 private helpers 各自解除一项真实缺口：

1. `actual_group_gamma_mem_carrier` 从原 normalized gamma 非零，通过已有 `occurrence_set_eq`、`slotBox_map`、`groupBlocks_word`、`raw_coefficient_perm`，取得同一实际 tuple fibre 非空，再取其 `List.prod` image membership。C11 的公共接口只返回正性和上端点，未返回此 carrier membership；因此该 helper 没有重复 C11 已输出的消费者结论。
2. `sum_actual_carrier_eq_dyadic` 消费已有 `reconstruct`，以 `S ∩ factorCarrier` 为共同有限集，分别证明两边域外项为零，完成实际 carrier 转换。其 support/membership 私有前提在公开主定理中真实解除，未向 caller 转移。

主定理对第一、二组用 `right_ne_zero_of_mul` 取得原 gamma 非零，再应用第一个 helper；第三组用既有 `smallRoughRho_eq_zero_of_not_mem`，从 rho3 非零取得真实 small/rough carrier membership。三个正整数端点支撑全部直接使用已验收 C11 `actual_W_atom_coefficient_support`，没有重证 cutoff。

最后只对三组依次应用上述同一个有限求和 transport，并用有限和交换与环恒等式排列原 scalar/乘积。没有三角不等式，没有把 signed sum 替换为绝对值上界，也没有丢弃零边界或空 group。

q = 0 的消失由 C11 的 `1 ≤ q` 支撑得到；q = 1 和 dyadic 上端唯一归属来自既有 half-open `piece/reconstruct/piece_support`。第三组 beta 的大小支撑仍取自 C11 已证的 actual nonzero-beta cutoff，不使用可能更大的候选小数 carrier 代替 cutoff。

## 4. 旧 dyadic 的修复审核及分类更新

旧输入保存于 `work13/supplier/attempts/attempt1/P5UniqueHalfOpenDyadicFactors.lean`，与前轮所读原源码相同：136 行，5,860 bytes，SHA-256 `e9cd584e309c1f9e7c1fc44e33a2c1387bf266b11d7402d77049dfb94a1a5fd0`。

当前修复副本为 `work13/supplier/src/ImbalancedChen/P5UniqueHalfOpenDyadicFactors.lean`：143 行，6,017 bytes，SHA-256 `d28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312`。

精确 diff 只有以下四处证明体变化：

| 旧声明 | 最小 proof 修复 | Statement/定义变化 |
| --- | --- | --- |
| `piece_one` | 在 simp 中明确提供 `Nat.log2 1 = 0` 的 rfl | 无 |
| `piece_support` | 对下界明确 `change Nat.ceil ... ≤ n` 并 `rw [Nat.ceil_natCast]` | 无 |
| `active_length_le` | 单独展开 `length` 后做 `exact_mod_cast hb.1` | 无 |
| `length_one_le` | `exact_mod_cast` 前明确 `dsimp only [length]` | 无 |

逐一比较全部 **16 个公开声明头（3 个定义、13 个定理）完全一致**；三个定义的内容没有变动。没有改 imports、half-open 定义、`indices`、reconstruct 结论、NumericGates 陈述、four strict directions 或 block bank cardinality。

根据父任务已报告的首轮严格编译 elaboration 失败和本次源码 diff，本轮该旧模块的分类应由初始准入中的可能 `VERIFICATION_ONLY` 更新为 **`MINIMAL_EXISTING_PROOF_REPAIR + VERIFICATION`**。四处 proof 细化不构成新的数学范围，也不允许把 16 个旧声明计为 16 项新数学成果。此报告确认修复范围；实际错误日志、重编译和 kernel 通过情况仍以主执行回执为准。

## 5. 保持的消费边界

这一定理没有构造 `MediumAtom`，没有建立原 Fret 与 `MediumAtom.discrepancy` 的解析同一性，也没有证明完整 `signedError` 估计。准确表述应是“将同一实际 Wsum 重组为原 Part3 carrier 形状的有限 signed 表示”，不能表述为“完成真实 signed Medium 应用”。

主 proof 实际使用 C11 support 和已有 carrier/有限代数供应者；虽然 import C12，候选没有重新证明或直接调用 C12 coprime 结论。C12 的互素性和 C10 的一界原样保留，未来可用既存 `piece_coprime/piece_unit` 传给这些 pieces，不能在本轮依赖统计中虚报为已经实际接入完整 `MediumAdmissible`。

同 C10 witness 的 mesh-budget / geometry 信息接口、完整 scale/residue/U/V/alpha/beta 条件、四 gates 的同族最终实例、logarithmic chart-cost 支付、uniform SW、实际 signed Medium / PP、selector/collision/wall，以及 F086/h1011/S1 根继续各自 OPEN。现成 `numeric_downward` 的核验不表示已经拿到同一实际 witness 上的 NumericGates 输入。

## 6. 计数与准入结论

新候选只含 **1 public + 2 必要 private helpers、0 新定义、0 新 caller proof 假设**。通过后至多记录 **1 个实际有限重组必要祖先**；旧 dyadic 的 16 个声明按旧 proof 修复与核验记录。新增原公式闭合、新增 S1 根闭合、新增必要有限数值覆盖均为 **0**。

本次准入没有扩大到新 policy/prefix、不同系数、额外解析根或生产全量编译；无源级阻断项。后续验收必须绑定本文所列精确 source SHA，若 proof 再变动则更新相应候选/attempt 身份，不能混用本次审阅哈希。
