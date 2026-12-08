# C14：共同 mesh 原 W 数值接线候选的独立范围审阅

日期：2026-12-08。基线：`UyNewNas/goldbach-formalization@bcaa1a5ba47b3404c6241705fed29de0fcbc2d0d`，分支 `codex/mainline-c-f072-20261201`。

## 1. 结论及证据层级

**源级范围审阅 PASS；未发现 same-witness、量词窗口、beta exponent、完整原 signed identity 或调用方缺失假设的漂移。** 候选符合本轮 `MINIMAL_ADAPTER / INTEGRATE_OR_REUSE` 准入：一次取得实际预算 mesh，以同一 witness 联合给出原 C10 完整 family、一界、固定 scalar norm 及 whole-atom 原四项严格 NumericGates。

审阅对象为：

```text
work14/src/ImbalancedChen/P5OriginalWMeshNumericGates.lean
SHA-256 244a9bef2c3b0d52afc4e4171b55e97c9be89e08041f2351ea3eaa0cfa9cea25
19269 bytes / 359 lines
```

源文件声明一个 public theorem、一个 private geometry helper、零个新定义。审阅逐段阅读该候选、原 C7/C10、原 accepted geometry、whole-W threshold 和 native threshold，并独立比较完整 C10 结论。没有修改证明、编译、远端任务、联网或 Git mutation。

**本报告不提供编译或 kernel 验收信用。** Lean elaboration、最终实际声明清单（包括可能生成的内部 proof）、type/value edges、公理闭包、精确 source/object binding 与独立 kernel 必须由主执行的实际回执另行核定。源码中的禁止 token 扫描结果为空，但词法扫描不替代编译后公理审计。

## 2. 原 C10 完整类型保持：独立比较

已独立读取两个实际源文件，不执行会重写候选的 `build_candidate.py`，也不使用 drafts 中的 budget/numeric 文本进行替换。比较方法：

1. 从各源中提取相应 public theorem 名称至 `:= by` 前的完整 header。
2. 新 header 中保留 theorem 参数、`∃ mesh` 和最后一个 `∃ C : ℝ, 0 ≤ C ∧ ∀ N ...` 开始的全部原结论，仅删去中间新加的 budget 与 numeric 两个 conjunct。
3. 将新 theorem 名还原为原名后，逐字节比较。

结果：**PASS，完整 header 逐字一致**。

| 比较对象 | SHA-256 |
| --- | --- |
| 原 C10 源 | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| 原 C10 完整 header | `9ec216b6050f42e8ebc75f983074bf20bd7d15b9f7e277eb60492c1e1f62d5ec` |
| 独立恢复后的候选 header | `9ec216b6050f42e8ebc75f983074bf20bd7d15b9f7e277eb60492c1e1f62d5ec` |

因此不是只比较少数 coefficient lets 或 theorem 名称；原 inputs、量词、全部 let、signed finite identity、一界及 absolute scalar norm 的整个公共陈述都保持。

具体保留项包括原 `gamma1/gamma2/gamma3`、实际 `rho3`、smooth weight、label words、原三组 factorial、`(-1)^r` 与原 multiplicity denominator、even/odd Rosser beta、`ordinaryRetainOdd L`、`Squarefree`、`retainedRoughTest`、原 `R1/R2/smallRoughModuli` carrier、完整 `Finset.range (R+1)` 和 `outerCells`。没有把 signed identity 换成绝对值 bound，没有吸收或删除外部 scalar。

## 3. 同一 witness 和固定量的量词审查

新 public theorem：

```lean
ImbalancedChen.P5Z.OriginalWMeshNumericGates.
  exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates
```

其最外层是原 fixed parameters 和 selected W cell，然后 `∃ mesh`。同一个 mesh 的作用域包含：

- 所有 `r ≤ OriginalPresievedRoughRank.rankBound nu epsilon` 的原 `(r+2)*step ≤ delta` 预算；
- 原完整 scale/U 窗下所有实际 outer atoms 的 whole-W endpoint NumericGates；
- 原 C10 完整 identity、coefficient unit bounds 和固定 total scalar norm。

proof 只调用一次 `exists_selected_W_row_uniform_mesh_budget`，取得 `⟨mesh,hmesh⟩`。该 `hmesh` 原样输出；numeric branch 用 `hmesh r hr`；identity branch 的 `actual_outerSigma_fixed_rank_mesh_W` 也用同一个 `mesh` 与 `hmesh r hr`。没有另选 mesh，没有把两次存在性 witness 无证据合并。

scalar bound 的 C 在 proof 中定义为原

```lean
∑ r ∈ Finset.range (R + 1), ∑ J ∈ atoms r,
  (((r + 4).factorial : ℕ) : ℝ) ^ 3
```

其中 `R`、`atoms`、mesh 均在 N 前固定。C 不依赖 N、A、smooth 参数或 H。numeric branch 内局部量词的 scale 常数 `C` 与该 scalar norm 常数处在不同作用域；源码没有将二者混用，也没有把 N-dependent dyadic charts 纳入这个固定 scalar norm 声明。

准确的 witness 说法仍是：这个加强结论在一个共同 witness 上实现原 C10 的全部内容及新预算/gates。它不是宣称任意先前独立选取的 C10 witness 都具有未公开的预算性质。

## 4. Numeric 量词窗口和实际门槛

numeric conjunct 只保留原 suppliers 的 scale 参数条件：

```lean
0 < c
0 < C
0 < kappa
kappa ≤ sigma n eta / 200
0 < kappa0
kappa0 < kappa / (4 * (1 + kappa))
```

N threshold 位于这些固定参数之后，位于 `N,x,U,aP,bP,width,r,J` 之前。proof 真实取得：

- `Nw`：原 `exists_actual_W_whole_box_medium_threshold`；
- `Nq`：原 `exists_original15_medium_numeric_threshold`；
- 联合 `N0 := max Nw Nq`。

实际证明把 `N0 ≤ N` 分别传成 `Nw ≤ N` 与 `Nq ≤ N`，并由 `2 ≤ Nw` 得到 geometry 所需 `1 < N`。没有把 threshold、A 的合法性、NumericGates、mesh budget 或 endpoint geometry作为新自由 caller 证明假设。

完整原 x-window 保持：

```lean
c * (N : ℝ) ^ (1 - kappa0) ≤ x
x ≤ C * N
```

原 U-window 保持：

```lean
x ^ (2 * zeta n eta) ≤ U
U ≤ x ^ (1/3 + zeta n eta/2)
```

原共同尺度输出 `1 < x`、`C⁻¹*x ≤ N`、`N ≤ x^(1+kappa)` 来自 whole-W threshold，不是新增弱条件。`A := innerQuery x U (zeta n eta)` 的 `1 ≤ A` 与 `A ≤ N^(1/3)` 从 native threshold 的 query 部分直接投影。原 native theorem 把这两项放在 `∀ E m ... selectedPolicy<15` 之前，因此候选没有借用 native marked family，也不需要对 W 强加 `<15` policy 条件。

这两项 A 范围足以在同一个加强结论中实例化原 C10 identity branch 的任意合法 A；没有把 numeric conclusion 的 inner query 偷换成任意 A。

## 5. 同一 actual endpoint 和 beta 指数

numeric conjunct 的 endpoint 是：

```lean
v i := logPrimeMeshPoint (nu * epsilon^2) z mesh ((J i).val + 1)
abc := OriginalWWholeAtomMediumGates.betaEndpointFactors
  N (gridBox n j) eta bP v A (nu * epsilon)
```

原 identity 中 `labels r J i := (J i).val`、`bR k := logPrimeMeshPoint ... (k+1)`，所以这里的 `v` 与原 `out r J := groups N B eta bP (fun i => bR (labels r J i)) A` 是同一个实际 endpoint 函数。prefix `bP`、group query A、N、B 和 eta 都相同。

第三因子 beta exponent 始终为 `nu * epsilon`，与原 `betaLevel := N^(nu*epsilon)` 一致。原 C10 局部 `ell := physicalResidual ...` 继续只用于 `outerCells` 的 rough residual，没有混入 beta exponent。

结论直接使用原 `U1011OriginalFifteenMediumNumericGates.NumericGates`；proof 直接应用 whole-W continuation `hnum`。四个严格不等式没有重写、弱化、符号变化或端点常数膨胀。三个原 endpoint 的下界 `1 ≤ abc.1/abc.2.1/abc.2.2` 同时由旧 theorem 得到。

## 6. 几何 private helper 的来源和实际消费

唯一 private helper `actual_W_outer_mesh_numeric_geometry` 导出原 accepted C6 proof 已有的四项事实：nonnegative endpoints、antitone endpoints、`v i ≤ bP 2`、原 even-index cube strict bound。

该 helper 由真实 `J ∈ outerCells` 解出同一 half-open cell 的 witness 和 rough region gate。其 cube 推导保留原前缀 `S={k | k.val<i.val}`、`S.card+1≤r`、每端点偏移≤step，以及精确 `(r+2)*step` 支付。它没有把 cube/antitone 放回 caller 假设。cutoff 下界直接来自原 `common_parameters_on_selected_cell`，prefix ceiling来自原 xi reserve、`hloP` 和 `aP≤bP`。

它不使用 hmesh，也不要求 A；预算在原 numeric continuation 的实际消费点由共同 `hmesh r hr` 支付。退化 mesh 只需单调的非严格 cutoff lower bound；r=0 保留，所有条件自然在空 `Fin r` 上成立。没有添加 step>0、非空 rank 或只取 interior cells 的假设，完整 actual outerCells 域保留。

其余 numeric prefix 条件均由原 C10 条件得出：

- `0≤bP 2`：原 positive grid lower bound接 `hlo 2`；
- `bP 1≤bP 0`：`hsep 0` 接 `hab 0`；
- `bP 3≤bP 2`：`hsep 2` 接 `hab 2`。

helper 结果随后立即供给实际 `hnum`，没有留下无消费者的一般几何 API；没有重证 allocator、whole monomials、beta attachment 或四 gates。

## 7. 原 finite identity 与 norm 的复用

identity 分支直接调用已存在的 `OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W`，以同一 hmesh 得到每个 rank 的原 exact identity 与 unit bounds。

all-rank 汇总以 `Finset.sum_fiberwise_of_maps_to` 按真实 `d.primeFactors.card` 分纤维，并调用原 `selected_W_row_retained_rank_le` 覆盖所有 `d ∈ rough`。完整 `Finset.range (R+1)` 保留，未裁剪 rank 或丢弃 tail。最后一项直接使用 C10 private `actual_W_scalar_abs_le`。这些是必要量词/有限和接线，原 rank 截断、W identity和 norm 数学均复用原证明。

## 8. 可验收范围与不可宣称项

如果该精确源候选完成 strict/audit/kernel 与对象绑定，其实际新增成果可以表述为：**同一 N 前固定的原预算 mesh，联合实现原 C10 完整 W family 与该 family 的 whole-atom endpoint 四项严格数值条件，关闭一个必要数值接线祖先。**

对应计数：必要适配祖先 **1**；原 F086 闭合 **0**；h1011/S1 根闭合 **0**；新增必要有限数值覆盖 **0**。public/private 声明数量、旧 threshold 两次消费、四个 gates 数量和重用 norm 不分拆成多项新数学成果。

边界必须明确：

- 候选没有 import 或直接消费 C13 `P5OriginalWPhysicalDyadic`。C13 对任意同一实际 mesh 的 carrier identity仍可后续使用，但本候选没有将 all dyadic indices 的活跃性/length bounds和 `numeric_downward` 逐项接入。四 gates在此为 **whole-atom endpoints**。
- C11 support、C12 coprime、C13 dyadic algebra保留已有验收信用，不能描述为本轮主 proof 的直接消费。
- 没有构造完整 MediumAtom、证明 Fret 等于其 discrepancy、给出完整 `MediumAdmissible` 或 UniformAuxiliarySW。
- 没有证明 signed Medium / PP、density、N-dependent logarithmic chart error payment、wall/crossing/order/selector/collision budgets。
- 没有改变原固定外部输入边界、政策家族、负域、S2 精度或其他主线范围。
- 新模块局部验收、有限 source/object manifest和 archive restore不能替代最终根 pinned clean build或完整 production DAG 的 source certification。

## 9. 独立只读校验摘要

| 检查 | 结果 |
| --- | --- |
| 候选源 hash 与主执行锁定值 | MATCH |
| 原 C10 完整 header 独立字节比较 | PASS |
| 原 mesh budget supplier 调用次数 | 1 |
| 原 whole-W threshold 调用次数 | 1 |
| 原 native query threshold 调用次数 | 1，仅消费 policy 前 query facts |
| 源级新声明 | public theorem 1 / private theorem 1 / definition 0 |
| 禁止 token 词法扫描 | 无 axiom/sorry/admit/native_decide/unsafe |
| 新未付 caller budget/geometry/numeric/analytic 假设 | 未发现 |
| 编译、公理闭包、独立 kernel | 本审阅未运行，等待主执行回执 |

审阅依据为实际候选源、实际旧证明源和 `work14/geometry-reuse-review.md`、原准入 `work14/scope-review.md`。报告自身的 PASS 仅是有界源级范围审查，不应被转换为形式化数学 PASS。
