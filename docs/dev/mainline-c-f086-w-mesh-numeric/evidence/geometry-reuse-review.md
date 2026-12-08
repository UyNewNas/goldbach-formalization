# C14：同一实际 rough mesh 的数值几何出口审阅

日期：2026-12-08。父代理核定的基线为 `UyNewNas/goldbach-formalization@bcaa1a5ba47b3404c6241705fed29de0fcbc2d0d`，分支 `codex/mainline-c-f072-20261201`。本报告先只读精确本地源码及历史证据；随后按父代理明确指示起草 `work14/drafts/ActualWMeshGeometry.lean`，供单一接线模块使用。子任务未编译、未运行远端任务、未进行 Git 写入、未修改旧源码。本报告和片段本身新增形式验收信用为 0。

## 1. 结论

现有 `OriginalWWholeAtomGeometry.actual_W_halfopen_atom_preconditions` 的公开返回值只有 alphabet disjointness、小素数分离与原 allocator `Trace`。其 proof 内的 `hv0`、`hvanti`、`hlate`、`hcubes` 没有单独声明为可调用的公开或私有 theorem；从 `Trace` 不能反向投影这些事实。检查的 `PresievedRoughGateMeshReserve` 和 `LogPrimeBoxMesh` 公共 API 也没有直接给出这个四项组合。

**关键成本区别：这四项 rough-endpoint 几何本身不使用 `hmesh`，也不使用 `A`、`hA`、`hAupper`。** `hmesh` 只在最后应用 `actual_W_whole_atom_monomials` 时用于支付 roughWidth。因此，可以在任意给定的原实际 mesh 上暴露这个局部几何结果，包括 C10 返回的同一个 witness；这一步不必修改 C7/C8/C10，也不必给调用方新增 mesh budget 假设。它不能单独补出 C10 丢失的预算。

若本轮的验收目标是完整的“同一 witness 的实际四项数值测试”，仍需另行保存/传递 C7 实际选择的预算，并把它与同一个 physical identity/norm family 合并。不能把“任意同 mesh 的几何已输出”写成“同 C10 mesh 的预算已输出”。

## 2. 真实消费者与冻结稿路径

直接消费者：

```lean
ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold
```

该已验收 theorem 已证明原 whole-W groups 的三项 monomial、第三组完整 beta attachment、N 到完整乘积尺度 x 的 rescaling，以及全部四个严格 `NumericGates`。它对实际 `v` 需要：

```lean
(∀ i, 0 ≤ v i)
Antitone v
(∀ i, v i ≤ u 2)
roughWidth ≤ (delta wPolicy (gridBox n j) eta : ℝ)
(∀ i, Even i.val → cube v i <
  (physicalResidual wPolicy (gridBox n j) eta : ℝ) + roughWidth)
```

应用时固定：

- `u := bP`；
- `v i := logPrimeMeshPoint (nu * epsilon ^ 2) z mesh ((J i).val + 1)`；
- `roughWidth := ((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon ^ 2) z mesh`；
- `A := innerQuery x U (zeta n eta)`；
- beta 指数为 `nu * epsilon`，不是 `physicalResidual`。

冻结稿 `coefficient-appendix.tex` 第 300 行保持完整尺度 `x=UV`、residue `N`；第 303 行要求同一 normalized separate one-bounded/coprime coefficients；第 304 行要求四项严格 size tests；第 306 行还保留 local logarithmic accuracy、chart summation、collision 等独立误差。这一适配只服务第 304 行的真实 endpoint 条件，不能扩大成 full Medium / signed PP 或 F086/h1011 根闭合。

## 3. 原 proof 中恰好必要的输出

精确 geometry donor：

`work8/c6/downloaded/objects/round/evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean`

| 事实 | 原源码位置 | 实际依赖 |
| --- | --- | --- |
| `nu * epsilon^2 ≤ z` | 142–150 | 原 `common_parameters_on_selected_cell`、`N>1`、原小参数 budget；由 rpow 单调反推。 |
| `0 ≤ step`、mesh monotonicity | 151–153 | 上述原 cutoff lower bound；允许退化 mesh，不要求严格正 step。 |
| `v i ≤ z` | 154–158 | `logPrimeMeshPoint_mono` 与 `logPrimeMeshPoint_last`。 |
| `hv0` | 159–162 | mesh 左端点非负及 `logPrimeMeshPoint_zero`。 |
| `hvanti` | 166–177 | 实际 `J ∈ outerCells` 提供同一 cell 的真实 strict-anti witness，结合 half-open cell 和 mesh monotonicity。 |
| `hcubes` | 178–208 | 同一 outer-cell witness 的原 cube inequality；每个 endpoint 的偏移至多 step；严格原 cube 加上精确 `(r+2)*step`。 |
| `hlate` | 215–216 | `v≤z`、原 `xi` reserve、`aP≤bP`。 |

这四项不需要原 `actual_mesh_alphabet_disjoint`、`prefix_separation`、`actual_W_whole_atom_monomials`，也不需要 allocator 推导。应复用它们依赖的原 mesh/roughRegion primitives，而不复制 monomial、four-gate 或 Trace 证明。

## 4. 最窄直接适配的候选类型

以下为源级建议签名，**尚未编译**。按现有 geometry 的命名空间和 `open` 声明解析；可作为一个新接线模块内的私有 lemma，供真正组合结果消费。若只将该必要几何出口作为本轮最小增量，公开它也有明确的原 numeric consumer，但应明确预算仍缺失。

```lean
theorem actual_W_outer_mesh_numeric_geometry
    {n N r : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hN : 1 < N) (heta : 0 < eta)
    (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : U1011OriginalFifteenNativeGridCells.Grid n)
    (hj : j ∈ selectedCells n)
    (hp : boxPolicy (gridBox n j) = wPolicy)
    (aP bP : LogFour) (hab : ∀ i, aP i ≤ bP i)
    (width : ℝ)
    (hwidth : width ≤ (xi wPolicy (gridBox n j) eta : ℝ) / 2)
    (hloP : ∀ i, ((gridBox n j).lo 3 : ℝ) - width ≤ aP i)
    (mesh : ℕ) (J : PresievedRoughGateMeshReserve.Grid r mesh)
    (houter : J ∈ PresievedRoughGateMeshReserve.outerCells r
      (nu * epsilon ^ 2)
      (cutoffExponent wPolicy (gridBox n j) eta : ℝ)
      (physicalResidual wPolicy (gridBox n j) eta : ℝ) mesh) :
    let z := (cutoffExponent wPolicy (gridBox n j) eta : ℝ)
    let v := fun i : Fin r =>
      logPrimeMeshPoint (nu * epsilon ^ 2) z mesh ((J i).val + 1)
    let roughWidth := ((r : ℝ) + 2) *
      logPrimeMeshStep (nu * epsilon ^ 2) z mesh
    (∀ i, 0 ≤ v i) ∧ Antitone v ∧ (∀ i, v i ≤ bP 2) ∧
      (∀ i, Even i.val → PresievedRoughSlotAffineGates.cube v i <
        (physicalResidual wPolicy (gridBox n j) eta : ℝ) + roughWidth)
```

`hsep`、`hlo`、`hhi`、`A` 与 `hmesh` 均不在该几何签名内；没有扩大原数学范围，而是只提取原 proof 已用的端点事实。证明保留原 selected W cell 和原 cutoff/residual/xi，避免另建任意 region/general geometry 框架。

需保留的 corner cases：`r=0`、`nu*epsilon^2=z` 的退化 mesh、包含 crossing cells 的完整 `outerCells`。原几何 proof 已处理它们；不要改用只适用 `a<b` 的 `logPrimeMeshLoHi_bounds`，因为这会无必要排除退化 mesh。`logPrimeMeshPoint_mono` 只需 `a≤b`，可直接保留。

## 5. 组合到现成 NumericGates 的最少剩余输入

除同一 witness 的 `hmesh r hr` 外，其余 prefix 侧条件均直接来自原 C10 既有输入：

- `0 ≤ bP 2`：由 `gridBox_lower_positive n j 2` 和原 `hlo 2`。
- `bP 1 ≤ bP 0`：`hsep 0` 接 `hab 0`。
- `bP 3 ≤ bP 2`：`hsep 2` 接 `hab 2`。
- prefix padded upper/lower：原 `hlo`、`hhi`。
- `N0`、完整 x-scale window、U window：调用 `exists_actual_W_whole_box_medium_threshold` 的原量词，不能改成新的自由 numeric 假设。

因此，后续正确的组合形状应保留一个共同 existential mesh，在其作用域内同时给出 physical identity/norm 和上述实际 atom 的 `NumericGates`。若只拿到现有 C10 existential，`hmesh` 仍不可由其 type 推出；再独立调用 C7 预算存在性不会自动得到同一 witness。编译器 `let` unfolding 或 proof irrelevance 不会修复这一逻辑缺口。

## 6. 路线及剩余成本比较

| 路线 | 数学 / 工程成本 | 结论 |
| --- | --- | --- |
| 投影现有 `actual_W_halfopen_atom_preconditions` | 返回值没有四项几何，成本无关 | 不可行。 |
| 从原 generic mesh primitives 重接最窄实际几何 | 约一个局部 proof、一个新输出点；原 proof 身份可逐段追溯；旧已验收对象可保持原样 | 最小独立几何适配候选。属于 `MINIMAL_ADAPTER` / `INTEGRATE_OR_REUSE`，不是新增 monomial 或 analytic 数学。实际编译时长未知。 |
| 原地提取 shared geometry helper，使旧 API 调用它 | 同一局部 proof，并改写 geometry 的 proof body；旧 API type 保留；必须重验改变的 geometry 和真实受影响对象 | 最易形成单一 canonical proof body，但必须计入对象绑定及必要下游重验成本，不能按“只改一文件”估计。 |
| 同一新模块中补 geometry 并接同 witness budget/identity/norm | 前项加 C7/C8/C10 原 fixed-mesh/assembly/norm 的最小复用接线 | 若父代理的 mesh 审阅找到可复用 helper，这是较完整本轮目标候选；不需要重证 monomials/four gates。 |
| 给新结论添加自由 `hmesh`/`hvanti`/`hcubes` 然后宣布实际 closed | 把真缺口转给调用方 | 拒绝作为实际闭环；fixed-mesh helper 只有被真实 witness supplier 消费时才计相应组合闭合。 |

本报告不宣称新 helper 的源码路径全局最优。决策应与同时进行的 mesh reuse 审阅合并；禁止在未检查原 fixed-mesh/norm helpers 的情况下默认重写整个 C7→C8→C10 链。

## 7. 准入与停止边界

- Root：S1 默认 b=3/4；原 F086/h1011 负域及原全套参数不变。
- 直接 consumer：原 `exists_actual_W_whole_box_medium_threshold` 的同一个实际 `v`；随后 C13 dyadic `numeric_downward` 可沿原端点向下使用四 gates，但活跃块条件仍须真实证明，不能把显示 indices membership 冒充非零活跃性。
- 复用：现成 whole-W monomials、beta attachment、strict numeric gates、C7 budget existence、C10 physical coefficient identities/norm；不重证它们的数学。
- 接口缺口：几何事实只在旧 proof 内；预算只在 C7 proof 内，现 C10 public type 未保留。
- 验收：只编译实际必要新/改对象；完整新声明 type/value edges、公理审计、独立 kernel、source/object 绑定；旧已验收输入引用历史证据。
- 停止规则：若新适配只能通过新增未供给几何/预算假设编译，或必须改变 mesh、coefficients、beta 指数、Squarefree/retainedRoughTest、outer-cell 集合、完整 x/residue，则该候选不合格；回到复用成本审阅，不延伸到 analytic 根或其他 row/policy。
- 本报告新增 root 闭合 0、必要祖先闭合 0、finite coverage 0。未来若只验收上述几何出口，只能计该必要几何出口，不能计预算或 NumericGates 实际组合已闭合。

## 8. 本次检查的源码指纹

| 对象 | SHA-256 |
| --- | --- |
| 原 accepted geometry | `eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb` |
| 原 W whole-box Medium supplier | `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2` |
| 本地 `P5PresievedRoughGateMeshReserve.lean` | `9d9fb1c39785a7139e6416a1455bfe024070588bee88502259de52b147232d77` |
| 本地 `LogPrimeBoxMesh.lean` | `87a74de7869ba717f40441baf074d47271444d8641fcea63d21a39bfc3f6be7d` |
| C7 uniform-rank mesh source | `772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2` |
| C10 scalar norm source | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| 冻结 `coefficient-appendix.tex` | `267af54481f344e806d4cb3ad602aa7f32020b930845e2aa152b7daaa2f9a440` |

这些 hash 标识实际读取的文件；只读本地源文本本身不替代新对象编译验收，也不扩充既有强 source/object 绑定集。

## 9. 父代理选定路线后的片段与 query 复用

父代理明确选定单个新模块：从 C7 选择实际 budget mesh，在该同一 witness 上复用 C6 fixed-rank、C8 有限 rank assembly 与 C10 norm 的必要接线，并同时输出实际 four gates；旧对象不重编。几何片段按本报告第 4 节签名写于 `work14/drafts/ActualWMeshGeometry.lean`，保留实际 `N/hN`，直接复用旧 `common_parameters_on_selected_cell`，没有引入额外 `N=2` 中转。片段 134 行，SHA-256 `80109c7ba08ce05d1fe01269fc8ed52aec323102166da27c6a79b524e5c090b0`，包含一个 private theorem，无定义、无新增 axiom/sorry/admit/native_decide/unsafe；尚未编译。

公开 query-range 供应者位于 `work11/geometry-sources/P5ZU1011OriginalFifteenMediumNumericGates.lean` 第 160–176 行：

```lean
U1011OriginalFifteenMediumNumericGates.exists_original15_medium_numeric_threshold
```

其在原 `c,C,kappa,kappa0` 和原 x/U 窗下返回：

```lean
let A := innerQuery x U (zeta n eta)
1 ≤ A ∧ A ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧ ...
```

前两项发生在 `∀ E m ... marks ... selectedPolicy <15` 的 native 后半部之前，因此可以直接投影，**不需要 native Mark、不需要 W policy<15**。不能错误地把 native theorem 的后半部 policy 限制应用到 query bounds。

具体接法：分别取该 native threshold 的 `Nq` 和原 W whole-box threshold 的 `Nw`，共同取 `N0 := max Nq Nw`。对同一个 `N,x,U`，两次实例化已有 theorem：native 结果给 `hA1/hAupper` 供 C10 family；W 结果给 numeric continuation，接原 prefix order/positivity、此片段及同一个 `hmesh r hr`。这是 existing theorem 的两次实例化，不重证 query range、monomials 或 gates。源 SHA-256 为 `9a085fc0a248957dff974e3c5db284506cb922bbceca0b36a3858f53ed5898ae`，其强 source/object 绑定已在 C13 记录。

在几何和 budget 取得后，numeric 接线 proof 的主体约 20–40 行是合理估计；完整公开类型中原 C10 identity 的大量 let/coefficient 表达式不计在这一 proof 行数估计里。实际编译时间仍未知。新增真实侧条件只有原 native/W supplier 已要求的 `c>0,C>0,kappa>0,kappa≤sigma/200,kappa0>0,kappa0<kappa/(4*(1+kappa))`、完整 x/U 窗与原 C10 prefix 参数条件；没有新的 caller geometry、allocator、monomial 或 numerical-gate 假设。
