# C14 同一 mesh 预算输出：复用与最小改动审阅

日期：2026-12-08。主执行已核实基线为 `bcaa1a5ba47b3404c6241705fed29de0fcbc2d0d`，分支 `codex/mainline-c-f072-20261201`。本报告只读本地精确源码、已有编译 audit 与直接依赖边；没有 Lean 修改、编译任务、联网或 Git 写入。本报告自身不增加闭合数。

## 1. 结论

现有 C7/C8/C10 的公开 existential 结论确实丢失了所选 mesh 的预算。不能从当前 C10 的类型投影恢复它，也不能把两次独立 existential 选择的 witness 当成同一个。

**一个新增的原范围加强 theorem 足以重新接通这项信息；没有数学理由必须修改 C7、C8、C10 三个旧对象。** 它可以直接选择 C7 已验收的预算 witness，把该 witness 传给 C6 的公开固定 mesh 恒等式，再复用原 rank coverage、Mathlib 有限纤维求和和 C10 已编译 scalar bound。所有原参数、系数和集合保持不变。

代价是再次写入必要的有限 rank 汇总和 norm 汇总接线。不能把这部分称作新 rank、allocator 或 factorial 数学；也不应建立与旧链平行的三层新 API。单个加强 theorem（必要时仅一个私有局部 helper）是可比较的局部适配方案。

此方案比“原地共享提取并更新 3 个模块”少改旧对象，但真实编译/验收耗时尚未知。维护上原地共享证明较整齐；本轮剩余成本上单个新增对象保留所有旧源/对象绑定。主执行应在 admission 中记录该权衡。

## 2. 类型缺口与禁止的推断

`OriginalWUniformRankMesh.exists_selected_W_row_uniform_mesh_budget` 已证明：

```lean
∃ mesh : ℕ, ∀ r : ℕ,
  r ≤ OriginalPresievedRoughRank.rankBound nu epsilon →
  ((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon ^ 2)
    (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ≤
      (delta wPolicy (gridBox n j) eta : ℝ)
```

C7 的 `exists_actual_outerSigma_uniform_rank_mesh_W` 在源码第 240 行取得该 witness，并将 `hmesh r hr` 传给 C6，但只输出 retained-rank coverage 与 W identity。C8 在第 104 行取得 C7 witness，输出 all-rank W identity；C10 在第 262 行取得 C8 witness，输出该 identity 及总 scalar norm。后二者均未输出预算。

不允许：

- 先 `obtain ⟨mesh, C, ...⟩` 自旧 C10，再从预算存在性得到另一个 mesh，直接声称原 witness 也有预算。
- 将 `hmesh` 新增为调用者假设后声称实际存在性缺口已闭合。
- 把旧 C10 的任意 `Classical.choose` witness 与新加强 theorem 的 witness 宣称相等。
- 根据旧 theorem proof 的文字构造说明而在 Lean 逻辑类型中省略必要 witness 连接。

可以：新 theorem 构造一个同时满足 **原 C10 完整性质和预算** 的共同 witness。这是原存在声明的加强实例，所有 actual family 的式子仍为相同原定义；它不声称旧 existential 的 witness 唯一。

## 3. 最小目标类型的精确编辑规范

输入参数、前提及最终 `∀ N ...` 完整 body 逐字继承：

`work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean` 中
`exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm`
的当前已验收 header（第 190–260 行）。

仅把它的 existential 前缀：

```lean
∃ mesh : ℕ, ∃ C : ℝ, 0 ≤ C ∧
```

替换为：

```lean
∃ mesh : ℕ,
  (∀ r : ℕ, r ≤ OriginalPresievedRoughRank.rankBound nu epsilon →
    ((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon ^ 2)
      (cutoffExponent wPolicy (gridBox n j) eta : ℝ) mesh ≤
        (delta wPolicy (gridBox n j) eta : ℝ)) ∧
  ∃ C : ℝ, 0 ≤ C ∧
```

除此之外原 header 不改：`N` 之前选 mesh 与 `C`，原 prefix 条件、原 `A` 窗、smooth 参数、`Squarefree` 与 `retainedRoughTest`、三 gamma 系数、beta parity、rank set、outerCells、外部 signed scalar 与三个 factorial 均完整保留。可用中性名称 `exists_actual_outerSigma_all_rank_mesh_W_with_budget_and_scalar_norm`，但命名不是验收结论。

这是对精确 Lean 类型的机械编辑规范；并未引入 `C10Body` 等新定义或泛型包装。

## 4. 既有供应者与可直接复用的 proof/value 常量

| 供应者 | 实际用途 | 是否需要重证 |
| --- | --- | --- |
| `OriginalWUniformRankMesh.exists_selected_W_row_uniform_mesh_budget` | 在 N 前选共同 mesh 和所有允许 ranks 的原预算 | 否 |
| `OriginalWUniformRankMesh.selected_W_row_retained_rank_le` | 覆盖完整 retained rough support 到原 `Finset.range (R + 1)` | 否 |
| `OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W` | 对明确传入的 mesh、rank、原实际参数给出 unit bounds 与 signed W 恒等式 | 否 |
| `Finset.sum_fiberwise_of_maps_to` | 使用同一 rough 支撑、`d.primeFactors.card` 与上述 rank bound，去掉 rank filter | 否 |
| C10 私有 `actual_W_scalar_abs_le` | 对任意实际 `N, B, eta, u, v, A, labels` 提供原 scalar 的 `((r+4)!)^3` bound | 否 |
| `Finset.sum_nonneg`, `Finset.sum_le_sum` | 取同 C10 常数 C，逐 atom 汇总既有 bound | 否 |

C10 私有常量的精确内核名字已从已接受 audit/edge 文件核实：

```lean
_private.ImbalancedChen.P5OriginalWScalarNorm.0.
  ImbalancedChen.P5Z.OriginalWScalarNorm.actual_W_scalar_abs_le
```

实际代码须把以上断行合为一个完整标识符。它的 current proof/value 确实是 C10 主 theorem 的依赖。它的类型不要求 mesh budget，因此能用于从旧 C7 预算供应者选出的同一 mesh。本报告未再次测试在新模块中的 elaboration；C13 已有显式复用旧私有编译常量的工程模式。实现若遇名称解析问题，只应检查精确导入和常量名，不能重证 allocator 长度和 factorial bound。

## 5. 建议 proof 结构与不可避免的接线

1. 直接 `obtain ⟨mesh, hmesh⟩ := exists_selected_W_row_uniform_mesh_budget ...`。
2. 定义完全同 C10 的 `R`、`atoms` 与
   `C := ∑ r ∈ range (R+1), ∑ J ∈ atoms r, (((r+4).factorial : ℕ) : ℝ)^3`。
3. 输出 `mesh, hmesh, C`；`C ≥ 0` 复用原 `Finset.sum_nonneg` proof。
4. 引入 C10 原 `N`、prefix、`A`、smooth、`H` 参数。
5. 对每个原允许 rank，以 `mesh` 和 `hmesh r hr` 调用公开 C6 theorem，得到该 same-mesh 的 fixed-rank identity/unit bounds。
6. unit bounds 从这份 fixed-rank 结果直接投影；完整 signed identity 用 C8 现有的有限 `sum_comm` / `sum_fiberwise_of_maps_to` 接线，rank side condition直接调用 C7 `selected_W_row_retained_rank_le`。
7. 总 scalar norm 用原 `C` 与 C10 私有 scalar bound 做两层 `Finset.sum_le_sum`。

原 C8 all-rank theorem 的公开类型量化了自己的存在 witness，不能直接用于步骤 6 的指定 mesh；所以若旧对象完全不改，这段约 30 行纤维求和接线无法仅凭 `exact` C8 消除。它复用了原 Mathlib 求和 theorem，不新增有限代数 theorem。norm 汇总约 15–20 行，与 C10 原 proof 完全相同的推导。精确新增代码行数、声明数、直接 edges 和 compiler-generated auxiliaries 必须以真实候选/验收为准，不能按这里的估计计数。

## 6. 候选路线成本比较

| 路线 | 数学状态 | 修改 / 重验对象 | 结论 |
| --- | --- | --- | --- |
| 从旧 C10 直接投影 | 类型没有预算，逻辑上不足 | 无 | 不可行 |
| 独立再选 mesh，然后换 witness | 无 family identity transfer | 无 | 不可行 |
| 新增 caller `hmesh` 假设 | 未提供实际存在性 | 新 conditional wrapper | 不算所需闭合 |
| 单个新加强 theorem | 全部困难数学已有；必要 finite/norm 接线 | 1 新 proof module；旧 C6/C7/C8/C10 对象原样复用 | 当前最局部可执行候选 |
| 修改 C7→C8→C10，加强并把旧 theorem 留作投影 | 可共用原 proof，数学清晰 | 至少 3 既有对象改变；所有实际受影响 import/source/object 绑定必须查明，不能假定旧 C11/C12/C13 已验收对象仍匹配新 donor | 值得后续统一维护时比较；本轮没有证据显示总成本更低 |
| 同时修改 geometry | 另一个真实接口缺口，但不是预算存在性的必要前提 | 至少再 1 对象及依赖 | 不应为本 theorem 顺带扩大本轮目标；如选择 geometry 则独立 admission |

旧 source/object 绑定保持不变是单个新增方案的可核实工程收益；不是断言其编译时间全局最优。当前没有新的实测运行时，因此一律记未知。源代码体积更小本身也不是决定依据。

按照 `reuse-first-cost-calibration.md`，此项应记 `MINIMAL_ADAPTER / INTEGRATE_OR_REUSE`，不计新的 rank、mesh existence、allocator、factorial 或 numeric theorem 数学。单个新 theorem 保留原共同 supplier，不能平行创建三层 S1 链。如果主执行决定原地共享提取，则旧 APIs 应保留为加强 theorem 的投影，且认证变更的真实闭包。

## 7. 实际消费者与仍未提供的输入

该预算的直接几何消费者：

```lean
ImbalancedChen.P5Z.OriginalWWholeAtomGeometry.actual_W_halfopen_atom_preconditions
```

其 `(mesh : ℕ)`、`J ∈ outerCells ... mesh`、`hmesh` 必须是同一值。原 C6 fixed-rank identity 已实际消费该几何 theorem；上述补丁只是把 C10 family 所用预算继续公开出来，供同族的后续几何/数值实例化使用。

最终四项 size tests 的既有供应者仍为：

```lean
ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold
```

其 `v := fun i => logPrimeMeshPoint (nu * epsilon^2) cutoff mesh ((J i).val+1)` 所需非负性、Antitone、prefix upper comparison、cube bound，仍被 geometry 旧 proof 内部隐藏。单独输出预算 **不自动输出这四组几何条件**，也不闭合实际 `MediumAdmissible`。正确应用保持 `A := innerQuery x U (zeta n eta)`，beta 指数为 `nu * epsilon`；C10 的局部 `ell := physicalResidual ...` 不能被误作 beta 指数。

接下来若继续向数值条件前进，必须复用原 geometry 的已存在推导并保持相同 mesh witness；本报告没有允许重证 monomial、四项 `NumericGates` 或改变完整 `x = U V` 和 residue `N`。

## 8. 停止规则与验收界限

- 主执行若采纳加强目标，先冻结 exact type diff，确认原 C10 其余 header/lets/scalar 完整一致；编译只针对新适配对象，旧 suppliers 按原 receipts 复用。
- 最多 3 个有区别的 bounded candidates；相同失败 2 次应先核对具体类型/导入问题。若 private helper 无法复用，先诊断准确原因，不转入重证旧数学。
- 验收需原 pinned toolchain、strict compile、完整新声明及私有/generated closure 的 type/value audit、标准公理审计、独立 kernel、source/object binding、archive restore 验证；实际条目由主执行统一执行。
- 可计的增量至多为 **同一个已识别必要信息祖先的接通**；预算本身旧已证，所有原 formula/root 新闭合数为 0，有限数值覆盖为 0。
- full Medium、same-family SW/PP/density、signed error、log chart cost、selector/collision、wall/crossing、其他 prefix/policy、h1011 和 S1 root 均不因本项通过。

## 9. 本地源与 audit 身份

| 本地路径 | SHA-256 |
| --- | --- |
| `work7/src/ImbalancedChen/P5OriginalWUniformRankMesh.lean` | `772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2` |
| `work9/src/ImbalancedChen/P5OriginalWAllRankMesh.lean` | `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328` |
| `work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean` | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| `work10/downloaded/objects/round/direct-dependency-edges.json` | `79d83ed9312e9e0e501e7e6810254b40a9fc6f00ec9781cd2b8b9fc8ab1c5523` |
| `work8/c6/downloaded/objects/round/src/ImbalancedChen/P5OriginalWPhysicalAtomFamilyW.lean` | `6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a` |

旧 C13 `work13/mesh-reuse-review.md` 的“沿原 proof 共享提取”仍是维护候选，但它未比较上述单模块补充结果。本报告补充该成本选项，不撤销其对旧公开类型缺失预算与 geometry facts 的判断。

## 10. 经主执行授权形成的最小候选（尚未编译）

主执行采纳先从预算 mesh 一次构造完整 C10 family 的方案，并授权只写新增草稿：

`work14/drafts/P5OriginalWBudgetMesh.lean`

候选共有 174 行、9546 bytes；SHA-256 为
`20cacf018920ffc72c675c815da71e8010c0e7973094120ca71fa999441367a0`。
源码有 1 个 public theorem，0 个 private theorem，0 个新定义；compiler-generated 辅助声明数尚未审计。

候选采用已在 C13 中使用的 `open private ... from ...` 语法直接复用 C10 标量界。`have hfixed` 是 theorem proof 中的局部 proof，不新增公开 fixed-mesh API。原 C10 header 机械抽取后，仅改名称和新增同 mesh budget conjunct；将这两项逆替换后，已由本地字节比较确认与原 header 完全一致。

没有修改任何已接受模块，没有运行 compiler 或 kernel。实际验收和后续可能的 geometry/numeric 实例由主执行统一调度；本段仅记录候选身份，不能作为编译通过或祖先闭合证据。
