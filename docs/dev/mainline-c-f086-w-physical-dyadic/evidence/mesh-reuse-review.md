# C13：同一 C10 mesh 的几何信息接口，只读成本审阅

日期：2026-12-08。主执行已核实基线 `2cf074f26dafbb756cf4fdfc6c3110afc9ccaf01`，分支 `codex/mainline-c-f072-20261201`。

**本轮决定：保持该接口缺口为 OPEN，不改 mesh 构造或已验收 C7/C8/C10 源码。** 主执行已选择另一项更局部的必要工作：核验既有 half-open dyadic 源码，并将原 Wsum 精确重组到三个 `factorCarrier` 块。当前报告只核对后续数值应用必须保留的信息和可能成本，不为 C13 新增证明范围。

本报告只读本地已取回的精确源码及历史验收引用；没有编译、远端任务、Git 写入或 Lean 修改。下面关于 theorem 类型和 proof 的结论属于源码审阅，不新增内核验收信用。

## 1. 真实数值消费者及不可省略的几何输入

原供应者为：

```lean
ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold
```

它已经处理原 whole-W groups、small-beta attachment、局部尺度转换和四项严格 `NumericGates`。C13 不应重证这些 monomial / numeric 工作。该 theorem 对同一实际 rough upper endpoints `v` 仍要求：

```lean
(∀ i, 0 ≤ v i)
Antitone v
(∀ i, v i ≤ u 2)
roughWidth ≤ (delta wPolicy (gridBox n j) eta : ℝ)
(∀ i, Even i.val → cube v i <
  (physicalResidual wPolicy (gridBox n j) eta : ℝ) + roughWidth)
```

实际应用仍取 `u := bP`、`v i := logPrimeMeshPoint (nu * epsilon^2) z mesh ((J i).val + 1)`、`A := innerQuery x U (zeta n eta)`、beta 指数 `nu * epsilon`。此外还有原固定小参数、`N` 阈值、完整 `x` 尺度窗、`U` 窗、prefix lower/padded upper 和 ordering 条件；局部 mesh 信息不能替代这些前提。

冻结稿 `coefficient-appendix.tex` 第 304 行的 “Four strict size tests” 指向三项 monomial、medium capacity、small-prime attachment 和 local rescaling。第 300 行保持完整尺度 `x=UV` 与 residue `N`。此缺口关系到后续真实 `MediumAdmissible` 的四项严格 size tests，不等于整个 Medium 或 signed PP 的解析结论。

## 2. C7 → C8 → C10 的 witness 信息确实未输出

`OriginalWUniformRankMesh.exists_selected_W_row_uniform_mesh_budget` 在第 106–157 行已经证明：

```lean
∃ mesh : ℕ, ∀ r : ℕ,
  r ≤ OriginalPresievedRoughRank.rankBound nu epsilon →
  ((r : ℝ) + 2) * logPrimeMeshStep (nu * epsilon^2) z mesh ≤ delta
```

mesh 在 `N` 前选定，对所有原允许 ranks 共同适用，包含退化 mesh。这里的预算存在性不需要重新证明。

随后 C7 `exists_actual_outerSigma_uniform_rank_mesh_W` 第 240–249 行取得 `⟨mesh,hmesh⟩`，把 `hmesh r hr` 交给已验收 C6：

```lean
OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W
```

但 C7 的公开结论仅返回 retained rank coverage 与 fixed-rank identity/unit bounds；`hmesh` 没有出现在结论中。C8 `exists_actual_outerSigma_all_rank_mesh_W` 第 104–147 行从 C7 获取该 witness，完成有限 rank-fibre 汇总，也没有输出 mesh budget。C10 `exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm` 第 262–286 行从 C8 获取同一 witness，加上固定于 `N` 前的 scalar norm 常数，也没有输出预算。

因此只从 C10 的公开存在类型，无法投影出该 witness 的 `hmesh`。另一次独立调用 budget-existence theorem 得到的 mesh，不能无证明地视作 C10 existential 的同一个 witness。这是逻辑信息未公开的问题，不是原 mesh 构造失效。

## 3. Geometry 的公开类型还丢失了另一些中间事实

已验收 geometry 源码：

```lean
OriginalWWholeAtomGeometry.actual_W_halfopen_atom_preconditions
```

参数已经明确包含当前 mesh 的 `hmesh` 和 `J ∈ outerCells`。其 proof 中：

| 已导出事实 | 本地源码位置 | 原推导 |
| --- | --- | --- |
| `hv0` | 159–162 | mesh lower endpoint 与非负 `nu * epsilon^2` |
| `hvanti` | 169–177 | outer-cell 的真实 rough-region witness、严格顺序和半开 mesh |
| `hcubes` | 184–208 | 原 rough-region cube 条件加精确 `((r:ℝ)+2)*step` 支付 |
| `hlate` | 215–216 | rough ceiling、xi reserve 与 prefix interval |

最后第 217–220 行将它们交给原 `actual_W_whole_atom_monomials`，只取结果 `.1`。公开结论仅输出 alphabet disjointness、小素数分离以及原 allocator `Trace`。所以恢复 C10 的 `hmesh` 后，仍不能直接从现有 geometry 返回类型投影出这几个 rough-endpoint 条件。

本地有界搜索覆盖上述 C6/C7/C8/C10 源码、geometry accepted/current 副本、`work11/geometry-sources` 和 `work11/reuse-sources`。未找到已经公开这组同 mesh 实际几何事实的另一 API。该结论限于检查的源码集合，不声称仓库其他分支或历史 archive 全部没有此类结果。

## 4. 后续修补的最少可维护方向与成本比较

| 路线 | 结论 / 成本 |
| --- | --- |
| 直接从 C10 公开结论 `exact` / 投影 | 类型中缺少预算，无法完成；不是编译器问题。 |
| 末端再调用一次 mesh-existence | 只得到另一个 witness；不能自动满足 “同一 C10 family” 要求。 |
| 给调用者新增 `hmesh` 或 rough geometry 假设 | 把实际必须提供的前提转给调用者，不闭合原必要义务；拒绝作为完成方案。 |
| 直接在新文件复制 C6→C8→C10 推导 | 可重新构造共同 witness，但会重复已接受的 finite-rank assembly/norm 接线；应先比较原 proof 的共享提取。 |
| 沿原 proof 共享提取并保留旧 API | 在 C7 选 mesh 处保留 budget，将其经 C8/C10 输出；原公开 theorem 可作为加强结果的投影。geometry 同样只提取其现有证明中的 endpoint facts，不重证 monomials/gates。此路线有明确消费者，但要处理多个既有输出点及来源绑定/必要重验。 |

最后一条是源码上可见的维护方案，不是已完成补丁，也未证明它在所有可能实现中成本全局最小。按现有逐层证明布局，要处理 C7 的 witness 选择、C8 的 rank 汇总、C10 的 scalar norm 输出和 geometry 的 endpoint 输出这四处；不得只改末端名称而声称信息已经接通。可先抽出固定 mesh 的共享 proof，或增加加强结论后使旧声明成为投影，具体取决于下一轮实际消费者和对象绑定成本。

当前所有严格数值证明均可复用；必要新工作属于信息传递/来源迁移，而非新 analytic theorem。尚无该修补的实际编译时长，成本标为未知。C13 当前选择的 dyadic 实际有限重组不需要这组预算，因此没有理由在同一轮顺带改动该链。

## 5. 边界与终端增量

- C7 mesh existence、C8 rank sum 和 C10 scalar norm 的旧数学与验收全部保留。
- 本报告新增必要祖先闭合 **0**，原 F086 / h1011 / S1 root 闭合 **0**，有限数值覆盖 **0**。
- 同 C10 mesh 的数值几何信息仍 **OPEN**。本轮 dyadic coefficient 重组不自动关闭它。
- 后续真正需要同族四项 size tests 时，应复用原 geometric construction 与原 four-gate theorem，支付必要的信息传递成本；继续保留同一 residue、beta 指数和 `A=innerQuery` 实例。
- 不以该接口修补扩展到 full Medium、SW、signed PP、selector collision、wall budget 或其他 prefix/policy 家族。

## 6. 本地读取的精确源码身份

| 模块 / 路径 | SHA-256 |
| --- | --- |
| `work7/src/ImbalancedChen/P5OriginalWUniformRankMesh.lean` | `772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2` |
| `work9/src/ImbalancedChen/P5OriginalWAllRankMesh.lean` | `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328` |
| `work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean` | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| `work8/c6/downloaded/objects/round/evidence/geometry-donor/P5OriginalWWholeAtomGeometry.accepted.lean` | `eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb` |
| `work8/c6/downloaded/objects/round/src/ImbalancedChen/P5OriginalWPhysicalAtomFamilyW.lean` | `6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a` |
| `work11/runtime-sources/P5OriginalWWholeAtomMediumGates.lean` | `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2` |
