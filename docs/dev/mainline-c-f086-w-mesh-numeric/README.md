# F086：同一原 W mesh 的物理恒等式、scalar norm 与四项严格数值条件

日期：2026-12-08。续跑基线：`bcaa1a5ba47b3404c6241705fed29de0fcbc2d0d`。仓库 `UyNewNas/goldbach-formalization`，原分支 `codex/mainline-c-f072-20261201`。默认阶段仍为 S1，b=3/4；冻结稿公式、原参数、符号和解析输入边界不变。

**本轮新模块首次严格编译、完整新声明审计与独立 Lean 内核核验全部通过。** 新的公开结论在 N 增长前选择一个实际 mesh，并在该同一个 witness 上同时给出原几何预算、C10 原系数族的完整 all-rank 恒等式与总 absolute scalar norm，以及原 whole-atom 三因子端点的四项严格 `NumericGates`。原 query 的合法范围也一起返回。

这是一次必要的信息接线：**新增必要适配祖先闭合 1；新增原冻结公式闭合 0、h1011 / S1 终端闭合 0、有限数值覆盖 0。** 已验收旧模块重编译 0。已证明的 mesh existence、原三项 monomials、beta attachment、query range、四项严格 gates 和 scalar bound 均复用，不计作新数学成果。

机器可读状态见 [checkpoint.json](checkpoint.json)。精确源码见 [P5OriginalWMeshNumericGates.lean](../../source-only/20261208-f086-w-mesh-numeric/src/ImbalancedChen/P5OriginalWMeshNumericGates.lean)。下文 strict/audit/kernel 的结果来自实际回执；来源绑定、归档和恢复状态按第 7 节的独立结果判定。

## 1. 本轮实际解除的缺口

旧 C7 已证明存在一个 mesh，使所有允许 ranks 都满足原 rough-width budget。该 witness 随后用于 C8 all-rank assembly 与 C10 scalar norm，但旧公开返回类型没有保留这份 budget。原 geometry proof 又只公开 alphabet disjointness、小素数分离和 allocator Trace，未输出 proof 内已经导出的 rough endpoint 非负、反单调、晚于 prefix 及 cube 条件。

原数值消费者 `OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold` 恰好需要上述实际几何条件。因此，仅有旧 C10 的公开 existential 或 C13 的有限 dyadic 身份，尚不能直接实例化该 supplier。

本轮从原 C7 budget supplier 选择一次 mesh，在这个 witness 上调用原 C6 fixed-rank identity、原 retained-rank bound 和 C10 scalar bound，保留原 all-rank family 的完整结论；同时提取原 geometry proof 的必要 endpoint 信息，接到已经验收的 whole-W numeric supplier。不存在第二次独立选 mesh 后把两个 witness 当成相同的问题。

模块：`ImbalancedChen.P5OriginalWMeshNumericGates`。

公开声明：

```lean
ImbalancedChen.P5Z.OriginalWMeshNumericGates.
  exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates
```

公开结果的结构是：

```text
∃ mesh,
  原所有允许 ranks 的几何预算
  ∧ 原窗口下的统一 N0、合法 inner query、实际 whole-atom 四 gates
  ∧ ∃ C_atom ≥ 0, ∀ N 和原合法参数,
      原 atomwise 一界 ∧ 原 signed all-rank 恒等式 ∧ 总 |scalar| ≤ C_atom
```

mesh 和 `C_atom` 均固定于 N 之前。C10 family 的原公式、系数、group allocator、smoothWeight、rank sign 和 factorials 完整保留；本轮只把实际选择出的预算和几何信息留在可消费的结论中。

## 2. 四项严格条件及同一原端点

记 `B := gridBox n j`，`z_cut := cutoffExponent wPolicy B eta`。对同一个 mesh、任一允许 rank r 和原实际 outer cell J，取：

```lean
v i := logPrimeMeshPoint (nu * epsilon ^ 2) z_cut mesh ((J i).val + 1)
A := U1011OriginalFifteenMediumNumericGates.innerQuery x U
       (U1011OriginalFifteenMediumNumericGates.zeta n eta)
abc := OriginalWWholeAtomMediumGates.betaEndpointFactors
         N B eta bP v A (nu * epsilon)
```

`abc=(Q1,Q2,Q3)` 是同一原 whole-W allocator `groups N B eta bP v A` 的端点，其中第三个端点吸收完整的 `N^(nu*epsilon)` beta 因子。新结论给出 `1≤Q1`、`1≤Q2`、`1≤Q3`，并直接使用原 `NumericGates` 定义，令 `s := sigma n eta`：

\[
\begin{aligned}
Q_1 &< Ux^{-s},\\
U^2Q_2Q_3^2 &< x^{1-8s},\\
N^{7/32}UQ_1Q_2^5Q_3^2 &< x^{2-15s},\\
U^{23/16}Q_1Q_2^{73/16}Q_3^{39/16} &< x^{2-15s}.
\end{aligned}
\]

四项都是原来的严格不等式。没有重新证明 monomial bounds、换成新的 endpoint 包络、把严格不等式改成非严格，或加入自由的 numeric-gate 假设。

这里 `zeta n eta` 是原 numeric query 的参数，`sigma n eta=zeta n eta/2000`；它与 rough mesh 的 cutoff exponent `z_cut` 分别按原定义使用。Beta 指数始终是 **`nu*epsilon`**。物理恒等式中另一个局部 `ell := physicalResidual wPolicy B eta` 仍只用于 rough domain 与 retained test，未被错当成 beta 指数。

## 3. 原 x/U 窗、query 与统一 threshold

公开 numeric 部分保持原 supplier 的参数条件：

\[
c>0,\quad C>0,\quad
0<\kappa\le \frac{\sigma(n,\eta)}{200},\quad
0<\kappa_0<\frac{\kappa}{4(1+\kappa)}.
\]

它在 N 之前给出一个 `N0≥2`，并对所有 `N≥N0` 和完整原窗口：

\[
cN^{1-\kappa_0}\le x\le CN,
\qquad
x^{2\zeta(n,\eta)}\le U\le
x^{1/3+\zeta(n,\eta)/2}
\]

返回 `1<x`、`C⁻¹*x≤N≤x^(1+kappa)`，以及同一 query

\[
A=U x^{-\zeta(n,\eta)},\qquad 1\le A\le N^{1/3}.
\]

完整尺度仍是原应用中的 `x=UV`，residue 始终为 N；本轮没有把 N 或任一单因子当成完整卷积尺度。定理保留原 x/U 窗，未新增 V 的自由替代条件。

证明分别取得原 whole-W threshold `Nw` 和原 native numeric threshold `Nq`，取 **`N0 := max Nw Nq`**。native theorem 的前两项 query bounds 在其后续 Mark/policy 条件之前，直接投影即可；不要求 W policy 满足 ordinary `<15` 条件。whole-W supplier 则直接供给所需四 gates。两个已存在证明的实例化不计作新的 query 或 numeric 数学。

其余输入仍是原 C10 prefix 参数：`aP≤bP`、相邻 prefix separation、xi width reserve、prefix lower 与 padded upper bounds。`bP2≥0`、`bP1≤bP0`、`bP3≤bP2` 直接从这些原输入导出；rough endpoint 几何由实际 `J∈outerCells` witness 推出。没有新增调用方 `hv0/hvanti/hcubes/hmesh` 来代替应当提供的证明。

## 4. 原物理恒等式与局部几何保持

原 signed all-rank 恒等式继续保留完整 `outerSigma` 求和与原 `Wsum`：

- actual small Rosser 支撑与按 rank parity 选择的 plus/minus beta；
- 原 rough support 的全部 rank fibres，使用已验收的 `selected_W_row_retained_rank_le`；
- 原三个 group convolution 与 `smoothWeight`；
- 外部 `(-1)^r`、重复 label factorial 分母和三组 factorial 分子；
- `Squarefree` 与完整 `retainedRoughTest N cap w Z L H`；
- 原 `outerCells`，包括 crossing cells；
- rank zero、空组及退化 mesh。

唯一新写的私有 helper 为 `actual_W_outer_mesh_numeric_geometry`。它提取旧 geometry proof 中实际存在的四项事实：

```lean
(∀ i, 0 ≤ v i) ∧ Antitone v ∧ (∀ i, v i ≤ bP 2) ∧
  (∀ i, Even i.val → cube v i <
    physicalResidual + ((r : ℝ) + 2) * meshStep)
```

proof 复用原 common parameters、mesh monotonicity、真实 outer-cell witness 与 half-open cell 边界。随后同一 `hmesh r hr` 支付原 `roughWidth`。原 allocator、monomials 与 four-gate 证明都没有复制。

| 现成供应者 | 本轮实际用途 |
| --- | --- |
| C7 `exists_selected_W_row_uniform_mesh_budget` | 一次选择原 N 前固定 mesh，并保留 budget |
| C7 `selected_W_row_retained_rank_le` | 原 retained support 的有限 rank 覆盖 |
| C6 `actual_outerSigma_fixed_rank_mesh_W` | 同一个 budget mesh 的固定 rank 原身份与一界 |
| 原 `Finset.sum_fiberwise_of_maps_to` | 保留 C8 原有限 rank-fibre 汇总 |
| C10 private `actual_W_scalar_abs_le` | 同一 mesh 上的原 finite atom scalar norm |
| 原 geometry primitives 与 accepted proof 内的推导 | 提取实际 outer-cell endpoint 条件 |
| 原 W whole-box threshold | 同一 groups/beta endpoints 的四项严格 gates |
| 原 native numeric threshold | 同一 innerQuery 的 `1≤A≤N^(1/3)` |

该必要适配不改变旧公开 API，也未重新编译旧 accepted 模块。已存在的强原定理仍供 S1/S2 共同复用。

## 5. 与 C13 dyadic 结果的关系

本轮的 four gates 作用于原 **whole-atom endpoints** `betaEndpointFactors`。本轮 proof **没有直接调用 C13 的 `actual_W_atom_dyadic_reassembly`**，也没有调用 `UniqueHalfOpenDyadicFactors.numeric_downward` 把数值条件传给实际活跃块。

C13 的精确 signed dyadic carrier 重组保持已验收状态；本轮为其后续实际 numeric 应用补上原端点的共同 mesh 条件。下一步若需要 dyadic lengths 的四 gates，应在 C13 的同一实际 blocks 上使用已验收 `active_length_le` 和 `numeric_downward`，并真实证明各块的适用条件。不能把显示 indices membership 自动当成 piece 非零。

本轮也没有证明 dyadic chart 数的对数误差支付，未把随 N 变化的 chart bank 总 scalar norm 误写成 N 前固定常数。C10 固定的是原 rank/atom 的 scalar norm；两者应继续分别处理。

## 6. 首轮实际编译、审计与独立内核

任务 ID：`071a7dc9814147fab5bb4e3d6d5d39b9`。本轮实际新模块源码候选只有 **1** 轮，首轮全部通过。

| 验收项 | 实际结果 |
| --- | --- |
| 严格编译，`-DwarningAsError=true` | **PASS**，exit 0，32.705379 秒；日志为空 |
| 新声明 type/value 直接边与公理审计 | **PASS**，exit 0，7.108786 秒 |
| 实际 import resolution | **PASS**，exit 0，0.032940 秒 |
| 独立 `leanchecker --verbose` | **PASS**，exit 0，30.539209 秒 |
| 新审计声明 | **6**：public 1、private 1、Lean 自动生成 internal proof 4 |
| 新声明直接边 | **1178**；指上述 6 个声明的直接边，并非完整 production DAG |
| 新定义 | 0 |
| 已验收旧模块重编译 | **0** |
| 原依赖 namespace entries | 链接复用 2135 项；不计作本轮重新编译 |

自动生成的四个内部 proof 均归于私有 geometry helper，已纳入审计。全部六个声明只使用既有基础公理 `propext`、`Classical.choice`、`Quot.sound` 或其子集。没有新增 axiom、sorry、admit、native_decide 或 unsafe。

工具链保持 Lean `v4.33.0-rc1`，Lean commit `62eed1db4d67327ec8120be05f1a1b0847d74561`，Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，原 Goldbach dependency `09b97db5764ade1246bfb77206baa1b124760958`。这些局部定向验收不等于整个生产根的 clean build。

| 对象 | SHA-256 |
| --- | --- |
| 新模块 `.lean` | `244a9bef2c3b0d52afc4e4171b55e97c9be89e08041f2351ea3eaa0cfa9cea25` |
| 新模块 `.olean` | `858e0a18558cc7b4f0adb57b6a09b2fadc7a06dbdfb491e5faeacf63f3868723` |
| 新模块 `.ilean` | `dd30aa560f146e176425f051450b49c72bb7d8dda9f66e345a08b291ce206d89` |
| strict log | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| audit log | `e62e9a897592f783db078eed18ea2bc7d2fb2e713a30781875aeff1b2fb8d86c` |
| resolution log | `3c0c02a340c6fb1e9140d315dc18c4b28192d58e49215ab0e5d9d84acbd6855d` |
| independent kernel log | `db1d043670d9a249f85997b4e2a25360eff8eb286f9c3a990d4bcdb2f917c311` |

## 7. 来源绑定、归档与恢复的独立状态

以下状态均由本轮实际绑定、归档、隔离恢复、下载及保存回执确认：

| 项目 | 实际回执值 |
| --- | --- |
| 有限 source/object 强绑定数 | `29` |
| named runtime 对象数 | `32` |
| runtime-only / provenance 限制 | `ActualSmallRosser、SmallRoughAttachment、Part3DistributionTargets 三项仍为 runtime-only；历史 compile-source provenance 未认证，当前同名源码未反向绑定旧对象。` |
| 绑定报告状态 | `PASS_WITH_EXPLICIT_SOURCE_PROVENANCE_LIMITS` |
| source-binding manifest SHA-256 | `d4cf7c35f224d5410a81c6a87c82b29432fb28e859b82edba707ce43c1a16d51` |
| runtime manifest SHA-256 | `84b8c1cd549926f1c1dc9537f72cc9e01d2c278a6dad214ac234eda70c8ee768` |
| 增量包文件名 | `f086-w-mesh-numeric-20261208.zip` |
| 增量包 bytes / manifest 条目数 | `509435` / `51` |
| Archive SHA-256 | `4b06a273c33663f357a151f5a7969de5a81796ccc404d2ffbb2bef7f54d03d6d` |
| Archive manifest SHA-256 | `eb11194e89c31ca6c1a53a434f28c8b884323f8d77aa7557b81d177d1f96c711` |
| 备份/inspect/隔离恢复/verify | `PASS，4/4；完整恢复流程共7门，均 exit 0` |
| 恢复后实际 import resolution | `PASS，32个 named module 对象 SHA 全部匹配；新对象1，旧对象31按链接复用` |
| 恢复后 audit / independent kernel | `PASS，audit 26.290765秒 / kernel 29.750767秒；两个日志与首次验收逐字一致` |
| 下载后的完整大小/哈希核对 | `PASS，全部51条大小/SHA及安全路径通过，源码/驱动与本地锁定输入一致` |
| 保存状态 | `已保存，保存后完整文件 SHA-256 未变` |

有限 named source/object binding、实际运行对象解析、新声明直接边及独立 kernel 均按各自证据范围计入，不能据此宣称完整 production transitive DAG 的历史源码全部认证。原 runtime-only 项若尚缺历史 compile-source provenance，应在上表和检查点明确列出，不能用当前同名源码反向认证旧对象。

本轮归档按增量包记录：包含本轮实际新对象、精确源码、驱动和证据；依赖原 pinned 环境及已记录 donors。只有在实际恢复并验证通过后才填写对应 PASS，不把初次内核通过自动当成归档已可恢复。

Release 仍未发布。本轮没有新增 Release probe、登录或上传动作；归档保存与 Git 提交分别记录，不混称为 GitHub Release。Git 身份由本文所在的实际提交历史及检查点关联回执确定。

## 8. 原稿依据与终端进度

冻结稿来源为 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/coefficient-appendix.tex`。第 300 行保持完整尺度和 residue；第 303 行规定 separate one-bounded/coprime 原系数及外部 marked scalars；第 304 行要求原四项严格 size tests；第 306 行另保留局部对数精度、charts、prime powers、squarefree collision 和 product=N 的独立支付。

本轮属于 `MINIMAL_ADAPTER / INTEGRATE_OR_REUSE`：原必要数学已有供应者，新的编译对象只修补同一 witness 与实际几何信息未公开传递的问题。原 query、monomial、四 gates 或 scalar bound 不因再次实例化重复计数。

| 项目 | 本轮状态 |
| --- | --- |
| 原 C10 all-rank signed identity、一界、N 前固定 scalar norm | 原对象与表达式保持，在共同 budget mesh 上复用 |
| 同一 mesh 的实际几何预算、whole-atom 四 gates 与合法 query 接线 | **本轮关闭 1 个必要适配祖先，首轮 strict/audit/kernel PASS** |
| C13 原 signed dyadic carrier 重组 | 保留已有验收；本轮 proof 未直接消费 |
| C13 实际活跃 dyadic blocks 的 four-gate 实例化 | 本轮未验收 |
| 完整 `MediumAtom` / `MediumAdmissible` 及其余实际输入 | OPEN；局部 numeric 条件不能代替其全部前提 |
| 同族 auxiliary SW、signed Medium / PP、density | OPEN |
| chart 数与局部对数误差、selector/wall/collision 支付 | OPEN |
| F086、h1011、S1 终端 | OPEN；新增根闭合 0 |
| 新增必要有限数值覆盖 | 0 |

真实依赖路径为：原 F086/h1011 消费链 → 同一原 W physical family 的分布许可 → whole-atom 四项严格数值输入 → 本轮共同 witness 接线。该必要前提现在已由实际 supplier 提供；其余真实解析义务没有隐藏为新假设。

下一必要动作应优先复用 C13 实际块表示与本轮原端点结果，核对活跃块所需的既有下降定理及同系数适用性。完整 analytic 结论的剩余成本仍未知，不能由本轮局部编译时长推算 F086 的完成时间。
