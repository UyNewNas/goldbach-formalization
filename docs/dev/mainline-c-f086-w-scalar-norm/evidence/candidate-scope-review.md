# C9 同一 W atom 族总绝对 scalar norm：候选范围审查

日期：2026-12-08。主线基底：`360396d9dbad94a75fc324829b38d41ef1ca410f`。

**结论：SCOPE_PASS / SOURCE_ONLY。** 当前候选满足本轮已准入的最小原稿目标；它保留 C8 的全部旧条件和完整物理恒等式，只补充同一 atom 族的固定总绝对外部 scalar norm。此记录是独立只读数学对应与范围审查，不是编译、依赖审计、内核复核或归档恢复验收。

## 锁定的审查对象

- 新源码：`work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean`，289 行，SHA256 `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434`。
- 新公开主声明：`ImbalancedChen.P5Z.OriginalWScalarNorm.exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm`。
- C8 基准：`work9/src/ImbalancedChen/P5OriginalWAllRankMesh.lean`，源码 SHA256 `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328`。
- 原稿：`recovery7/research_scope/coefficient-appendix.tex`，尤其 193–216、255–257、279–281 行。
- 冻结锁与真实消费者：`recovery7/lock/FORMULA_LOCK_1106.md`、`recovery7/lock/FORMULA_SUPPLIER_MAP.tsv` 的 F086 / S08。其原消费者为 `ImbalancedChen.P5OriginalElevenEventualAssembly`，Git blob `d5639f38d8c3c55b4fce6138ce5a2a1671e10571`。

## 完整旧声明与新增目标的对照

通过直接字符串抽取，对照 C8 与本候选公开主声明：

| 核查对象 | 结果 | 证据与含义 |
|---|---|---|
| `n, eta, nu, epsilon` 与全部公开参数、旧假设 | PASS，字节相同 | `heta, hnu, heps, heBudget, j, hj, hp` 均未增加或删改 |
| 从 `∀ N : ℕ` 到旧 RHS `Wsum r J` 的全部文本 | PASS，字节相同 | 包含全部旧量词、端点/A 条件、36 项 let 绑定、one-bounds 与完整 all-rank identity |
| mesh 与 C 的量词顺序 | PASS | 恰为 `∃ mesh : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N ...`，均先于 N、prefix endpoints、A、smooth 参数与 H |
| 新总 norm 与旧 Wsum 的外部 scalar | PASS，除空白外完全相同 | 都是字面 `c r J * factorial(g1) * factorial(g2) * factorial(g3)` |
| rank 与 atoms | PASS | 相同的 `Finset.range (R + 1)` 及 `PresievedRoughGateMeshReserve.outerCells r rho zeta ell mesh`；没有裁剪、另选 mesh 或另造 atom 族 |
| 完整旧结论的实际复用 | PASS，源码级 | 直接调用 C8 得 `hW`，以 `hW.1` 和 `hW.2` 返回旧两项结论，只对新增总 norm 证明做两层 `Finset.sum_le_sum` |

旧公共核心 SHA256：`8b3dd7d0401721c23bdaa382fee2518774adfa9d7bad78f17c2f9a1194315cd6`。候选主声明 type 文本（不含定理名与 proof）SHA256：`3be2ec19ff2d09e004d39eba2dd50f783c945ddabcbc4c0bef2a937461e2f87e`。这些是源文本证据，不能代替 elaborated type/value 的验收。

相对首读版本 `c07df4a1979e8342d5aa9a9327b1bcafbd691727fa43a2b2905b942f16259ea3`，当前版本只补充 `SelectedRealWholeAtomGroups` 命名空间以读取原 `weight`，并调整长度及函数复合的 `simp` 展开。公开主声明全文再次比较为字节相同；5 个私有 helper 的目标与必要性不变。该命名空间另有不同参数类型的 `groups`，故最终 elaborated type/value 应继续确认实际调用的是 `OriginalWWholeAtomGroups.groups`；源码中的 `B : Box` 与 `eta : ℚ` 参数及 C8 直接复用均指向原对象。

新增预算的实际见证是

\[
C=\sum_{r\in\operatorname{range}(R+1)}
\sum_{J\in\operatorname{outerCells}(r,\rho,\zeta,\ell,\mathrm{mesh})}
(((r+4)!)^3:\mathbb R).
\]

此见证在引入 N 前定义；`R = rankBound nu epsilon`，其余参数只来自原 selected row 与 C8 已选 mesh。C 不依赖 N、A、prefix endpoints、smooth 参数或 H。非负性由有限和与自然数阶乘非负性给出。主声明只将 C 用作绝对值预算，没有把 Wsum 中实际 scalar 替换为该粗界。

## 原稿对应与 helper 必要性

原稿 193–216 行给的是带符号的 `M1*M2*M3/Mres`；该 scalar 不一般要求 ≤1。原稿 279–281 行要求 N 增长前有限 atoms 的固定总绝对 scalar norm。本候选恰好补上同一 selected W 行的这一项。`|c| ≤ 1` 只用于 `(-1)^r/Mres` 这个因子，之后仍完整乘回三个实际阶乘；没有将 gamma 的 one-bound 当作整个 scalar 的 one-bound。

候选只有 5 个显式 private theorem 与 1 个 public theorem，全部进入同一必要供应链：

| 私有声明 | 本轮必要作用 | 范围分类 |
|---|---|---|
| `W_finish_occurrence_length` | 对真实 `Fin 4 ⊕ Fin r` 两组收尾程序，证明每步只消费一个原 occurrence | ESSENTIAL_MATH |
| `W_complete_occurrence_length` | 直接对 complete/run 的四个分支归纳，overflow 使用 finish 引理；不另建 Outcome-size API | ESSENTIAL_MATH |
| `actual_W_group_lengths_le` | 原 initial 长度 2、input 长度 r+2，得每组长度 ≤r+4 | SOURCE_INSTANTIATION |
| `groupBlocks_factorial_le` | 字面 groupBlocks 与旧多项式系数整除/计数引理的最小适配 | INTEGRATE_OR_REUSE |
| `actual_W_scalar_abs_le` | 原 residual 阶乘积≥1，三组阶乘各≤(r+4)!，合成实际 scalar 界 | ESSENTIAL_MATH |

没有新增 caller `Trace`、capacity、Dwell、tuple membership、hRank、hmesh 或 scalar-bound 假设。C8 不返回 hmesh 的接口缺口由真实 allocator 的无条件长度保持解决；没有改动 C8 API，也没有重做其 all-rank 求和。

`groupBlocks_factorial_le` 复用的核心是 `List.prod_toFinset`、`Finset.sort_nodup`、`Finset.sort_toFinset`、`Nat.prod_factorial_dvd_factorial_sum`、`List.sum_toFinset_count_eq_length`。它只界定原 within-label 阶乘积，不把该积改写成整组长度阶乘的等式。

## 实际 run/finish donor 身份复核

审查最初读取的 working 源码与实际旧对象对应历史源码不同。主执行已提供历史源码后，本审查改以以下精确文件为准，并独立复算 SHA256：

- `work10/actual-donors/Part3ActualWThreeCapacityRun.lean`：`bf04ebca20b7e8769d0e1765b37ea996df4d464f7f23f92823827f88b7930469`。
- `work10/actual-donors/Part3ActualWResidualCompletion.lean`：`c788dec7025b3d5a3d45a1a9f5ff80af8423ddfa8d1978dcd53bd6d30196eca8`。

独立逐项对照确认：实际新增长度证明所展开的 `Bins`、`wp`、`putLeft`、`putMiddle`、`putRight`、`Outcome`、`run`、`finish`、`complete` 共 9 项定义，在这两套文本中逐字相同。因此原程序行为的范围判断成立。文件差异位于其他旧证明的局部名字转义和证明脚本；这些 working 文件仍不应被当作实际旧对象的完整源身份。

主执行报告对应历史 round-1602/final-receipts 有 strict/audit/kernel PASS。此子审查没有运行远程编译或独立重放那些记录；最终 source/object/toolchain 绑定由主执行的专门验收材料记录。

## 边界与状态

- 同一 selected W row，保留原 hp/wPolicy 与 selectedCells 条件；不扩展成一个 mesh 覆盖全 policy 或任意 prefix family 的新定理。
- 原 signs、beta 奇偶、smooth 权、Squarefree 与 retainedRoughTest、三个实际组阶乘、residual 阶乘、全部旧端点/A 条件保持。
- rank 0、最大 rank、空 group、空有限和继续由原范围与定义处理；没有新增排除退化情形的条件。空 residual 阶乘积与空 group 阶乘积均为 1。
- 新文件禁用词筛查未发现 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`。这仅是文本筛查，不能据此声称公理或依赖审计已通过。
- 本审查未运行 Lean、未编译、未改 proof、未推送，也没有将本候选标为 COMPILED、DEPENDENCY_AUDITED 或 SOURCE_CLOSED。

| 必填进度项 | 本审查结论 |
|---|---|
| goal ID | F086 的同一 selected W 行原稿有限 scalar norm 子义务 |
| true consumer | 同一物理 atom 的统一解析误差求和；随后仍须接原 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的实际 h₁₀₁₁ |
| blocker cut before | C8 已给完整有限 atom identity；固定总 scalar norm 未实现，且真实 SW/PP/density、wall、实际 coverage 尚未闭合 |
| blocker cut after | 当前源码候选补足有限 scalar norm；在验收前不移除该已锁定 cut。通过验收后只移除此项，其他解析与覆盖 cut 不变 |
| newly accepted necessary suppliers/ancestors | 此只读审查没有新增接受记录；候选为 1 个必要公开主声明与 5 个私有必要 helper |
| new unique numerical coverage | 0 |
| actual validation evidence | 上述完整旧核心逐字比较、scalar 身份比较、源 SHA、实际程序定义对照与源级数学审查 |
| newly closed frozen formulas | 0 |
| unresolved obligations | 新源码严格编译与 elaborated type/value、axioms、独立 kernel、实际对象绑定及归档恢复；原解析/coverage/wall 义务 |
| root closure state | F086 OPEN；S1 root OPEN；不据本子项提升根状态 |

若之后 proof 修复改变源码，须在最终归档前更新源码 SHA，并对有变化的主声明、helper 或 donor 依赖作定向复核；不重跑未变的完整 C8 证明链。
