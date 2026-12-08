# 同一 W 行总绝对 scalar norm：范围与数学准入审查

日期：2026-12-08。基底：`360396d9dbad94a75fc324829b38d41ef1ca410f`。

审查结论：**ADMISSIBLE_MINIMUM_NECESSARY_ORIGINAL_BOUND**。这不是编译或内核验收记录。本审查只读取实际源码与原稿，没有修改证明、运行编译或推送 Git。

## 原稿目标及真实消费关系

冻结 `coefficient-appendix.tex` 193–216 行保留原 within-label 阶乘，明确 marked scalar 是带符号的 `M1*M2*M3/Mres`，不一般要求其绝对值不超过 1。255–257 行要求先固定 rank 与 mesh；279–281 行要求在 N 增长前有有限 atoms 和固定总绝对 scalar norm。

已验收消费者为 `ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W`，源码 SHA256 `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328`。其全部 retained rough support 已被精确表示为原 `r ∈ range (R+1)`、`J ∈ outerCells r rho zeta ell mesh` 的有限 atom 和，其中 R 是原 `rankBound nu epsilon`。

下一必要缺口是控制这些**同一实际 atom**的外部 scalar 的总绝对值，供原有限 atom 的统一解析误差求和使用。下游仍通过同一物理系数的 SW/PP/density 与 wall/coverage 输入，连接 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁`；本轮不得据有限 norm 界宣告该解析假设或 F086 闭合。

## 准入的精确数学范围

保持 C8 的同一 selected W 行与所有原条件。令

\[
\mathcal A_r=\operatorname{outerCells}(r,\rho,\zeta,\ell,\mathrm{mesh}),\qquad
R=\operatorname{rankBound}(\nu,\epsilon).
\]

对 C8 字面相同的 `labels r J`、`out r J := groups ...`、`g1/g2/g3 r J := groupBlocks (...)`，保留

\[
s_{r,J}=\frac{(-1)^r}{M_{\rm res}(r,J)}\,M_1(r,J)M_2(r,J)M_3(r,J).
\]

允许新增的目标仅为以下同族界，并与 C8 的同一 mesh 和原全 rank 恒等式接通：

\[
\sum_{r\in\operatorname{range}(R+1)}\sum_{J\in\mathcal A_r}|s_{r,J}|\le C,
\quad
C:=\sum_{r\in\operatorname{range}(R+1)}\sum_{J\in\mathcal A_r}
      (((r+4)!)^3: \mathbb R).
\]

这里 C 在 N 之前固定：R、rho、zeta、ell、mesh 和原 outerCells 均不含 N、A 或 prefix endpoints。C 可以依赖原固定行及其固定参数；不需要另设更紧的常数。`C ≥ 0` 即足够，不另加没有消费者要求的正余量。

这个界不改变 Wsum 中实际使用的 scalar。它只给原 scalar 的辅助绝对值预算，不能把原系数替换为阶乘上界，也不能从 gamma 的 one-bound 直接推断 scalar 的 one-bound。

## 已核对的实际定义及最小推导

本轮实际读取了 `work10/old-sources/` 中的：

- `P5OriginalWWholeAtomGroups.lean`：`groups` 正是 `complete` 作用在原 initial 与 input 上；initial 总长度为 2，input 为两个原 prefix occurrences 加 `finRange r`，长度为 2+r。
- `P5OriginalWWholeAtomCoefficientRegroup.lean`：已有 `W_whole_atom_occurrence_partition`，但它显式需要 Trace。
- `P5OriginalWWholeAtomNormalized.lean`：`occurrenceLabel` 为四个 prefix 的原 Fin.val，rough labels 加 4；`groupBlocks` 正是 word 的不同标签及实际 count，未改为自由乘数。
- `Part3ActualWThreeCapacityRun.lean` 与 `Part3ActualWResidualCompletion.lean`：run 每成功一步仅向一组追加下一个 occurrence；overflow 不消费该 slot；complete 将该 slot 放入 middle 后，用 finish 消费全部余项。

最小范围内的证明路线是：

1. 为**实际 `Fin 4 ⊕ Fin r` allocator**证明必要私有长度不变量。finish 的三组总长度等于初始总长度加 xs.length；run 的 done 分支保留已消费长度，overflow 分支连同当前 slot 和未读 rest 保留总长度。只需按已有递归结构归纳、展开一次 append 长度并作自然数算术。
2. complete 由上述两项直接得到总长度保持。应用到原 initial/input 后，三组长度总和是 r+4，因此每组长度不超过 r+4。
3. 使用已有 within-label multiplicity/factorial 供应者，或其对字面 `groupBlocks` 的最小适配，证明每组实际阶乘积不超过该组长度的阶乘，进而不超过 `(r+4)!`。不得假设这一界，须在 pinned 环境中核证实际定义身份与依赖。
4. 原 residual 分母是正自然数阶乘的有限积，因此至少为 1；`|(-1)^r|=1`。所以原实际外部 scalar 的绝对值不超过 `((r+4)!)^3`。
5. 对同一 `outerCells` 与 `range (R+1)` 用两层 `Finset.sum_le_sum` 得到 C。无需额外证明 atom 数量、枚举 `(mesh+1)^r` 个候选或开发新的有限族框架。

### 同一 mesh 的接口问题

C8 的存在结论没有返回原 hmesh 预算。从 C8 得到 mesh 后，不能再无证据地把 hmesh 当作已知，进而调用 Geometry 的有条件 Trace 供应者。上述长度不变量不依赖 capacity、Trace、mesh 或解析前提，对实际 allocator 的全部分支均成立，因而可以对 C8 已给出的同一 mesh 直接使用。

这是当前消费者的真实必要实现差。它允许有限的私有实现不变量，不要求改动 C8 API、重编已验收 C8 或复制其 all-rank 求和证明。私有 helper 的数量与核验状态必须在最终报告中如实记录。

## 保持边界

- 主声明仍限原 selected W 行，mesh 先于全部 N；不推广为全 policy 或全 prefix family 共用一个 mesh。
- r=0、d=1、最大 rank、rho=zeta、空 group 和空有限和均保留；空分母积为 1，空 group 阶乘积为 1。
- 原 signs、beta parity、smooth 权、两个 squarefree/retained tests、原阶乘和所有 prefix/xi/endpoint/A 条件保持字面身份。
- 不新增 caller hRank、Dwell、tuple membership、Trace 或 scalar-bound 假设；所需长度与分母界都在证明中产生。
- 不证明更紧 scalar≤1，不新增 atom 数量界，不裁剪原 atoms，不改有限误差预算的符号或规范化。
- 原 F086、S1 终端、全生产传递 DAG 保持 OPEN；新有限数值覆盖为 0。旧 rounded-Dwell scalar 界不是此族的直接供应者。

## 成本与验收门槛

直接使用完整原 scalar 的粗但固定组合界，所需未付工作是实际 allocator 的少量长度归纳、groupBlocks 到已有 multiplicity 的定义适配及同族求和。重构 C8 以额外返回 hmesh、重新证明 all-rank 汇总、开发更紧 scalar 理论或额外 atom 计数都增加当前不必要成本。

验收要求：锁定实际新源码；定向严格编译；主声明及必要 helper 的公理/真实 type/value 依赖核对；被消费新声明的独立 kernel 检查；与实际 donor 源码和对象绑定；实际 `.olean/.ilean` 归档和恢复。未验收只能记候选。不得把旧供应者复用计为本轮新证明，也不得因当前固定总 norm 通过而删除 wall、全 coverage 或真实解析输入义务。
