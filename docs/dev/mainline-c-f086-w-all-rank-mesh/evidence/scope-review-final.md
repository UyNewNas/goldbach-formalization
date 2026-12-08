# 同一 W 行全 rank 有限汇总：独立范围与语义审查

日期：2026-12-08。结论：**PASS_AT_SOURCE_SEMANTICS_AND_SCOPE**。

本审查没有修改 Lean 候选，没有运行编译、axiom audit 或 kernel checker，也没有提交 Git。源码级结论必须与父代理针对同一源码的实际验收回执共同使用，不能独立称为编译或内核通过。

## 对象身份

- 新候选：`work9/src/ImbalancedChen/P5OriginalWAllRankMesh.lean`。
- 新候选 SHA256：`161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328`。
- 新公开声明：`ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W`。
- 唯一直接 import：`ImbalancedChen.P5OriginalWUniformRankMesh`。
- 对照的已验收 C7：`work7/src/ImbalancedChen/P5OriginalWUniformRankMesh.lean`。
- C7 SHA256：`772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2`。
- 对照声明：`ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_actual_outerSigma_uniform_rank_mesh_W`。

初读版本 SHA256 为 `aabce87f6a274b00f3baf787eaaa60bf5f4a7412ec780bbcf82129af8aee33d7`。父代理随后仅将证明体中的两个未使用局部 binder `he`、`hts` 改为 `_he`、`_hts`；本审查已对当前源码逆向恢复这两处名称并校验得到初读 SHA，确认除此之外字节没有变化。以下所有结论同样适用于上方锁定的当前源码。

## 原稿准入与新结论

同一 selected W 行的原稿有限 atom 表示需要将所有实际 retained rough integers 纳入。C7 已给出同一 mesh 下的 actual rank coverage 与逐 rank 恒等式。新候选把这两项直接接成一个全 support 恒等式，消除左侧的 rank filter；没有增加另一类系数、policy、prefix family 或新的分析前提。

原稿 `coefficient-appendix.tex` 255–257 行规定 rank/mesh/N 的顺序，279–281 行提出实际有限系数族的有限 atom 表示及总 scalar norm。此次候选只验收其中同一 W 行的全 rank 有限恒等式；total scalar norm 仍单独开放。真实后续终端为 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁`，该充分大偶数 N 上的联合 U10+U11 上界并未由此有限恒等式闭合。

## 声明与局部定义逐项比较

已机械提取新旧主声明，比较结果如下。

| 项目 | 结果 |
| --- | --- |
| `{n}`、eta/nu/epsilon、四个 positivity/budget 输入、j/hj/hp 至 `∃ mesh` 前 | 逐字一致 |
| 从 `∀ aP bP` 到全部 width/xi/padded endpoints、A、inner、deltaSmooth、fine、cell、H 的条件 | 逐字一致 |
| `∃ mesh` 在 `∀ N` 之前 | 保留 |
| rank 变量的入口 | 从 C7 的 `∀ r≤R` 固定 rank 结论变成原 `range (R+1)` 的有限求和，无新输入前提 |
| 原 rank bound | 新 local let `R := OriginalPresievedRoughRank.rankBound nu epsilon`，未重定义、放宽或另设上界 |
| 顶层新增 | 仅 1 个公开 theorem，0 个定义、0 个私有 helper |
| 禁用构造 | 未见 axiom/sorry/admit/native_decide/unsafe |

18 个与 rank 无关的 local lets，在忽略空白后与 C7 完全一致：`B, rho, zeta, ell, Z, L, cap, w, betaLevel, aR, bR, Q, G, small, rough, TP, F, Fret`。

17 个 dependent local lets 在固定 r 后与 C7 完全一致：`labels, P, out, R1, R2, R3, g1, g2, g3, gamma1, gamma2, gamma3, c, beta, rho3, atoms, Wsum`。比较时只去掉新加的 lambda-r 参数、将相应函数在 r 的调用还原为旧 local let 名称，并归一化纯括号 `(beta)`；没有改动算术或逻辑项。

特别核对：

- `labels r J` 的 J 类型是 `Fin r → Fin (mesh + 1)`，所有 occurrence labels、prime-slot boxes 和 group blocks 都使用同一 r 与同一 J。
- `c r J` 保留 `(-1 : ℝ)^r`，分母为**实际 residual labels** 的重复次数阶乘积，没有改成所有 marked occurrences 的阶乘。
- 三个实际 `actualPrimeLabelBlocksFactorial` 仍在分子；没有声称它们与 c 的乘积绝对值 ≤1。
- `beta r` 保留 Even r 时 plus、否则 minus；`rho3 r J` 仍使用同一 `beta r` 作为两个 beta 参数，beta 没有被移到 rank 求和之外。
- `gamma1/gamma2/gamma3` 各自保留原实际 smooth factor 与其原 group convolution。
- `F` 仍保留 full-modulus Squarefree；`Fret` 仍同时保留 full-modulus Squarefree 和原 `retainedRoughTest`。
- `atoms r` 是原 `outerCells`，未过滤 crossing atoms，也未添加新的 tuple-membership 条件。

## 证明消费链检查

证明首先从 C7 同一调用获得 `⟨mesh, hRank, hfixed⟩`。没有重新选择 mesh，也没有要求调用者提供 hRank。

第一合取项把 `r ∈ range (R+1)` 转成 `r≤R`，直接使用 `(hfixed ...).1`。因此逐 atom 的三系数 one-bound 完整保留，且仍只是这三个系数的界。

第二合取项中的 `term e ts d` 不依赖 rank，且字面上就是原 `outerSigma` 乘原 Squarefree test。证明过程为：

1. 通过有限求和交换，把 rank 求和移到每个固定 e、ts 的粗 support 求和之前。
2. 对实际 `rough` 取映射 `d ↦ d.primeFactors.card`，目标集合为 `range (R+1)`。
3. 映射落入该范围的证明来自 `hRank N hN d hd`，再用 `Nat.lt_succ_of_le`。没有省略零系数 carrier 或仅对非零项作未说明裁剪。
4. `Finset.sum_fiberwise_of_maps_to` 给出粗 support 按确切 rank 的不重不漏分解。
5. 对每个 `r ∈ range (R+1)` 使用 `(hfixed ...).2`，将对应原 rank-filtered 左侧替换为字面相同的原 `Wsum r J`。

因此这不是新假设下的 wrapper：已验收的 actual rank coverage 在证明中实际消除了所有 rank-filtered 左侧，并直接得到所有 retained rough d 的恒等式。

`range (R+1)` 包含 r=0 及 r=R；`d=1` 的零阶情形没有被排除。此结论不依赖 rho<zeta 的新增严格假设，C7 允许的 rho=zeta 退化情形仍保留。

## 范围与验收计数边界

该候选的 mesh 可以依赖原固定 n、eta、nu、epsilon、selected j；其结论并未变成全 selected-cell 共享一个 mesh。prefix endpoints、A、smooth 参数的量化与 C7 相同，不构成全 prefix family 的覆盖定理。所有原数学输入边界保留。

若同一源码后续 strict/audit/kernel/source-object binding 通过，可计 **1 个新增必要局部主声明**，归类为 `MINIMAL_ADAPTER / finite exact assembly`；不计为新有限数值覆盖，不重复计 C7 的旧声明。

仍保持 OPEN 的义务：固定 total absolute scalar norm、完整 prefix/policy 覆盖与其对应真实系数连接、crossing/order/rough-wall 预算、实际 SW/PP/density 输入及 h₁₀₁₁。原 F086 新闭合数为 0，S1 终端新闭合数为 0；无 full production transitive DAG 验收主张。
