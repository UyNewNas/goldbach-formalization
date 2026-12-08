# C13 准入：同一原 W atom 的必要 dyadic 消费

日期：2026-12-08。仓库 `UyNewNas/goldbach-formalization`，分支 `codex/mainline-c-f072-20261201`。父任务已核实当前基线 `2cf074f26dafbb756cf4fdfc6c3110afc9ccaf01`，即 C12 实际三系数对原目标 N 的互素性验收提交。

本报告为只读源级范围审计，只新写本文件。没有修改 Lean、编译、运行远端任务、改变 Git 或推送。这里的准入意见不构成新证明或新核验结果。

## 1. 决策

**优先选择 A：复用并按实际证据验收现有 `P5UniqueHalfOpenDyadicFactors`，然后只完成同一原 Wsum 的实际 dyadic 分块消费。** 建议准入标签为 `VERIFICATION_ONLY + MINIMAL_ACTUAL_SOURCE_INSTANTIATION`。

准入的实质目标是：原 `gamma1/gamma2/rho3` 和原有符号 scalar、原 product test 所给出的三重有限和，精确改写为有限 dyadic chart bank 上、每项落入实际 `Part3.factorCarrier` 的三重和。不得仅把 C11/C12 代入现成 `reconstruct`、`piece_coprime` 后另包三个等价结论，并把这种重复包装计作新的必要祖先。

**B 的同一 mesh 几何信息传递缺口是真实的，但本轮不同时推进。** 它不是当前 A 的前提，直接做 B 将触及已验收 C7/C8/C10 存在量词的信息输出及旧几何证明的中间事实输出，剩余迁移、重验范围更大。这个判断基于当前源码形状；并非宣称 B 永久不需要，也不是完整路线耗时的定量排名。

如果父任务已找到完全匹配 A 的历史已验收对象和实际 Wsum 消费定理，则应直接复用，取消重复新声明；如果只有 dyadic 源码，则先核实对象、receipt 与实际解析路径，再决定是否需要缺证据核验。源码头的 `SOURCE ONLY` 注释既不能证明目前没有对象，也不能证明存在已验收对象。

## 2. 冻结原稿与真实消费链

原稿固定为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/coefficient-appendix.tex`。本地精确副本为 `recovery7/research_scope/coefficient-appendix.tex`。

| 原稿行 | 原义务 | 对本轮的约束 |
| --- | --- | --- |
| 252–257 | 固定 policy、因子条件、strict reserves 后选择共同 beta，再选一份 rank-uniform endpoint mesh | 本轮不得独立重选另一个 mesh 来冒充 C10 的同一族 |
| 272–278 | 小素数只附着第三组；原三单项式和 reserves 导出 dyadic Q1/Q2/Q3 的四项 strict size tests | 保持第三组 beta 和四 gates；不能擅自把 endpoint 乘 2 后当作同一已证条件 |
| 279–281 | N 增长前固定有限 atoms 和总 absolute scalar norm，再形成实际有限系数族的三因子表示 | 继续消费 C10，不把随 N 的 dyadic charts 误写成 N 前固定个数 |
| 300 | 完整卷积尺度 x = U V，moving residue 为 N | 本轮不把单个 modulus product 或某个 rough residual 当作完整尺度 |
| 303 | 三个 normalized group convolutions 分离、一界，保持 residue-coprimality；marked multiplicities 保持外部 scalar | 使用同一实际三系数、原 factorial 和原 scalar；C12 的 target 是同一个 N |
| 304 | 全四项 strict size tests | 原 whole-W NumericGates 直接复用；本轮不补写其旧证明 |
| 306 | fixed atom scalars、Fourier norms、logarithmically many charts 由更高局部 logarithmic accuracy 支付；prime powers/collisions/N-exact 单独计数 | 有限 dyadic 恒等式不等于该渐近成本已支付，更不等于 selector 或 collision 已处理 |

直接 Lean 消费位置是 `ImbalancedChen.Part3.MediumAtom.signedError`：该原定义明确在三个 `factorCarrier d.Qi` 上求和，系数为原三重乘积，最后乘同一 `d.discrepancy (q1*q2*q3)`。`factorCarrier Q` 定义为 `Finset.Icc (Nat.ceil Q) (Nat.floor (2*Q))`，其注释明确要求边界不重计并包含 Q = 1 时的单位因子。

`ImbalancedChen.Part3.MediumAdmissible` 的后三项要求每一原 piece 在相应 carrier 上一界、非零则与 residue 的 natAbs 互素；这两种性质可以分别直接复用 C10 和 C12。C11 的 `1 ≤ q ∧ q ≤ abc_i` 为有限 chart index 和原 coefficient 在 0 处消失提供真实依据。单有一个从 1 到 abc_i 的上支撑区间并不满足 `factorCarrier` 的 dyadic 表示义务。

最终路径仍为同族 medium / signed PP 许可，进而到 `ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的真实 `h1011`：每个 δ > 0 下，在充分大偶数 N 上有 `U10 N + U11 N (E N) ≤ (b1011 + 2*δ) * singularNormalization N`。本轮有限表示不证明该估计。

## 3. A 的精确最小目标

固定 C10 同一个 mesh、rank r、atom J。原 `gamma1/gamma2/rho3`、原 `R1/R2/smallRoughModuli`、原符号和全部 factorial scalar 均保持原表达式。令 `abc := betaEndpointFactors ...`，使用既存的

```lean
UniqueHalfOpenDyadicFactors.length
UniqueHalfOpenDyadicFactors.piece
UniqueHalfOpenDyadicFactors.indices
```

目标是原 Wsum 与以下表达式之间的**精确有限和恒等式**：在原三个 `indices abc_i` 上求和，每个 chart 内在 `factorCarrier (length ki)` 上求原 piece 三重乘积，再乘原外部 scalar 及原 `Fret (a*b*q3)`。这里的 Fret 仍为 C10 的 Squarefree / retainedRoughTest 对象；将它当成任意局部函数可简化有限恒等式的表述，但最终必须逐字实例化回原 Fret，不得因此宣称 selector 已移除或已成为完整 `MediumAtom.discrepancy`。

该目标至少实质完成三点：

1. 原三个系数的非零点唯一归入 `Nat.log2 q` chart，含 q = 1，且 q = 0 的项由 C11 支撑真实消失。
2. 将原有限 carrier 上的 Wsum 精确转换到 dyadic `factorCarrier` 上。若需要从 group-image carrier 移到新的 carrier，必须从原实际 tuple fibre / off-carrier vanishing 推出，不得把这项作为新 caller 假设。
3. 原 scalar、三个 coefficient、Fret 和 product 顺序保持；不用三角不等式代替精确 signed 重构，不丢项、不重计上边界。

原代码已经提供 `reconstruct`、`piece_support`、`piece_nonzero`、`upper_boundary_zero`，这些事实直接消费即可。为实际求和转换确有必要且没有已有供应者时，允许最小 private 辅助；不创建新的通用 dyadic 系统或替代 coefficient model。

`piece_unit`、`piece_coprime`、`length_one_le` 可直接传递 C10/C12 的已验收性质；不能把这些直接实例化的旧数学各计为新的原公式闭合。`active_length_le` 与 `numeric_downward` 保持已有严格 gates 的下端长度方向；如果本轮不实际使用四 gates，不为“以后可能用”额外建立接口。

**量词和 beta 身份：** 应可对 C10 所选的现有 mesh 使用；不新增 hmesh、Trace、disjointness、Nodup、Squarefree 或 analytic admissibility 的 caller 假设来替代真实供应者。应用 C11/C12 时 beta 指数 `ell := nu * epsilon`；C10 的同名局部 `ell := physicalResidual ...` 是不同对象。

## 4. A / B 剩余成本比较

| 候选 | 已支付证明 | 仍缺的最小工作 | 范围与成本判断 |
| --- | --- | --- | --- |
| A：原实际 dyadic carrier 消费 | C10 norm/physical identity；C11 正整数端点支撑；C12 residue-coprime；现成 dyadic 源码 | 先查历史对象/receipt；必要时对原 dyadic 模块做缺证据核验；完成 literal Wsum 到实际 dyadic carrier 的精确实例化 | 可独立于 mesh-budget 信息缺口完成；新数学限于必要有限求和和实际载体同一性，估计最多涉及 dyadic 既有模块和一个 actual consumer 模块，实际 compile 成本未知 |
| B：同 C10 witness 的 geometry/gates 接线 | C7 uniform mesh 证明；C6 atom geometry；旧 whole-W four gates；C8/C10 原存在族 | 原公开 type 未输出 hmesh；旧 geometry public type 未输出 hv0/hvanti/hlate/hcubes，必须沿同一构造传递后再实际调用 strict gates | 真实必要但涉及多个已验收接口的信息组织；不能从 C10 existential 直接取证，不应与 A 同轮展开 |
| 重做 generic dyadic 或四单项式/gates | 已有原源码/已验收原四 gates | 无新的必要缺口 | `DEFENSIVE_DUPLICATE`，拒绝 |
| 新增假设 MediumAdmissible / hmesh / uniform estimate 后给条件 wrapper | 缺口被推给 caller | 没有解除实际前提 | 不作为主线推进验收 |
| 全部解析根、chart asymptotics、wall/selector 或完整生产重编译 | 当前 A 不要求这些同时完成 | 剩余总成本未知 | 超过本轮最小任务；维持 OPEN，不以此阻塞独立 A |

比较只基于已读实际源码及 C12 checkpoint；没有捏造耗时、断言全部仓库不存在复用证明，或把同名源码视为历史编译输入。

## 5. B 为何不能“顺手”补上

`exists_selected_W_row_uniform_mesh_budget` 的公开结论确实给 `∃ mesh, ∀ r ≤ rankBound, ((r:ℝ)+2)*logPrimeMeshStep ... mesh ≤ delta`。但是 `exists_actual_outerSigma_uniform_rank_mesh_W` 只在内部使用这份证明，C8 和 C10 的公开存在结论没有输出 hmesh。

因此对 C10 已取出的某个 mesh，不能再次独立调用 budget existence 后把两个 witness 当作相等。也不能把 hmesh 添加成新的外部调用者假设然后声称已满足原同族几何。

同理，旧 `actual_W_halfopen_atom_preconditions` 内部的 rough geometry 中间结论不因其 proof 中曾出现，就能从其公开 Trace/disjointness 结论反推。如果未来推进 B，应保存原 API，比较在原共用证明体中最小传递必要信息的成本，并且只重验真的改动闭包。当前 A 的有限 coefficient 分块完全不需先支付 B。

## 6. 验收与停止条件

- 以父任务已核实的当前分支、实际解析对象、固定 Lean/Mathlib 和历史 receipts 为准。现成 dyadic 若可接受复用，不机械重编译；如果缺足够对象证据，单独标 `VERIFICATION_ONLY`。
- 新实际实例必须 strict compile、全新增声明 type/value 边与公理审计、独立 kernel、source/object 绑定，以及既有增量归档恢复流程；不把父模块导入或有限 named bindings 说成完整 production DAG 闭合。
- 对已编译的实际表达式核对 C10 原 scalar、15 个 coefficient lets、beta parity、G 和 Fret 身份。边界 q = 1、上端属于下一半开 chart、零点与空 group 必须由 theorem 覆盖。
- 同一根失败两次或出现需要新增非原假设时，先重新检查源与真实 carrier 证明，不能继续生成更宽的 wrapper；三条实质候选上限照旧。
- 有限 chart bank 的 exact card 不等于已付 logarithmic error；原四 gates、完整 MediumAdmissible、uniform SW、signed estimate、wall/collision 和 h1011 均各自记录。

## 7. 终端增量口径

当前仅准入审核：**新增原公式闭合 0，新增 S1 root 闭合 0，新增已核验必要祖先 0，新增有限数值覆盖 0。** 父任务若完成并验收上述精确实际 carrier 重构，可记录关闭一个必要有限表示缺口；不要将已有 generic dyadic 定理的核验数量或 wrapper 数量当成多个新数学成果。

`S1 / F086 → 同一原 W atom 的实际 dyadic carrier 表示 → MediumAtom.signedError / MediumAdmissible 的同族消费 → 原 h1011`。

Before：实际 dyadic carrier 表示未接线；same-mesh geometry 信息、完整 admissibility、chart cost、真实 signed analytic、wall/selector/collision 均未闭合。After（本审核）：证明状态未改变，仅确定最小准入；A 验收后也只移除第一项，其余保持原边界。Root closed：no。下一必需动作：先核对现成 dyadic 实际对象与历史 receipt，再实施一个精确 actual Wsum 消费。

## 8. 本地读取身份

| 文件 | SHA-256 |
| --- | --- |
| `recovery7/research_scope/coefficient-appendix.tex` | `267af54481f344e806d4cb3ad602aa7f32020b930845e2aa152b7daaa2f9a440` |
| `work11/reuse-sources/P5UniqueHalfOpenDyadicFactors.lean` | `e9cd584e309c1f9e7c1fc44e33a2c1387bf266b11d7402d77049dfb94a1a5fd0` |
| `work11/reuse-sources/Part3DistributionTargets.lean` | `a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc` |
| `work11/runtime-sources/P5OriginalWWholeAtomMediumGates.lean` | `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2` |
| `work10/src/ImbalancedChen/P5OriginalWScalarNorm.lean` | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| `work7/src/ImbalancedChen/P5OriginalWUniformRankMesh.lean` | `772a5fbc4e7b150e775f9c76776f4b831991fa6e14c8d0e2ccccf8736a0b8cd2` |
| `work9/src/ImbalancedChen/P5OriginalWAllRankMesh.lean` | `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328` |
| `stage12/docs/dev/mainline-c-f086-w-physical-coprime/checkpoint.json` | `96009a850cf12c6ac4165cb14fdb4edd11cc39dc4e5ec5d6d6fdeb45a234671c` |

已按本轮要求读取复用优先和 terminal-first 政策、C12 actual-consumer/numeric-reuse reviews、C12 checkpoint、原稿及相应 Lean 源码。没有重查 Release、网络、登录或新外部数学输入。
