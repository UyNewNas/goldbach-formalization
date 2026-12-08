# C15 独立范围与成本准入审阅

## 结论与验收级别

**准入已选目标：把 C14 同一原 W mesh 的 whole-atom 四项严格 gates 实例化到 C13 已验收的完整实际 dyadic bank。** 新模块为 `P5OriginalWDyadicNumericGates`，公开声明为 `exists_actual_outerSigma_all_rank_mesh_W_with_dyadic_numeric_gates`。本轮只填补这一个真实数值适用性缺口，不另增系数、支撑、互素或 MediumAtom 目标。具体候选尚未提交本审阅，因此本文件是源码级准入，不是新证明、编译或内核验收。

没有理由把“非零活动块”作为新增前提。C14 已给每个 whole endpoint `1 ≤ Q`，而 C13 定义 `indices Q = range (log2 (floor Q) + 1)`，所以每个原库成员的 dyadic lower length 已经不超过 Q。可直接覆盖原完整 finite bank，包括零系数块；无需先改库、加 active filter、挑系数非零 witness 或删零块。

分类：`MINIMAL_ADAPTER / INTEGRATE_OR_REUSE`。预计新增原冻结公式闭合 0，h1011/S1 根闭合 0，必要有限数值覆盖 0；只有真实原族适用性完成且通过验收时，才可登记一个必要适配祖先。各因子长度界、四个 gates、piece 支撑和 coprime 字段不得拆分重计。

审阅基线：`UyNewNas/goldbach-formalization`，分支 `codex/mainline-c-f072-20261201`，C14 HEAD `3ef1bcc85c9b992a0b1f55ec996582b036de7100`。本审阅只读取本地材料并写此报告，没有修改证明、调用编译环境、联网或操作 Git。

## 1. 真实终端与必要 consumer

默认阶段仍为 S1：对充分大的偶数 N，原 b=3/4 计数严格为正。冻结数学来源保持 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/coefficient-appendix.tex`。本次必要位置是同一 W 物理族的 dyadic 分解及 Medium 适用性表：完整尺度和 residue、分离的一有界三模数系数、四项严格尺寸条件；其后的相位/谱输入与各独立求和误差仍另外需要证明。

当前已存终端 consumer 为 `ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers`，其 `h₁₀₁₁` 精确要求：

```lean
∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
  currentChenUpsilon10 N + currentChenUpsilon11 N (E N) ≤
    (b₁₀₁₁ + 2 * δ) * singularNormalization N
```

本次的近端真实消费者是 `ImbalancedChen.Part3.MediumAdmissible` 中 Q1/Q2/Q3 的正性、四项严格尺寸条件和三组 gamma 的 norm/coprime 字段，以及 `MediumAtom.signedError` 的三重 `factorCarrier` 求和。`RestrictedMediumObligation` 还要求同族 `UniformAuxiliarySW`，并输出统一常数先于变化 atom 的 `RestrictedMediumTarget`。这些定义只是未闭合义务，不能因 import 或字段相符而当作解析定理。

可核对的必要链为：C13 原带符号 carrier 恒等式及其原系数 → 同一 mesh 上实际 dyadic block 的尺寸/系数许可 → 完整实际 Medium 适用性和保留误差的真实 discrepancy 身份 → 同族 SW、signed Medium/PP 与必要误差支付 → 原 h1011 → 已存十一项组合与 S1 根。C15 只处理此链的第二步；后四步没有由数值接线自动闭合。

## 2. 已支付成本与精确复用

| 已验收供应者 | 已有范围 | 本次合法复用 | 不应重做 |
| --- | --- | --- | --- |
| `OriginalWMeshNumericGates.exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates` | 同一个原 mesh、C10 完整 all-rank identity/scalar norm、合法原 x/U/query 窗、三个 whole endpoints ≥1、四项严格 gates | 直接选其同一 witness，原样沿用阈值与参数顺序 | 再证 mesh、query、monomial 或 whole gates；独立再选 mesh 后混用 |
| `OriginalWPhysicalDyadic.actual_W_atom_dyadic_reassembly` | 原 gamma1/gamma2/rho3、原 scalar 和 Fret 保留在 signed identity 内；恰好原三重 indices 与 Part3 carriers | 实例化到该 mesh 与 beta 指数 `nu*epsilon`，保留整个原 bank | 新建 dyadic 分解、筛空块或重排符号/标记 multiplicity |
| `UniqueHalfOpenDyadicFactors.numeric_downward` | 非负 U、非负三个新长度且逐个不超过 whole endpoints，则四 gates 严格下降保持 | 用实际库的三组 membership 长度界调用一次 | 新证四个 monomial 单调性或再造泛型 gates 包装 |
| `length_one_le`、`piece_support`、`piece_unit`、`piece_coprime` | 已有原 piece 上正性、闭 carrier 支撑、one-bound/coprime 传递 | 必要实际字段直接实例化 | 同义支撑/范数/互素理论 |
| C11 `actual_W_atom_coefficient_support` | 同一实际 gamma1/gamma2/rho3 非零支撑 ≤ whole endpoints | 若实际支撑字段需要，原样投影 | 重证 allocator 或 small-beta 支撑 |
| C12 `actual_W_atom_coefficient_coprime_target` | 同一实际三系数非零时对 N 互素 | `piece_coprime` 原样传递 | 一般 coprime 新框架 |
| C14 保留的原 C10/C6 系数 unit bounds | 原 atom 三系数一有界 | `piece_unit` 原样传递；实际 consumer 需要时做 ℝ→ℂ norm 等式 | 把已证明 one-bound 改为新 caller 假设 |

C14 README 的“实际活跃块”是下一步描述，不是冻结数学新增活动性条件。它正确警告 membership 不能自动推出 piece 非零；本报告使用另一条合法且更省事的蕴含：`1 ≤ Q` 和 membership 直接推出 dyadic length ≤ Q，不声称 membership 蕴含任何系数非零。

## 3. 最小缺口：所有原 bank 成员的长度界

原定义为：

```lean
length k = ((2 ^ k : ℕ) : ℝ)
indices Q = Finset.range (Nat.log2 (Nat.floor Q) + 1)
```

对 `hQ : 1 ≤ Q`、`hk : k ∈ indices Q`，源码级证明路线是：

1. `Finset.mem_range.mp hk` 与自然数算术给 `k ≤ Nat.log2 (Nat.floor Q)`。
2. `Nat.le_floor hQ` 给 `1 ≤ Nat.floor Q`，所以 `Nat.floor Q ≠ 0`。
3. 使用旧 `active_index_bound` 已经使用的 **同一个 Mathlib API** `Nat.le_log2`，由 `(Nat.le_log2 hfloor_ne).mp ...` 得 `2 ^ k ≤ Nat.floor Q`。
4. 自然数到实数的保序 cast 加 `Nat.floor_le (by linarith [hQ])` 得 `length k ≤ Q`。

这段是必要本地适配的候选，尚未经本审阅编译。宜为私有 helper，或直接放在实际消费点；不应单独包装为新“dyadic 理论”成果。`length_one_le k` 已供应 `0 ≤ length k`。C14 返回 `1 < x` 及原 `x^(2*zeta) ≤ U`，由实幂正性直接得到 `0 ≤ U`，无需新 caller 前提。于是可直接消费既有 `numeric_downward`。

长度变量必须取 `length k`，不是 `2 * length k`。`Part3.factorCarrier Q` 是闭 `[Q,2Q]`；C13 的 piece 用 `log2` 实施半开归属，且上端点归零保证唯一性。四项 gates 约束的是该 carrier 的长度参数 Q。不能因为 carrier 上端点为 2Q 就把四 gates 的长度再扩大一倍，也不能改为不完整 bank 后声称数学范围更小。

## 4. 本轮目标边界与候选审核标准

父代理选定的具体方案为：机械保留 C14 的整个公开类型，只在原 `NumericGates` 结论之后增加 `∧` 和以下全部成员结论。在 **C14 原输入与同一 mesh、同一 N0/原 x-U 窗、原 selected W row/prefix/outer cell** 下，设 `abc` 为原 `betaEndpointFactors ... (nu*epsilon)`，返回对全部

```lean
k1 ∈ indices abc.1
k2 ∈ indices abc.2.1
k3 ∈ indices abc.2.2
```

的 `NumericGates N x U (length k1) (length k2) (length k3) (sigma n eta)`。这个 bank 通过原 `indices`、`length` 和 `betaEndpointFactors` 精确同一性对应 C13 实际 identity 中的同一 gamma1、gamma2、rho3 bank。C15 公开结论不新返回 C13 的 dyadic identity，也不应宣称 proof/value 直接调用了 C13 reassembly；它直接消费的是 C14 公共声明和已验收 `numeric_downward`。C13 的身份式保留其历史验收。

证明只需一个私有 membership-length helper；public 取原 C14 的同一 mesh/阈值/family，三个长度上界实例化后一次调用 `numeric_downward`，其余结论原样返回。审查删除新增 conjunct 后 public type 是否与 C14 完全相同，以及 proof 是否无遗漏保留原 all-rank/scalar 部分。

原 smoothWeight、allocator、small Rosser beta、rho3、scalar、Fret 和三个 carrier 必须保持不变。C14 的 beta 指数为 `nu*epsilon`；物理恒等式局部 `physicalResidual` 不能误替换该指数。阈值须位于变化 N/x/U/atom 之前，mesh 仍为原共享 witness，不能每块重选。

`length_one_le` 仅在本轮 proof 内供给非负条件；piece 的支撑、三系数 one-bound/coprime 和 ℝ→ℂ norm 转换属于已有证据或后续实际数据接线，本轮不另返回新字段。将来若处理 ℝ 系数转 ℂ，必须落实原实际系数及 `‖(r : ℂ)‖ = |r|`；仅构造任意 alpha/beta 的 MediumAtom 壳不算真实适用性。

**不准入本轮的扩张**：完整 Medium/PP/SW/spectral/density 证明、新一般族抽象框架、完整 MediumAdmissible 伪闭合、源外定理形式化、额外行/策略/全域网格/精度覆盖、G 项工程、改原误差或 signed 结构、为了复用而重编译未变的旧对象。不是绝对禁止将来必要工作；本轮需先完成已定位的实际接口缺口，再按下一真实 blocker 准入。

## 5. Medium 字段匹配与仍然开放的义务

`NumericGates` 的前三式直接对应 `MediumAdmissible`，第四式仅有有理常数写法差异：

```text
1 + 2*(7/32) = 23/16
5 - 2*(7/32) = 73/16
2 + 2*(7/32) = 39/16
```

实际匹配还须固定 `d.scale = x`、`d.residue.natAbs = N`。这是将来真实 MediumAtom 构造的身份条件，不能在 C15 中用任意未实例化假设隐藏。尺度应是完整乘积 `U*V`，不是 N、单一模数因子或单个 carrier 上端点。

当前仍缺实际 alpha/beta 与区间的构造及完整 Fret-to-discrepancy 关系、V 下界和 complete-scale 阈值、rough alpha 条件、beta divisor 界、同族 auxiliary SW、signed Medium/PP/density、log chart 开销和原独立 selector/wall/collision 等误差支付。它们不由三系数 one-bound/coprime 加四 gates 推出。C14 给出的 residue-scale 窗也不能替代整个 MediumAdmissible。

`Part3DistributionTargets` 在 C14 仍是 runtime-only donor；本地同名源码仅用于检查当前 API 与 consumer 含义。不得把此次阅读或 SHA 记录倒推为旧对象的历史 compile-source 认证。

## 6. 路线总剩余成本比较

| 路线 | 新数学/适配 | 工程及验证成本 | 净收益和判断 |
| --- | --- | --- | --- |
| 原下一步字面采用 `active_length_le` | 需为每实际 block 引入/管理非零 piece witness，证明筛选或零块处理与完整 identity 相容 | 更复杂活动性传播；若改 bank 还需新有限和身份；具体时长未知 | 可行但本轮无必要，不优先 |
| 原完整 bank membership 直接 ≤ whole endpoint | 一段 floor/log2/cast 本地适配，之后复用 numeric_downward；原 C13/C14 直接实例化 | 一个必要变化模块及实际 consumer 审计；缓存恢复若需按原归档复用；时长未知 | 推荐；去掉不必要 activity 工作，保持原 bank，S1/S2 共用 |
| 新建一般 dyadic gates/Medium wrapper | 再参数化已存在泛型定理，caller 仍供应 gates/支撑/系数前提 | 新公开 API、更多 import/对象/审计，真实缺口未必减少 | 无可解释净收益，拒绝 |
| 直接完成整个真实 MediumAdmissible/analytic family | alpha/beta、rough/divisor/scale 等实际构造与多个解析缺口 | 目前无小成本闭合证据，真实剩余数学和时长未知 | 超出当前最小缺口，不能默认纳入 |

本轮没有新的唯一有限证书 ID，不需要数值网格或批量样块筛查。该问题是纯源码适用性适配。按 0.1.9 bulk policy，发现重复模块/旧对象全量重验时应立即取消批量路线，先核已支付证据。不要用旧单块编译时间伪造 C15 或完整 F086 的总工时估计。

## 7. 有界验收和停止规则

1. 具体候选出来后，先检查其完整 public type 和实际 proof/value 调用：同一 C14 witness、原 C13 bank/系数、原量词及 strict gates。若只新增泛型 helper 而没有真实 consumer，退回一次适配设计，不排编译。
2. 首个有界验证只需新变化模块及一个真实消费声明。保持原 pinned toolchain、accepted old objects；旧模块源码/依赖未变时不机械重编译。
3. 依据项目现有门槛分别记录 strict compile、新声明 axiom/dependency 审计、独立 kernel、source/object 绑定与归档恢复证据；本报告不代替任何一层。
4. 若 exact API 名称或 floor/cast 出错，先据实际错误修最小调用；连续两个同类失败应查具体 API，最多三个有实质差异的候选。不要因局部类型问题展开新泛型 log2 或实幂理论。
5. 若必须增加自由 `hNumeric`、`hGeometry`、nonzero-activity、任意 MediumAtom 或新 caller 支撑假设才能完成所谓实际结果，停止并重核旧供应者适用性；这些假设不能替代本轮待交付内容。
6. 若达到原实际 bank 四 gates 的验收，即结束本轮该适配；不继续加系数字段或 MediumAtom 壳。后续先定位真正剩余的实际 analytic/discrepancy blocker，避免继续积累容易的同义包装。
7. 本轮最多登记一个必要适配祖先；F086、h1011、S1 根继续 OPEN。保持两轮无真实必要祖先或终端进展时的方向审计，但不把 C14 已关闭的真正共同 witness 缺口错误计为零进展。

## 8. 本地证据指纹

以下 SHA-256 仅确认本审阅读取的文件；已验收身份以 C14 checkpoint 和历史编译回执的各自证据层级为准。

| 本地文件 | SHA-256 |
| --- | --- |
| `stage14/docs/dev/mainline-c-f086-w-mesh-numeric/README.md` | `dc22fe8bbba1253879758b30c922ae1503d15c3e6e980544579c2d83e6c4d8ad` |
| `stage14/docs/dev/mainline-c-f086-w-mesh-numeric/checkpoint.json` | `7803ff7733607c2b17a3d6a1407aef4ad6a1613052cb21d965f7781800acbdbb` |
| `work14/src/ImbalancedChen/P5OriginalWMeshNumericGates.lean` | `244a9bef2c3b0d52afc4e4171b55e97c9be89e08041f2351ea3eaa0cfa9cea25` |
| `work13/src/ImbalancedChen/P5OriginalWPhysicalDyadic.lean` | `29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19` |
| `work13/supplier/src/ImbalancedChen/P5UniqueHalfOpenDyadicFactors.lean` | `d28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312` |
| `work11/reuse-sources/Part3DistributionTargets.lean` | `a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc` |
| `recovery7/repo/ImbalancedChen/P5OriginalElevenEventualAssembly.lean` | `fe9f3612342efd20a130513ea43343bb72818a54b4a53493546d562126aa63dd` |
| `recovery7/research_scope/coefficient-appendix.tex` | `267af54481f344e806d4cb3ad602aa7f32020b930845e2aa152b7daaa2f9a440` |

政策来源为本地 `goldbach-lean-accelerator/0.1.9/references/` 下的 `reuse-first-cost-calibration.md`、`terminal-closure-and-defensive-proof-control.md`、`bulk-task-necessity-and-optimization.md`。本报告依照它们只准入尚未支付、真实 consumer 所必需的适配，并保持用户“不要擅自扩大证明范围”的边界。
