# 主线 A · S1 严格预算与实际保留积分

本轮闭合 **一个独立的 S1 严格标量预算 F036-S1**，并完成真实十五项保留积分比较的编译、内核及固定源码对应检查。其同一物理系数密度消费者也通过编译和内核，但旧依赖的完整当前源码对应尚未闭合。F103-S1 复用同一余量，不重复计数。真实保留增益的数值下界、实际密度 K1 接线和最终计数结论仍开放；**新增闭合原冻结公式为 0，新增有限数值行为 0**。

实跑证据保存于 `validation-full.json.gz`、`declaration-dag.json.gz`、`source-binding.json.gz` 与 `job-summary.json`；摘要分别为 `validation-summary.json` 和 `source-binding-summary.json`。源码、对象、日志和依赖图均记录精确哈希。结论区分编译通过、固定源码对应及完整手稿公式闭合。

## 阶段与来源

当前默认目标是对所有充分大的偶数 N，证明原计数 `RealDb (3/4) N > 0`，并得到 `N = p + r*q`，其中 p、q 为素数，r 为 1 或素数，且 `r ≤ q^(3/4)`。原计数、奇异级数归一化、平方与单位处理以及外部输入边界保持原定义。

| 来源 | 固定版本 |
|---|---|
| 冻结稿 | `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` |
| 本轮源码审查起点 | `UyNewNas/goldbach-formalization@27200a8c91185b37c9de7bf6c8aed46030ab920d` |
| G19 先行证据归档／本轮源基线 | `99ce63914c95eed5e6713c0d19049bcbeb4b84bf`；该提交只追加证据 |
| Lean | `leanprover/lean4:v4.33.0-rc1` |
| Mathlib | `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| 执行口径 | Goldbach 技能 v0.1.5 的 S1 最小必要闭包；原 S2 锁定公式不变 |

稿内依据为 [numerical-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex) 的四个定向上端点、`num:upper-table` 与两份独立 u；[argument.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex) 的数值端点证明允许在真实非负节省的子集上计入收益，并要求负成本覆盖完整保留区域。

## 1. F036-S1：一个独立的标量闭合

模块 `ImbalancedChen.P2StageOneUpperBudget` 直接读取原 `P2OriginalCertificateBudget` 的 `baseUpper`、`savingLower` 与 `upperReserve`，保留原 22 槽中的下标 0 至 15，即 G1–G16。第 4 个正成本仍为冻结 Tnew，尾项只计一次。

```text
K1 = 3380883 / 500000 = 6.761766
K* = 6761767 / 1000000 = 6.761767
B14 = 668896321070235 + 76020940667 + 11960259849166 + 12313775
    = 680932614173843
sum(m1,...,m16) = 4759110085191
E1,14+ = 676173504088652 / 10^14
u = 145007961227048312210593427530128000784681 /
    11807308407697609823574244952794825721118720000
```

已证明每个 readable saving 不超过对应原精确下端点，以及原精确四正项减前十六个 savings 不超过 `E1,14+`。核心声明为：

```lean
ImbalancedChen.P2StageOneUpperBudget.upper_slack_F036_S1 :
  (639 : ℝ) / 10^8 <
    upperCap - (readableRawUpper : ℝ) -
      2 * (P2OriginalCertificateBudget.upperReserve : ℝ) ∧
    (0 : ℝ) < 639 / 10^8
```

它给出严格余量大于 `6.39e-6`。`original_retained_with_both_reserves_lt_upperCap` 将结论接回原精确端点表，并显式保留两份 `upperReserve`；`upperCap_lt_action_certification_limit` 证明 `K1 < K*`。

本项的闭合范围是**独立的精确标量预算**。它没有把 quoted 端点变成实际积分值，也没有证明实际 rho 的密度上界。F103-S1 使用同一个严格余量，记为 `REUSES_F036_S1`，不另记一次闭合；F103-S1 的真实端点消费仍待 A/B/C 接线。

## 2. 实际十五项积分及同 rho 消费者

模块 `ImbalancedChen.P4AStageOneRetainedEighthDensity` 的第一项新定理无参数、无额外假设：

```lean
retained_eighth_integrals_le_full87 :
  cellIntegral (.remaining .seed) +
    (∑ i : Fin 14, cellIntegral (.remaining (.ascending i))) ≤
      ∑ c : Cell, cellIntegral c
```

`.remaining .seed` 是 G15 径向区域的原 source index 7；它不是 G21/G22 精化中 index 41 的 `SeedRefinements.seed`。其余十四项是 G16 的原上升区域。证明使用原 `Source c t` 上 `kernel_bounds` 的非负性，得到每个真实 `cellIntegral c ≥ 0`，再用固定有限子集的求和比较。十五项和八十七项均指既有真实积分，**不是本轮新验收的数值证书行**。

第二项 `exists_original_fourth_retained_eighth_source_gain` 直接复用已经存在、且本轮重新普通编译和内核重放的 `P1Full87OriginalFourthTaggedDensity.exists_original_fourth_tagged_source_gain`。它只弱化被扣除的积分和：

```text
density_norm < parent6_norm - full87_integral_sum + eta
            ≤ parent6_norm - retained15_integral_sum + eta
```

原 `sourceData originalRows4 originalAdmission4`、`parent6`、`rho`、moduli、N、w、z、L、参数选择顺序和共同阈值保持一致；原点态上筛、`|rho| ≤ 1`、Squarefree、Coprime 和 `N^(599/1000)` 支撑结论直接保留。新增声明只沿用 nu、eta、betaMax 的正性，没有新增 hraw、hdensity 或 G15/G16 数值前提。

因此本轮已经验证一个必要的 F034-S1 实际积分祖先：原 87 项实际非负积分可以仅计这十五项。完整密度消费者在本轮所用缓存环境中保留同一策略，但其当前分支的传递源码对应仍有下节列出的未决项。**F032-S1、F034-S1、F037-S1 与 hUpper 并未由此闭合。** G17–G22 暂缓的是本 S1 候选预算中的数值收益及原精度端点，不是宣称已删除相应策略、几何或全部 Full87 依赖。

## 3. 实跑验收及边界

| 模块 | 普通编译 | 独立 leanchecker | 源码标识 |
|---|---:|---:|---|
| `P2StageOneUpperBudget` | exit 0，7.04694 秒 | exit 0，20.84686 秒 | SHA256 `5c5886280266e99d550ecf204adcd9ddc4c8ca7a08114640710c249667d45589` |
| `P4AStageOneRetainedEighthDensity` | exit 0，9.10576 秒 | exit 0，25.40027 秒 | SHA256 `9c567ee21dcb5f6d9d1cbc7b720834d2f9012207d9a1d201b5002c45507df15c` |
| 既有 `P1Full87OriginalFourthTaggedDensity` | fresh exit 0，16.54756 秒 | fresh exit 0，34.47147 秒 | 固定 Git blob `4cad34f94d7f12d8637cbbc24fd3c353cd6061b7`；以运行记录的精确源字节为准 |

两个新模块的 8 项声明公理审计均仅含 `propext`、`Classical.choice`、`Quot.sound`。声明 DAG diagnostic 普通执行 exit 0，21.35256 秒，读取 4 个根和 5,215 个 project constants，并分别记录 type 与 proof/value 边；其中另做的 5 项公理报告也均为上述三项。重复审计的根不重复计为数学成果。

四个 DAG 根是：

- `P2StageOneUpperBudget.upper_slack_F036_S1`
- `P2StageOneUpperBudget.original_retained_with_both_reserves_lt_upperCap`
- `P4AStageOneRetainedEighthDensity.retained_eighth_integrals_le_full87`
- `P4AStageOneRetainedEighthDensity.exists_original_fourth_retained_eighth_source_gain`

本次是三个指定模块的 fresh normal/kernel 验收；传递依赖使用既有 pinned 对象，随后记录其指纹与来源。**不是全分支 fresh clean build，也不是逐个重建全部 5,215 个声明。** 非 project 的 Lean/Mathlib 常量作为固定边界记录，公理审计另行保留。

原 tagged 供应者所在的一次作业随后在另一个未验收候选上失败；这里依据该供应者自身 normal/kernel 两阶段的 exit 0 记录，不把那次整项作业写成成功。修正后的 retained 模块及声明诊断在后续独立作业中 exit 0，最终源码哈希与验收记录一致。

实际图共涉及 470 个项目模块。四个受审根的 type/value 可达图均未出现 `G19Prod`、`Saving19` 数值端点模块；这不表示原 87 区域的策略或几何被移除。

两条标量根各涉及 2 个模块，实际积分比较根涉及 23 个模块，源码均与当前主目录或固定验收 overlay 对应。完整 tagged 密度消费者涉及 468 个模块，其来源核对仍有 **34 项未闭合**：8 个缓存源码变体、17 个未在所核固定树登记的生成证明模块、8 个无法取得相邻源码的旧对象，以及 1 个虽找到当前源码但尚未将该源码与旧对象绑定的模块。全部 470 个模块合计为：386 个当前主目录源码匹配、48 个固定 verification 源码匹配、2 个本轮新源、上述 34 项待对齐。

这些差异不抹去已发生的正常编译、内核重放或标准公理结果，但阻止将完整密度消费者标为当前分支 `SOURCE_CLOSED` 或完整源一致性已通过。`cache-source-variants.json.gz` 保存八个已读取的缓存源码；`dependency-source-review.md` 记录其与当前源码的差异。本轮不改写这些旧供应者，也不扩大成全分支重建。

真实 imports 需要 `verification/p1a-line-a-20261130/sources/ImbalancedChen/` overlay：`P1Full87OriginalFourthTaggedDensity` 的 blob 为 `4cad34f...`；`P4AOriginalFull87SourcePrimeTests` 为 `93fe533bc700e8700ec1cf5c112b6bfef399ef71`；`P4AOriginalFull87EighthKernelControl` 为 `9c463af5937bd4c15ea95239d10470de5089b380`。主目录同名旧源不能替代已验收 overlay。

## 4. 终端阻塞切集：本轮前后

| 必要义务 | 本轮前 | 本轮后／真正消费者 |
|---|---|---|
| 前十六个原端点、两份 u、K1 严格预算 | S1 候选 | F036-S1 标量已闭合；F103-S1 复用 |
| 原全八层积分只计径向与 ascending14 | 尚未有固定 S1 消费者 | 实际积分比较的 23 模块源对应通过；同 rho 桥接编译／内核通过，完整源对应仍部分未决 |
| 完整 tagged 消费者的当前源码对应 | 旧缓存与旧验收记录 | 已定位 34 个未决来源项，必须与物理端点闭合分开追踪 |
| G15/G16 的充分实际积分下界 | OPEN | 仍 OPEN；所需对象正是新定理的 retained15_integral_sum |
| 同一 `parent6/sourceData` 的 G1–G14 净成本上界 | OPEN | 仍 OPEN；实际 parent6 保留在新密度定理右侧 |
| 四正项／完整 compact 的充分定向上界 | OPEN | 仍 OPEN；没有默认继续旧 F031 完整森林 |
| 将真实 parent6、所保留收益与独立误差接为 K1 密度上界 | OPEN | F034-S1／F037-S1 仍 OPEN；已有支付必须复用，不能重复计入误差 |
| 同一 rho 的 signed PP、实际 hUpper(K1) | OPEN | 仍 OPEN；不能把条件式消费者当成供应者 |
| 实际 hLower(c1) 与 S1 正计数 | OPEN | 仍 OPEN |

G15/G16 下一数值接口应约束实际积分，例如证明原 `savingLower` 的槽 14 与 15 之和不超过 `retained15_integral_sum`，或给出重新严格核算后足够的定向下界。只重算这两个有理数端点不能完成此义务。

最终仍需实际供应者满足：

```text
hUpper(K1): 对每个 epsilon>0，所有充分大偶数 N，
  RealB (3/4) N ≤ (K1 * log(4/3) + epsilon) * singularNormalization N
hLower(c1): 对每个 epsilon>0，所有充分大偶数 N，
  (c1 - epsilon) * singularNormalization N ≤ D12 N
并且 c1 - K1 * log(4/3) > 0。
```

已有 `CurrentMainTheorem.eventually_real_transfer_of_bounds` 支持任意 c/k，可在真实供应者到位后复用。现 B 的 `RealUpperCountingAssembly.eventually_RealB_le_currentK_log_of_same_rho_inputs` 仍固定原 currentK，K1 的较弱界不能直接冒充该输入；必要时对这一既有消费者作最小常数一般化。

## 5. G19 归档与 S2 暂缓

G19 新上传情况已先行保存到 [99ce63914c95eed5e6713c0d19049bcbeb4b84bf](https://github.com/UyNewNas/goldbach-formalization/commit/99ce63914c95eed5e6713c0d19049bcbeb4b84bf)，root 已回读该提交新增的 6 个证据文件。该事实只表示证据归档成功；**不把 G19 全量端点、整个 13-cell 汇总或原 F032 标为 PASS**，其有限覆盖与未完成范围沿用原真实记录。

S2 暂缓候选包括原 G17–G22 数值收益、G19 原全量精度、原 All22 数值组合、下界配对及其完整精化，以及恢复原 c、K 和 b=0.74816865 的定量终端。保留全部既有源码和证据；如果其中某个共享子声明被 S1 的实际 DAG 消费，应逐项复用或验收，不能按整组名称删除。

S2 原目标仍为 c=`49044063/25000000`、K=`8452171/1250000`、b=`74816865/10^8`，以及原稿所要求的充分大偶数定量计数。原 F001–F108 的锁定陈述和状态不因 S1 预算而改写。

## 本轮计数

| 项目 | 数量／状态 |
|---|---|
| 新闭合独立 S1 标量变体 | **1：F036-S1** |
| F103-S1 独立新增闭合 | **0：复用 F036-S1** |
| 新实际积分比较，固定源码对应通过 | **1 个无假设定理** |
| 新同 rho 桥接 | **编译／内核通过；完整当前源码对应未闭合** |
| 新增闭合原冻结公式／S2 公式 | **0／0** |
| 新增有限数值证书行 | **0** |
| G19 整体状态提升 | **无** |
| F034-S1／F037-S1／hUpper／S1 终端 | **OPEN** |
