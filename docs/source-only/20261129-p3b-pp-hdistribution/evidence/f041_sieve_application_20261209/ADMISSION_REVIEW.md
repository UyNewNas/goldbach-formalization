# F041 / S05 条件应用的准入复核与既往判断更正

日期：2026-12-09（Asia/Shanghai）。复核者：`/root/registered_input_application`。

工作分支：`codex/line-b-m001-actual-s1-20261201`。比较基线：
`UyNewNas/goldbach-formalization@80cf34446ed27ec335fb2ff7cf6e9a2370b5ea3e`。
活动目标仍为 S1 `b=3/4` 的原 F041/F043 共享解析路线。

**准入结论：本轮原 S05 三分量大筛到 `ClassicalInputs.regularSieve` 的条件应用符合既有授权和登记边界。原外部定理缺少已验收的 Lean 证明项，不构成禁止证明其稿内应用的理由。** 允许的是把已登记来源的精确原输入保留为显式参数，证明它与原实际消费者之间尚未形式化的差异；外部证明本体、同一实际谱族上的最终实例化以及全线闭合仍应分别记账。

本复核仅新增本文件。没有修改历史审计、`B_EXTERNAL_INPUTS.json`、原八字段合同、ledger 或任何 Lean 源码，也没有启动编译。

## 1. 判断依据是原有边界，并非新增例外

原登记文件 `B_EXTERNAL_INPUTS.md` 的首段已经区分三件事：已知外部定理的证明本体不重复形式化；没有已验收 Lean 供应者的原稿经典输入可按精确类型保留为显式参数；原稿自身的适用性、实际数据身份及后续推导仍属 B 线工作。其后再次指出，登记不自动证明文献陈述与项目应用字段等价，也不表示假设已在实际对象上成立。[登记依据见第 8 节。]

同一 JSON 中的规则同时为：

| 原登记规则 | 对本次任务的约束 |
| --- | --- |
| `reprove_published_external_body: false` | 不要求也不启动 Drappeau/Pascadi 谱定理证明本体的重建。 |
| `allow_new_axioms: false` | 不把外部陈述声明成全局 `axiom`，也不使用其他证明逃逸方式。 |
| `allow_unregistered_math_assumptions: false` | 参数只能对应已登记的精确来源及其合法实例；不能另造更方便的数学假设。 |
| `actual_application_must_be_justified: true` | 支持、符号、谱截断、规范化、可测性和常数量词必须由实际证明支付。 |
| `conditional_formalization_not_unconditional: true` | 条件定理成立不解除其外部输入，更不自动关闭 F041/F043。 |
| `do_not_expand_scope: true` | 工作只进入原稿及原消费者的必要依赖，不扩展为一般谱理论工程。 |

`B-EXT-S05` 已把来源指定为 Drappeau Proposition 4.7 / Pascadi Lemma H，并记录完整区间零延拓、`K=V+1`、原三项测度倍率、局部 `MemLp` 和统一常数。本轮实现的是此前已登记为 `SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED` 的必要应用差异，不是将稿内待证结果新划入外部输入。

`goldbach-fast-formalization` 的复用优先及真实消费者要求在此继续生效：既有原字段、canonical H、连续系数身份、packet 和 F041 根全部沿用；新增证明必须能到达原消费点。条件应用具有可验收的必要祖先价值，不以完整外部证明先行作为附加准入条件。

## 2. 更正前两轮过宽的禁做判断

前两轮正确保留了两个事实：原 raw 外部谱定理尚无已验收的独立 Lean 证明项；单纯包装已经接收的 `hSieve` 不会补上任何数学内容。**本轮明确更正从这两个事实进一步推出“因此不能编写任何 raw 输入到应用字段的 Lean 证明”的过宽判断。**

这一推论混淆了“证明外部定理本体”与“在明确保留该外部前提的条件下，证明原稿实际应用”。原登记允许后一项，并要求其适用性得到证明。对于本轮已经找到的实质应用差异，缺少外部证明项只能限制最终结论的无条件状态，不能抹去这些差异或禁止其形式化。

更正不追溯改变当时的事实记录：历史轮次确实没有产生相应 Lean 应用证明，原有编译数、验收数及 OPEN 状态仍按当时证据保留。历史审计中的文献核对、端点推导、同族要求及反包装禁令继续有效。本文件记录当前准入判断，不改写历史文件或 ledger，也不把前两轮源层工作追记为已编译证明。

## 3. 仍然禁止把目标换名为输入

下列做法仍不准入：

- 将原 `regularSieve`、合并后的谱能量界或 `RestrictedMediumTarget` 换名为 `hRaw` 后直接返回目标。
- 新增 `axiom`，或用 `sorry`、`admit`、`native_decide`、`unsafe`、隐藏 premise 代替必要数学。
- 在 raw 参数中预先塞入目标所需的 `MemLp`、项目组合测度、最终常数预算，借此跳过本应证明的应用差异。
- 换成任意替代谱族、删去不便的符号/cusp/异常项，或默认为自由 `M/E` 参数已经是真实经典谱数据。
- 把登记来源本身当作已调用的 Lean 证明项，或凭基础公理报告声称显式外部参数已解除。

本轮三个 raw 假设只给出完整经典系数区间上的三个原非负能量界，统一上界为

\[
C_\delta\left(K^2+L^{1+\delta}/z\right)
  \sum_{L<n\le2L}|a_n|^2.
\]

它们没有给出目标的任意有限 `J` 应用、原 `k-1` 截断、局部 `MemLp`、组合 `regularMeasure` 或 `(zLV)^δ(V²+L/z)` 预算。主证明必须由这些 raw 前提实际导出上述差异，因此不能归类为 `hSieve` 改名包装。

## 4. 本轮已经支付的真实应用差异

以下按最终源码核对；详细数学核对另见本轮 `MATHEMATICAL_REVIEW.md`。

| 必要差异 | 当前证明支付的内容 | 保持的原边界 |
| --- | --- | --- |
| 完整经典区间到原有限 `J` | `classicalSieveInterval` 与 `(L,2L]` 精确对应；以 `a n := if n∈J then b n else 0` 证明 Fourier 和及系数平方和身份。 | 覆盖 `L≥1/2`；没有用删除 Fourier 项的错误单调性。 |
| 原全谱输入到 regular cutoff | 完整 Maass 输入保留同一 M 与 E；取 M 的非负子和。H 的 `|k-1|≤V` 由 `k≤V+1` 覆盖；负频 H 使用原零延拓。连续区间按 `[-V,V]⊆[-(V+1),V+1]` 扩大。 | 原签名和 canonical H 不变；统一调用 `K=V+1`，在 `V≥1` 时满足所需 `K≥1`。 |
| 连续谱原规范 | 用已验收 `nativeR_eq_geometric` 在整个有限和中提出公共 Gamma 因子，再用 `critical_prefactor_norm_sq` 消去原 `1/cosh(πt)`。 | 对实际 `nativeR/printedR` 和 signed 频率操作；保留所有 incoming cusps；不额外乘以 4。 |
| 原组合测度 | `original_cut_energy_decomposition` 按实际 `regularMeasure` 拆出 M、H、连续三项。 | 原倍率分别为 `1`、`1/(2π)`、`1/π`；trace multiplier 的其他规范不混入大筛能量。 |
| 可测性到局部 L² | 从既有有限 native/channel/dilation 公式及已验收分析声明证明实际 `printedR_measurable`，再证明有限 packet 可测；用非负平方 `lintegral` 有限性导出 `MemLp`。 | 没有新加自由 `Measurable` 或 `MemLp` 假设；没有从总化 Bochner 积分上界反推可积性。 |
| 统一常数及小端点 | 证明 `(V+1)²≤4V²`、`L≤zLV`、`1≤2zLV` 对应的原损失支付，取下式 `DN=DM=Dδ`。 | 常数先于 level、cusp、sign、`V,L,J,b` 固定；保留原 δ 和 `zLV≥1/2`，不偷加 `zLV≥1`。 |

\[
D_\delta=4\,2^\delta
  \left(1+\frac1{2\pi}+\frac1\pi\right)\max(C_\delta,1).
\]

完整 Maass raw 输入的异常分量使用 `1/cos(π tau(λ)/2)`，没有错用实参数的 `cosh`。把这一表达式识别为原真实异常谱能量仍以实际谱数据及其参数范围为边界；本轮不声称任意自由 `lambda` 数据具备原谱意义。连续可测性证明只恢复本次实际应用需要的有限链，未引入历史文件中无关的累积移除或一般谱理论任务。

## 5. 原消费者确实使用新证明

生产供应者是
`ImbalancedChen.Part3.M001.F041Drappeau20261203.regularSieve_of_classical_components`；
实际私有消费者是 `SieveApplicationCheck.lean` 中的
`checked_f041_from_original_sieve_components`。

消费者不再接收原 applied `hSieve`。它接收同一原数据上的三项 raw 界，以主供应者构造与旧字段精确同型的 `hSieve`，再将该结果用于：

1. `sourceTrace_of_classical_bounds` 的原大筛前提；原 `hTraceEq` 仍显式保留。
2. 原八字段 `ClassicalInputs` 的 `regularSieve` 字段。
3. 既有 regular packet 应用所需的局部 `MemLp`。

最后调用原
`f041RestrictedMedium_of_classical_spectral_inputs`，输出仍为 `RestrictedMediumTarget F`。
其余实际算术条件、M/E 参数、原 H 基与系数条件、test、Maass packet、gap、异常 packet/fixed/average 和原 trace 等前提均保留。因此新增供应者存在具体原消费点，并非一个与 F041 分离的便利包装。

本节是对源码实际调用的复核。独立证明值可达性、type/value 闭包和 kernel 验收由主任务的对应机器回执负责；不能以源码 import 或本文件替代这些证据。

## 6. 验收状态与可记账进度

本次复核直接读取的最终源码 SHA-256 为：

| 文件 | SHA-256 |
| --- | --- |
| `Part3ActualContinuousCoefficientMeasurable.lean` | `c98d4ec8458229d64587142d34eddc81aa4a1ff8a3d5729c23fd5243b19ac457` |
| `Part3ActualRegularSieveApplication.lean` | `634224717e6c4387aefc1f55eb54dfad9858d4a06c9c47ed56c55b320d7ad6ce` |
| `SieveApplicationCheck.lean` | `bcce1ca2b0902ed8a76f4a9d13f07bb7ad217a078b32538dafbdbf6eb6b6753f` |

主任务在委派本复核时报告：三个模块 strict 编译全部 PASS，独立 kernel 与声明闭包审计正在运行。本复核未自行运行编译或 kernel，不预记尚未返回的验证结果；最终机器验收状态以同轮实际回执为准。

| terminal delta 项目 | 本轮变化 |
| --- | --- |
| 活动根及精确目标 | S1 / 原 F041 的 S05 稿内应用，原八字段合同保持。 |
| 之前的应用前提 | 私有完整消费者直接接收 applied `hSieve`；raw 到该字段的 Lean 归约尚未完成。 |
| 复用供应者 | 原谱行与正测度、canonical H、native/Gamma 身份、既有 packet/trace 应用及 F041 根。 |
| 当前必要推进 | 原三项 raw 能量到完整 `regularSieve` 的条件应用，含实际可测性和局部 `MemLp`，已进入同一完整消费者；strict PASS 由主任务报告。 |
| 之后保留的输入 | 原三个 raw 外部估计及其同一实际 M/E 谱族实例化；原消费者其余经典和算术前提。 |
| 新数值证书覆盖 | 0。 |
| 完整原 F / S1 根新增闭合 | 0 / 0。 |
| 下一必要动作 | 完成本轮机器验收与源绑定；之后仅按原消费者的真实缺口推进，不重新要求外部证明本体，也不重复已完成应用。 |

应用前提被精确 raw 输入替换，不意味着外部假设数减少，更不表示外部结果已获得 Lean 证明。可记账的是一个有实际消费者的必要条件应用单位。

## 7. 保持开放的数学边界

Drappeau/Pascadi 原定理本体仍在既定形式化范围外。真实 M/E 谱族的构造与身份、原 raw 陈述在同一真实谱族上的实例化、原 `hTraceEq` 及其他消费者前提，没有因本轮而自动解除。

`ClassicalInputs` 的原八字段及 `B_EXTERNAL_INPUTS.json` 的正式状态保持原样。F041、F043、`hUpper` 和 S1 根继续 OPEN。canonical H 与实际连续系数的已验收身份不能代替尚缺的 M/E 同族绑定；条件消费者的基础公理闭包也不能代替显式外部参数的证明。

本轮不扩大为 S06/S07 的新应用，不重复 S08 支撑链，不增加已解决的对角引理。当前更正只解除错误添加的“必须先形式化外部本体才能证明稿内应用”门槛；原范围、同族、精确来源及诚实验收门槛全部保留。

## 8. 本次复读的依据

- 原登记与调用规范：`/workspace/scratch/8bb7c5496d44/b11-trace-gap-application/B_EXTERNAL_INPUTS.md`，首段、原八字段说明及调用规则。
- 机器登记：上述目录及 `b10-sieve-application` 中的 `B_EXTERNAL_INPUTS.json`，`policy`、`B-EXT-S05` 与原 `canonical_lean_contract`。两份 S05 条目均保留来源、应用差异及实际谱族绑定 OPEN。
- 前轮源应用：`/workspace/scratch/8bb7c5496d44/b10-sieve-application/SIEVE_INPUT_APPLICATION_AUDIT.md`；以及 `b11-trace-gap-application/TRACE_GAP_INPUT_APPLICATION_AUDIT.md` 的范围与状态记录。
- 本轮目标、实现及独立数学复核：`ADMISSION.md`、`MATHEMATICAL_REVIEW.md`、上表三个 Lean 文件及 `AuditSieveApplication.lean`。
- 冻结原稿：[analytic appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，blob `7cf3bbb16cd8924565eb439e474e0674f04631da`；标签 `app:classical`、`ana:regular-norm`、`ana:regular-large-sieve`。
- 已登记外部来源：[Drappeau v4 Proposition 4.7](https://arxiv.org/pdf/1504.05549v4)，(4.23)–(4.25)；[Pascadi v3 Lemma H](https://arxiv.org/html/2404.04239v3)。这些来源的精确应用在本轮前序复核中已经核对，本文件不新增文献假设或证明本体任务。

