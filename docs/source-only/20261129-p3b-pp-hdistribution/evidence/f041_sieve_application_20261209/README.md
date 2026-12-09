# 主线 B：原 S05 大筛应用与 F041 实际消费验收

日期：2026-12-09（Asia/Shanghai）。基线
`80cf34446ed27ec335fb2ff7cf6e9a2370b5ea3e`，授权分支
`codex/line-b-m001-actual-s1-20261201`。目标保持 S1 b=3/4，原 F041/F043 共享路线。

**本轮已证明并验收：从已登记的原 Maass、全纯、连续谱三项大筛输入，推出
原 `ClassicalInputs.regularSieve` 的完整结论，并在实际 F041 消费者中替换
原 applied hSieve 参数。** 三项外部原定理仍显式，实际 M/E 谱族的共同
实例化仍开放；本轮新增一个必要的稿内条件应用，完整原 F 与 S1 终端
新闭合数均为 **0**，新增数值覆盖 **0**。

## 原稿目标与本轮数学内容

冻结稿为 [analytic-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，
锚点 `app:classical`、`ana:regular-norm`、`ana:regular-large-sieve`。
来源、版本、原始 blob 及登记外部输入见 `MANUSCRIPT_SOURCE.json`。

对原正整数层级 z、两观察 cusp、s=±1、V≥1、L≥1/2、任意有限
J⊆(L,2L] 及复系数 b，记

```text
A(v) = sum_(n in J) b(n) * signedRow(z, one, v, s*n)
C_V  = original spectralCut(regularHeight, V).
```

主定理 `regularSieve_of_classical_components` 推出

```text
MemLp A 2 (regularMeasure.restrict C_V)
and
integral_(C_V) norm(A(v))^2 d regularMeasure
  <= (z*L*V)^delta * (V^2 + L/z) * D * sum_(n in J) norm(b(n))^2,
D = 4*2^delta*(1 + 1/(2*pi) + 1/pi)*max(C,1),   delta > 0.
```

C 固定在全部 level、cusp、符号、截断及系数之前；DN=DM=D。
证明处理完整系数二次型，保留不同频率之间的交叉项；没有将输入改成逐个
Fourier 系数的对角界。实际步骤为：

1. 原 J 的系数零延拓到完整经典区间，证明有限和与系数平方和的精确身份。
2. 取 K=V+1；从全 M+E 非负能量取正规 Maass 子和，处理 H 的 k-1 截断，
   并按原 row 定义消去负号全纯项。L=1/2、V=1、k=2 均保留。
3. 复用 `nativeR_eq_geometric`、`critical_prefactor_norm_sq` 精确消去连续谱
   native 能量的 cosh 分母，保留全部 incoming cusps 和原 dt/pi 测度。
4. 证明原正测度三分量分解，保持 Maass 的 1/cosh(pi*t)、H 的 1/(2*pi)
   及连续部分的 1/pi，导出上述统一常数。
5. 从实际有限 character/dilation/native Fourier 公式证明 printedR 可测，
   再由有限非负谱能量推出 MemLp 与实积分界；未增加自由可测性或可积性前提。

## 实际消费者和不变的前提

生产文件为 `ImbalancedChen/Part3ActualContinuousCoefficientMeasurable.lean`
与 `ImbalancedChen/Part3ActualRegularSieveApplication.lean`。
私有应用 `src/SieveApplicationCheck.lean` 中的
`checked_f041_from_original_sieve_components` 已严格编译。
它使用新证明推导原 hSieve，同时供给原迹收敛、regularSieve 字段和
packet 的局部 MemLp，最终调用不变的
`f041RestrictedMedium_of_classical_spectral_inputs`。

原 M/E、t/RM/lambda/RE、canonical H、hTest、hMaassPacket、hGap、三项异常
输入、hTraceEq、算术前提和 `RestrictedMediumTarget F` 输出均保留。
完整 header 差异与数学复核见 `MATHEMATICAL_REVIEW.md`。

`B_EXTERNAL_INPUTS.md` 允许将尚无已验收 Lean supplier 的已登记原经典
定理保留为精确显式参数，再证明其稿内应用。前两轮把“缺 raw Lean 证明项”
扩大为“连应用证明也不能做”的判断在本轮更正；原定理本体不进入本轮范围。
把合成 hSieve 改名、隐去 raw 输入或宣称无条件闭合仍不允许，详见
`ADMISSION_REVIEW.md`。原八字段源码与 `B_EXTERNAL_INPUTS.json` 字节不改。

## 已执行的验收

| 门槛 | 实测结果 |
| --- | --- |
| 新目标 strict 编译 | 3/3，均为本轮精确源码 |
| 严格参数 | `-DElab.async=false -DwarningAsError=true` |
| 独立 leanchecker | 3/3，串行 |
| 完整 type/value 闭包 | 95,000 个声明 |
| 项目闭包 | 4,418 个声明、379 个模块 |
| 未解析引用 | 0 |
| 传递公理 | 仅 propext、Classical.choice、Quot.sound |
| 必需真实 value 路径 | 17/17；含 5 个本轮证明及 12 个原供应者 |
| 指定有序消费链 | 11/11 |
| 另行观察的定义别名 | 13 个，均实际可达；未人为添加为审计根 |
| 已验收依赖源/对象匹配 | 13/13 |
| 当前 GitHub 基线源码 blob 匹配 | 13/13 |
| 旧依赖重新编译 | 0 |

最终成功的三个 strict 记录分别为 10.979、13.154、6.821 秒；独立 kernel
分别为 16.109、12.949、12.498 秒；闭包审计 60.026 秒。这些为最终成功
记录的单次耗时，不代表包含调试和排队的整轮成本。
工具链保持 Lean 4.33.0-rc1（62eed1db4d67327ec8120be05f1a1b0847d74561）和
Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1。
这是三个目标及真实声明闭包的验证，本轮未作全仓构建。

原始证据见 `compile-records.json`、`kernel-records.json`、`audit-record.json`、
`ROOT_CONSUMPTION.json`、`REUSE_SOURCE_BINDINGS.json` 和
`GITHUB_SOURCE_BINDINGS.json`；完整边及模块声明表保留在 `src/`。

## 剩余成本、对象归档与终端增量

现成 regular packet、H 与连续谱供应者、Gamma 规范化、迹收敛和 F041 根
全部复用。新成本限于上述必要稿内应用及其连续可测性前提，不重建外部
谱大筛/谱基理论，不另建 S1 链或增加已解决的对角估计。

增量包 `f041-sieve-application-20261209.zip` 包含三个目标的六个真实
olean/ilean 对象、精确源码、成功验收回执和恢复脚本。父缓存不重复打包，
恢复需要匹配的原父缓存；新目录恢复/导入与对象哈希结果由
`archive-summary.json`、`restore-record.json` 给出，交付回执另见
`ARTIFACT_DELIVERY.json`。本会话没有 GitHub Release 写接口，Release 上传
状态仍单独标为未完成。

| 终端义务 | 本轮后 |
| --- | --- |
| 三个原谱分量到完整 applied regularSieve 的稿内推导 | 条件应用已编译、内核与消费审计通过 |
| 同一实际 M/E 谱族及三个原 raw 源定理的共同适用性 | OPEN |
| 原 Maass packet 与统一 canonical H 经典实例 | OPEN |
| 原 test、native trace、gap 与异常谱适用性 | OPEN |
| Above signed remainder、F043、实际 hUpper | OPEN |
| 新闭合完整原 F / S1 终端 | 0 / 0 |

下一必要动作是把已登记 raw 输入和其他未付经典适用条件绑定到同一实际
谱族；本轮已验收的 S05 应用直接复用。完整终端增量见 `TERMINAL_DELTA.json`。
