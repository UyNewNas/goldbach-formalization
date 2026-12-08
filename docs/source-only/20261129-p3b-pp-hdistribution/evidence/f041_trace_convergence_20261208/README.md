# 2026-12-08 — 原 sourceTrace 三项收敛由 S05/S08 支付

本轮继续原主线 B、S1 b=3/4，基线为
`268ec3e2f6c85e27c7902b3e10d2d8e6b92c9e53`，分支
`codex/line-b-m001-actual-s1-20261201`。S2、原冻结公式、实际谱族与外部输入边界保留。

## 已证明的精确内容

新生产模块
`ImbalancedChen/P3BM001ActualSquareE2W4TraceConvergence.lean`
只导出一个公开供应者：

```
ImbalancedChen.Part3.M001.F041Drappeau20261203.sourceTrace_of_classical_bounds
```

对原固定 level z、test l、Y₀>0、m≠0、n>0，以及 0≤δ≤1/4，
它从原 S05 `regularSieve` 和 S08 `test` 的内容及原常数 Creg、DN、DM，
推出原 `sourceTrace` 所需的：

1. Maass 分量 `1/cosh(pi*t)` 加权范数的 Summable；
2. holomorphic 分量 `1/(2*pi)` 加权范数的 Summable；
3. 每个原 cusp 的 `nativeContinuous` 对 Lebesgue measure 的 Integrable。

原 `sourceTrace` 最后一个 componentwise trace 等式仍是显式外部输入。
原八字段 `ClassicalInputs` 的定义和已有 F041 定理均未修改。
没有把新的 Integrable、Measurable 或完整 ClassicalInputs 作为公共前提。

## 稿内推导及最小复用

这正是前一源层审计
[`f041_trace_gap_applications_20261208` 第 5 节](../f041_trace_gap_applications_20261208/README.md)
的 Lean 实现。固定单项 mark a≠0，使用原 singleton sieve，取
`L = (a.natAbs : Real) - 1/2`、系数 1、符号 a.sign。
最小频率 a.natAbs=1 时仍在原左开右闭区间 (L,2L] 的右端点。

原累计能量中的 `(z*L*V)^δ` 分解为
`V^δ*(z*L)^δ`，不会丢掉高度次幂。令
`u=Lm/z`、`v=Ln/z`、`A2=(z*Lm)^δ*DN`、`B2=(z*Ln)^δ*DM`，
直接调用已有 `regular_R1_integrable_subpower`。此定理已经支付无限高度壳层；
本轮只使用其可积性结论，没有另造壳层框架或新增统一常数。

两条 row 的全局 AE 强可测性由原局部 MemLp 和原
`spectralCuts_iUnion` 拼接。实际 multiplier 的可测性独立证明：
J 分支用已证 order derivative、原中心可去延拓和原紧高度主控做 DCT；
K 分支对原 cosh–Laplace integrand 做两次参数积分可测性。
这一步没有使用依赖 trace 的旧 hAtom/hF，因而没有循环。

最后在同一个 `regularMeasure = μM + μH + sum μE` 上分量投影。
Maass/hol 使用 `Integrable.summable_of_dirac`；连续分量用原 embedding
及原 `normalized_continuous`，精确保留 dt/pi 和 `/4`。

## 原生产消费者的实际验收

`TraceConvergenceApplicationCheck.lean` 仅有一个 private 验收定理：

```
checked_f041_from_classical_bounds_and_trace_equality
```

它保留原算术参数、七个 NNReal 统一常数、七个原 bounds 字段，并单独接受
原 trace 的最后等式。对实际

```
δ = min (1/4) (((σ/280)/8)/(44*(κ+120)))
```

证明 0≤δ≤1/4 后，使用新供应者构造原 `ClassicalInputs.trace`，
再调用原 `f041RestrictedMedium_of_classical_spectral_inputs`。
它没有将完整 ClassicalInputs 先作为假设带入。

## 验收结果

- 新生产模块与 private 原 F041 应用均通过
  `-DElab.async=false -DwarningAsError=true` 的准确源码编译。
- 两个准确 .olean 均通过独立 `leanchecker`。
- 实际应用传递 type/value 闭包：91,112 个声明；16,453 个 type 引用；
  90,287 个 value 引用；4,151 个项目声明；360 个项目模块；未解析引用 0。
- 公理仅 `propext`、`Classical.choice`、`Quot.sound`。
- 审计显式断言六个新 private 供应者、新公开供应者、旧 subpower 积分器、
  原 sourceTrace 和原 F041 根均被消费。
- 本轮没有重编译未变化依赖，没有修改旧生产源码，也没有兼容修复。
- 早期失败探针及日志保留；它们未计入验收目标。

接受源码 SHA-256：

| 目标 | SHA-256 |
|---|---|
| production source | `8c04100c76d038c3706b3ab80809dfe08300652a8920fcaa3270839900241169` |
| production .olean | `b8faf9ee8523cf2888bc658f524071d0b07ce86add370588bd6397ba63b5b670` |
| application source | `91f3252a5f57458cec7e963d4471897e415905c4d92478b23cd6387c6d70e694` |
| application .olean | `500cc05cabda085193edefc3bd6dee445ef5fd3b06ec95d085d11e75dd224067` |

精确命令、耗时与日志见 compile-records.json、kernel-records.json、audit-record.json。
source-object-manifest.json、archive-summary.json 和 restore-record.json
记录实际对象封装与新目录恢复结果。归档包含两个目标的真实 .olean/.ilean、
准确源码和审计证据；未复制不变祖先缓存。恢复步骤见 RESTORE.md。
Release 与持久副本的实际可用状态见 ARCHIVE_AVAILABILITY.json；不把源码或日志
称作证明对象归档。

## 终端增量与剩余原缺口

本轮完成 **1 个必要稿内收敛子项，覆盖 3 个原收敛条件**。
新增完整冻结 F 公式 **0**；S1 终端 **0**；数值覆盖 **0**。

仍须保留原实际谱族/同一 basis 的绑定、原 trace 等式与其他七个字段的实际
适用性，以及原 F043 同一 tagged coefficient 的 `Above(H_N,D_N)` 有符号支付。
原 H_N=floor(sqrt(N)/log(N)^2097177)、D_N=floor(N^(191/384))、Q、rho、
keep/tag、owner、width、density 和 hUpper 前提均保留。
完整 ClassicalInputs、F041、F043、hUpper、S1 仍 OPEN。

下一步只能沿上述原缺口选择最小已登记应用；不重复本轮收敛、不重做已有壳层、
不把文献谱定理本体或新的 cutoff/policy 变成任务。
