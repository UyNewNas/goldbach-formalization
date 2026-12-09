# 主线 B：原 regular packet 汇总与统一常数验收

日期：2026-12-09（Asia/Shanghai）。基线 `235fefcc2d50d7fd536f92e18cf7e179d010798d`，
分支 `codex/line-b-m001-actual-s1-20261201`。本轮继续 S1 `b=3/4` 的原 F041/F043 共享路线。

**已完成上一轮候选的 F041 消费连接与验收：从原 Maass 分量、原 H 经典适用条件及已验收 H/连续谱供应者，推出原完整 regular packet 界，并在私有验收应用中实际构造原 `ClassicalInputs.regularPacket`、调用现有 F041 根。**

本轮解除的是 M+H 组合目标与统一常数汇总义务。原实际 Maass 界、统一 H 经典实例、其余经典字段、完整 F041/F043/hUpper/S1 仍开放。新闭合完整原 F 公式 **0**；新闭合 S1 终端 **0**；新增必要稿内汇总祖先 **1**；新增数值覆盖 **0**。

## 1. 原稿与精确目标

冻结稿：
[analytic-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，
固定提交 `b09e5791235ea2249ebc100db9d728251b276efa`，
锚点 `ana:packet-coefficient`、`ana:regular-norm`、`app:classical`。
原 CRLF 文件 Git blob `7cf3bbb16cd8924565eb439e474e0674f04631da`，
来源记录见 `MANUSCRIPT_SOURCE.json`。

在原正层级 N、符号 s=±1、高度截断 V≥1、A>0、(A,N)=1、
同一有限 J 与同一复系数 b、以及 n∈J ⇒ n>0 且 (n,A)=1 下，记

```text
P_A(v) = sum_(n in J) b(n) e(-s A n/N) R_(v,1)(s A n)
E_X(A) = integral_(original cutoff C_V) |P_A(v)|^2 d mu_X(v)
```

使用原 Maass、H 和连续谱的正测度：
`1/cosh(pi*t)`、`1/(2*pi)`、`dt/pi`。
新定理证明一个在所有 level、谱数据、A、V、s、J、b 之前选出的 C，使

```text
E_regular(A) <= C * (N*A)^delta * A^(7/32) * E_regular(1),  delta > 0.
```

H 始终是既有 `HolomorphicIndex N`、
`holomorphicWeight N`、`holomorphicRow N`，
即每个原完整 Petersson 基组成的 sigma 标签族。

## 2. 本轮付清的推导

原输入的统一系数界为
`norm xi <= Xi0*N^(delta/4)`；Xi0 在所有 N 与权重之前固定。
原稿允许的 subpower 界足够，无需要求跨层级的绝对 Xi 常数。

已验收 `holomorphic_packet_integral_le` 给出

```text
E_H(A) <= (Xi0*N^(delta/4))^2 * d(N)^3 * d(A)^2 * E_H(1).
```

复用 `divisor_pow_subpower`，分别以 (次数, 指数)=(3,delta/2)、(2,delta)
取得统一 D3、D2。于是

```text
(Xi0*N^(delta/4))^2 * d(N)^3 * d(A)^2
  <= Xi0^2 * D3 * D2 * (N*A)^delta.
```

取 CH=Xi0² D3 D2、CD=max CM CH，使用 A≥1，得到与仍显式保留的
Maass 分量相同的损失 `CD*(N*A)^delta*A^(7/32)`。

原 `regularSieve` 的 MemLp 子句经现成
`regularPacket_memLp_of_sieve` 支付平方范数的可积性。
`Measure.restrict_add` 和 `integral_add_measure` 因而合法汇总原 M+H 正测度。
随后直接调用原 `regularPacket_of_discrete`，复用已经验收的实际连续谱界。
整个证明没有加入 J.card、谱权数量或额外区间长度损失。

## 3. 源码及实际消费

生产声明：
`ImbalancedChen.Part3.M001.F041Drappeau20261203.regularPacket_of_maass`，
文件 `ImbalancedChen/Part3ActualRegularPacketAssembly.lean`。

私有验收应用：
`checked_f041_from_maass_and_original_holomorphic_bounds`，
文件 `src/RegularPacketApplicationCheck.lean`。
它以新证明填充原八字段结构的 `regularPacket` 字段，最终调用
`f041RestrictedMedium_of_classical_spectral_inputs`。
原 trace 收敛直接复用 `sourceTrace_of_classical_bounds`；完整 native 几何 trace 等式仍显式。

本轮续接前轮已有源码候选，生产源字节保持不变。私有应用只修复两处
正层级与可测空间实例的定义展开连接，使用 `convert … using 1 <;> rfl`。
应用完整假设与结论未变，见 `RESUMPTION_SOURCE_AUDIT.json`。
失败候选记录保留；最终验收按精确源码和对象哈希选择成功记录。

## 4. 实际验收证据

| 门槛 | 结果 |
| --- | --- |
| 两个目标严格编译 | 2/2；生产记录复用前轮相同字节 PASS，应用本轮 fresh PASS |
| 严格选项 | `-DElab.async=false -DwarningAsError=true` |
| 两个目标独立 leanchecker | 2/2，本轮串行执行 |
| 完整 type/value 闭包 | 94,961 个声明 |
| 项目闭包 | 4,381 个声明，377 个模块 |
| 未解析引用 | 0 |
| 传递公理 | 仅 `propext`、`Classical.choice`、`Quot.sound` |
| 必需实际 value-only 路径 | 12/12 |
| 必需有序消费链 | 7/7 |
| 定义别名实际路径 | 8/8，另行记录，不作为伪造图根 |
| 既有供应者源／对象匹配 | 8/8 |
| 当前 GitHub 固定基线源码 blob 匹配 | 8/8 |
| 旧依赖重新编译 | 0 |

生产 strict 记录 5.986 秒；本轮私有应用 strict 89.672 秒。
独立 kernel 分别 17.861 秒、11.745 秒。
完整闭包审计 54.886 秒。第一次验收在两个 kernel 已通过后因缺少审计源文件停止；
补齐文件后只续跑审计，源码／对象及已通过 kernel 回执再次核对，无重复内核重跑。
完整记录见 `compile-records.json`、`kernel-records.json`、`audit-record.json`、
`ROOT_CONSUMPTION.json` 和 `REUSE_SOURCE_BINDINGS.json`。

| 模块 | 源 SHA-256 | .olean SHA-256 |
| --- | --- | --- |
| 生产汇总模块 | `e128aabcab842200490052b1538ab1da4995b28772480c29c5a69f4ebbf88387` | `fa7f7d19a036e22f83d33c8f9843350d270252f8864492dfc7f830ce4f6f56f5` |
| 私有 F041 应用 | `507f5edb1af79185dec86e1786a42fb0adc71b3fbdb4bb8661dc872cbafdcb19` | `53b3a2b0d636b22bdf4ad98486fe3aea0e006a5d7599c9d98d775d6b647e384e` |

验收采用固定 Lean 4.33.0-rc1、原固定 Mathlib 缓存及精确父对象，
范围为两个目标及其真实声明闭包。全仓干净构建未在本轮执行。

## 5. 复用成本与归档

已有生产候选、H cutoff、完整基 packet、连续谱、约数 subpower、
正测度工具与 F041 根全部复用。剩余成本为两处证明体连接修复、
一个应用的重新编译、两个目标的独立内核和消费审计；原数学及接口保持原样。
重新构造 H 基、H trace、连续谱或外部 ABL/谱论本体没有必要。

`f041-regular-packet-20261209.zip` 的交付范围为两个目标的四个真实
`.olean/.ilean` 对象及源、日志、完整审计资料、恢复脚本。
父缓存不重复打包；恢复依赖既有匹配父缓存，见 `RESTORE.md`。
实际归档哈希、完整性及新目录导入结果以 `archive-summary.json`、
`restore-record.json` 为准；保存或发布状态另见 `ARTIFACT_DELIVERY.json`。
本会话没有可调用的 GitHub Release 写入接口，Release 上传保持未完成状态。

## 6. 终端增量与下一必要任务

| 项目 | 本轮前 | 本轮后 |
| --- | --- | --- |
| M+H 组合 packet 与统一 CR 汇总 | 候选，原 F041 应用编译受阻 | 接入原 F041 的定向验收通过 |
| 原 Maass-only packet | OPEN | OPEN |
| 同一实际 H 的统一经典实例 | OPEN | OPEN |
| 其余原经典输入适用性和 native 几何 trace | OPEN | OPEN |
| Above signed remainder、实际 hUpper | OPEN | OPEN |
| 完整原 F / S1 终端新闭合 | 0 | 0 |

下一步只处理同一原谱族的 Maass-only packet 与统一 H oldspace/Hecke/ABL
实际绑定，以及其余原经典输入的稿内适用性。复用本轮已验收汇总，不重新包装
整个 M+H 假设。登记的外部定理证明本体继续停在既定边界。
原 `B_EXTERNAL_INPUTS.json` blob
`9bad6a2626cb8d25a7c1ba71bb43f5c738c8eca1` 和原八字段未改，S2 保持原状态。
