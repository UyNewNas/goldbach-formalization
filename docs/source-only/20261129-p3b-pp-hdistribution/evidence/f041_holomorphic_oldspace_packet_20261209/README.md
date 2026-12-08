# 原 S03：实际全纯 oldspace 的有限范数比较

日期：2026-12-09（Asia/Shanghai）。主线 B，S1 `b=3/4`，原 F041/F043 共用路径。
基线 `c79d26d39a0b73715012d394761365549ebc8a7f`，授权分支
`codex/line-b-m001-actual-s1-20261201`。

**本轮新增一个必要稿内有限范数祖先。完整 S03、F041、F043、hUpper、S1
终端以及数值覆盖的新增闭合均为 0。** 原八字段 `ClassicalInputs` 和外部输入
登记保持不变；S2 保留。

## 1. 实际证明

公共声明为
`ImbalancedChen.Part3.ActualHolomorphicPacket20261209.holomorphic_oldspace_packet_le`，
位于 [`Part3ActualHolomorphicOldspacePacket.lean`](../../ImbalancedChen/Part3ActualHolomorphicOldspacePacket.lean)。
它将原 [packet 应用第 3 节式 (2)](../f041_packet_application_20261208/PACKET_APPLICATIONS.md)
落实到实际 `OriginalHolomorphicPeterssonSpace20261112.Forms N (j+1)` 的子空间，
使用该空间已有的未缩放 Petersson 内积与实际 cusp-one Fourier 系数。

令 `e_i` 为该有限子空间的正交归一基，`f_d` 为其中范数为 1 的原 dilation，
且 `e_i = sum_d xi_i,d * f_d`。设原逐频率 ABL 关系的乘子为 `lam_d`，
`norm(lam_d) <= Lambda`。对同一有限 `J` 和同一系数 `b`，证明

\[
\sum_i |L_A(e_i)|^2
\le |\tau|\Bigl(\sum_{i,d}|\xi_{i,d}|^2\Bigr)\Lambda^2
\sum_i |L_1(e_i)|^2.
\]

这里 `L_A` 字面使用原正号去相位 `e(-A*n/N)`、频率 `A*n` 和
`sqrt((2*j+1)!/(4*pi)^(2*j+1))*sieveCoeff`。所有 `n in J` 满足原
`0<n` 和 `Coprime n A`。乘子、系数展开和界在选择 `J,b` 之前固定。
没有 `card J` 损失，没有替换 `b`，也没有另造任意 Fourier 行。

证明先由实际 `raw` 的复线性构造 `printedCoeffMap` 和 `packetMap`；
然后用已有 `e_add` 证明原 cusp-one 相位与去相位严格取消，再做有限
Cauchy–Schwarz 与 Parseval。一般有限比较是私有辅助引理，并被上述实际
`Forms` 应用的证明项消费。

## 2. 显式输入与原消费者边界

仍显式保留：实际子空间及其正交基、归一化 dilation、系数展开、原逐频率
ABL 系数关系及其 Hecke 乘子界。相位取消是证明结论；相对 packet 能量界
没有作为前提。没有新公理、`RawInput` 结构、自由 `hRowsMatch` 或目标界字段。

私有验收应用
[`checked_original_holomorphic_oldspace_cut`](src/HolomorphicOldspaceApplicationCheck.lean)
使用上述公共定理，保留原 `1/(2*pi)` 权重及 `|(2*j+2)-1|<=V` 截断。
其结论是一个固定实际全纯 oldspace 对原 S03 二次型的贡献。

**该应用未实例化全体原 M/H 谱族，也未调用或关闭完整 F041 根。**
后续仍须将已登记外部 oldspace 结论绑定到原谱标签及实际 Fourier 行，
实例化原统一系数/Hecke 界，完成实际 M/H 的全谱分块和测度合并。
约数吸收已有供应者，接入时直接复用。完成这些后才可向前轮
`regularPacket_of_discrete` 提供其同一 `hDiscretePacket` 前提。
原 `Above(H_N,D_N)` 有符号余项及其余 F041/hUpper 前提仍开放。

本轮也修正了前轮调度门槛：完整实际谱绑定未闭合，不妨碍在固定实际函数上
证明这一个必要稿内推导；外部谱定理本体仍不扩入证明范围。

## 3. 机器验收与精确复用

工具链为 Lean `4.33.0-rc1`（`62eed1db4d67327ec8120be05f1a1b0847d74561`），
Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

| 项目 | 结果 | 计数口径 |
|---|---|---|
| 严格编译 | 9/9 通过 | `-DElab.async=false -DwarningAsError=true` |
| 独立 `leanchecker` | 9/9 通过 | 同一源码和真实对象 |
| 实际应用 type/value 闭包 | 55,762 个声明 | 项目声明 128，项目模块 14 |
| 未解析引用 | 0 | 完整传递遍历 |
| 公理 | `propext`, `Classical.choice`, `Quot.sound` | 无额外公理 |
| 新生产 / 私有验收模块 | 1 / 1 | 仅有限 oldspace 范围 |
| 原样恢复的旧模块 | 7 | 字节不变，重验不计新数学 |

`ROOT_CONSUMPTION.json` 记录真实 proof-value 消费路径，并与 type 引用分列。
`REUSE_SOURCE_BINDINGS.json` 及 `source-object-manifest.json` 固定源 blob、
SHA256、实际对象和编译/kernel 回执。七个旧源未作兼容性修补。

实际成本：七个旧模块最终严格编译合计 47.053 秒；新生产模块 4.332 秒，
实际应用 4.052 秒；九个独立 kernel 合计 79.706 秒；闭包审计 25.226 秒。
失败候选的原日志保留，未并入上述最终接受调用耗时。
复用父缓存中的现成对象，未重建全局谱理论或旧数值证书。

## 4. 对象交付与复现

本增量的对象清单限定为九个模块的 18 个真实 `.olean/.ilean` 文件。
[`RESTORE.md`](RESTORE.md) 给出隔离恢复步骤；`archive-summary.json` 和
`restore-record.json` 记录实际归档、哈希检查及 fresh restore 结果。
父依赖缓存和固定工具链仍为复现条件，增量包不是完整自包含工程。
GitHub Release 状态单列在归档回执，不将本地压缩成功冒充 Release 上传。

精确准入、数学审查、终端前后差分别见
[`ADMISSION.md`](ADMISSION.md)、[`MATHEMATICAL_REVIEW.md`](MATHEMATICAL_REVIEW.md)
及 [`TERMINAL_DELTA.json`](TERMINAL_DELTA.json)。
