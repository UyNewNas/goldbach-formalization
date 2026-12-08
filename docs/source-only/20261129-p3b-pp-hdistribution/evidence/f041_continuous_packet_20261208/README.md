# 主线 B：原 regularPacket 连续谱分量

## 1. 本轮的单一范围

基线 `204210cad5f256f7e8d53716c1608901e85a700b`，分支
`codex/line-b-m001-actual-s1-20261201`。仅推进原 S03 `regularPacket`
的连续谱稿内应用；S1 `b=3/4`、冻结原式、F043 原 signed tail 和 S2 保留。
原八字段 `ClassicalInputs` 及其原消费者文件没有改写。

本轮复用原实际 Fourier 系数、角色正交性、临界线幅度界、divisor
subpower 界及原 `regularSieve` 的 `MemLp` 子句。没有形式化稿外
ABL、Drappeau、Pascadi 或 Kim–Sarnak 定理的证明本体。

## 2. 精确数学增量

对原任意正 level `N`、`ε=±1`、正整数 `A`、`A.Coprime N`、任意有限
`J` 和原同一系数 `b`，在 `n∈J ⇒ 0<n ∧ n.Coprime A` 下，证明

\[
\sum_{a\in\mathrm{Parameters}(N)}
\left\|\sum_{n\in J} b_n e(-\varepsilon An/N)
  \operatorname{printedR}(a,1,\varepsilon An,t)\right\|^2
\le d(A)^2
\sum_{a\in\mathrm{Parameters}(N)}
\left\|\sum_{n\in J} b_n e(-\varepsilon n/N)
  \operatorname{printedR}(a,1,\varepsilon n,t)\right\|^2.
\]

两侧都对完整 native cusp 族求和。没有逐 cusp 不等式假设、`J.card`
因子、额外频率区间、假谱族，或对可能为零的 Bessel/L 值进行除法。

### 系数与 Gram

`Part3ActualContinuousCoprimeRemoval` 从当前实际 principal divisor 和
character Dirichlet-convolution 系数证明互素乘法；保留 `e|n` 的零值
gate 和负频率的 `star(χ(-1))`。各 channel 的 multiplier 对完整同一
packet 独立于 `n`，其模不超过 `d(A)`。

`Part3ActualContinuousPacketGram` 对完整角色族和完整 cusp 族证明精确
Gram 恒等式。角色正交性直接消费现有 `Part3ActualYoungFormalClass`
声明。只提取必要的两个有限投影恒等式，没有恢复历史解析 Projection
模块或历史 `OriginalData` 应用。

实际 channel 去因子经 Gram 变回 `nativeR`，再使用当前
`nativeR_eq_geometric` 与共同正因子
`‖gammaScale(1/2+it)‖²=cosh(πt)>0` 得到上述 `printedR` 结论。
`dephase` 使用原字段中的精确定义。

### 原测度与统一常数

有限 packet 的平方可积性取自原 `regularSieve` 的单点 `MemLp`
特例，再有限求和。对每个非零整数 `m` 使用
`L=|m|-1/2`，严格保留原 `Ioc L (2*L)` 下端。

连续部分先对全部 cusp 求和，再沿原 `dt/π` 和同一 `|t|≤V` 积分。
Maass 的 `1/cosh(πt)`、全纯的 `1/(2π)` 和 `k-1` 高度也全部保留。
原离散部分单独记为 `regularDiscreteMeasure`，其定义恰为原
`regularMeasure` 的 Maass 加全纯两部分。

原 `divisor_pow_subpower 2` 在固定指数 `7/32` 下给出一个统一 `D>0`。
公共 `regularPacket_of_discrete` 先选 `C=max CR D`，再量化所有谱族、
level、频率、packet、系数和高度；用原 `δ≥0` 及 `N,A≥1` 吸收到
`C*(N*A)^δ*A^(7/32)`。公共接口没有连续 packet 假设。

## 3. 原消费者及未付边界

`ContinuousPacketApplicationCheck` 是私有验收应用。它接受原显式
test/sieve、trace 等式、异常谱输入和算术数据；原 S03 剩余的
Maass＋全纯 packet 界保持显式。它用本轮结果构造原
`ClassicalInputs.regularPacket`，只把统一 packet 常数 `CR` 放大为
`CRFull`，其余原常数保持。trace 收敛继续直接消费此前已验收的
`sourceTrace_of_classical_bounds`。最后调用原
`f041RestrictedMedium_of_classical_spectral_inputs`。

实际谱族的共同绑定、完整八字段结构值和原离散 packet 外部应用仍有
未付条件。完整 F041/F043/hUpper/S1 均未闭合；原
`Above(H_N,D_N)` 有符号尾估计保持 OPEN。

本轮计入 **1 个必要稿内连续谱子项**。三个生产模块和一个私有验收模块
共同服务于这个子项，不把文件数、恢复数或编译次数算成数学增量。
新增完整冻结公式、S1 根和数值覆盖均为 **0**。

## 4. 验证与可恢复证据

最终严格编译、独立 kernel、原消费者 type/value 闭包及实际值路径见
`compile-records.json`、`kernel-records.json`、`audit-record.json`、
`ROOT_CONSUMPTION.json` 和 `src/continuous-packet-closure.json`。
`MATHEMATICAL_REVIEW.md` 保存独立语义核对；`ADMISSION.md` 说明复用选择
及成本边界；失败探针的准确日志按原次序保留。

归档含 3 个生产模块和 1 个私有应用的源码，以及实际生成的
8 个 `.olean/.ilean` 对象。源码哈希、对象哈希、命令和返回码绑定在
`source-object-manifest.json`。新目录恢复排除原新对象目录，只复用
父代已接受缓存并导入解压出的真实对象。详见 `RESTORE.md`。

### 本轮实际验收数值

- 严格编译：4/4，成功目标耗时合计 31.94 秒。
- 独立 leanchecker：4/4，耗时合计 36.55 秒。
- 原 F041 应用 type/value 审计：通过，46.28 秒。
- 闭包：91,221 个声明；type 引用 16,485，value 引用 90,396。
- 项目闭包：4,236 个声明、364 个模块；未解析引用 0。
- 公理：仅 propext、Classical.choice、Quot.sound。
- 实际消费：18 条 value 路径，14 个直接根记录。
- 7 个未改直接 project import 均绑定当前精确源码 blob 和实际对象哈希。

这里的编译耗时是最后成功目标记录，不把失败探针或审计时间隐藏进该值。
原八字段合同及原消费者源码未改；未改依赖没有重建。

### 已验证的对象归档

证明包 `f041-continuous-packet-20261208.zip` 已保存，1,943,758 字节，SHA256
`302c11e50b2543385c7c51eeaf72e47e5c3d726c597db37753493f15fdd01eab`。
新目录恢复在排除原新对象目录后返回 0，耗时 4.29 秒；8 个真实对象与
70 项 payload 的哈希均匹配。仅链接 1,161 个未改祖先文件，未重建旧库。
完整 11,958,050 字节的 project type/value 边表保存在证明包中，并由
source-object manifest 绑定；仓库保存 18 条实际关键 value 路径。
保存及恢复收据见 `ARCHIVE_AVAILABILITY.json` 和 `restore-record.json`。
