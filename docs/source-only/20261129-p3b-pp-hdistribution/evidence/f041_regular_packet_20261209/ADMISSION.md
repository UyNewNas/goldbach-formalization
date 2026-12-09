# B / S03 原 regular packet 合并：准入

日期 2026-12-09（Asia/Shanghai）；基线
`235fefcc2d50d7fd536f92e18cf7e179d010798d`，原授权 B 分支，905 个生产文件。
当前目标仍为 S1 b=3/4 的原 F041/F043 共同路线；S2 冻结。

## 唯一准入目标

冻结稿 `analytic-appendix.tex` 的 `ana:packet-coefficient`、
`ana:regular-norm` 和 964–982 行在同一 packet 上汇总 Maass、全纯和连续谱。
已验收 canonical H cutoff 界与原连续谱界都存在，但原消费者仍输入整个
M+H 相对能量界。本轮只完成原正测度下的 M+H 汇总及其统一常数接线，
实际填入原 `ClassicalInputs.regularPacket` 并调用原 F041 根。

生产主定理 `regularPacket_of_maass` 保留原 Maass 分量、原 H 旧空间／
归一化 dilation／基展开／ABL Fourier 恒等式的低层适用条件，以及原
regularSieve 的 MemLp 子句。它不输入 H 目标能量、整个 M+H 能量、自由
行匹配、额外可积性或完整 ClassicalInputs。

## 常数与对象约束

固定 `Xi0 : ℝ≥0`、原 `CM : ℝ≥0` 和 `δ>0`，H 的原始系数界为
`‖ξ‖ ≤ Xi0 * N^(δ/4)`。本轮不要求跨全部 level 的绝对 Xi 界。
以 `Xi_N = Xi0*N^(δ/4)` 调用原 H cutoff 定理；复用
`divisor_pow_subpower 3`（指数 δ/2）和次数 2（指数 δ），得
`Xi_N²*d(N)³*d(A)² ≤ CH*(N*A)^δ`。先取 `CD=max CM CH`，再由原
`regularPacket_of_discrete` 选最终 C；全部常数在 level、基、weight、
cutoff、A、J、b 和符号之前固定。

原 canonical `HolomorphicIndex/holomorphicWeight/holomorphicRow`、完整
Petersson 基、两观察 cusp、dephase、两符号、同一有限支持与系数、原
`1/cosh(pi*t)`、`1/(2*pi)`、`dt/pi`、`A^(7/32)` 全部保留。
通过现成 `regularPacket_memLp_of_sieve` 取得正测度上的 norm-square
可积性，用 `Measure.restrict_add` 和 `integral_add_measure` 汇总。

## 剩余成本比较

直接复用现有 H cutoff、连续 packet、divisor subpower 和原 F041 消费者，
只需一个生产模块和一个私有实际应用。父 overlay 的五项直接对象已实查，
Lean/Mathlib 版本不变，预计旧依赖重编 0。恢复／重证 H 基、绝对收敛、
约数一般定理或外部 ABL/Maass 本体均无必要。S08 备选有界审查未找到
新的可调用 raw uniform transform 供应，不能通过包装去掉缺口，故不准入。

## 验收与未付边界

精确源码 strict、两个目标独立 leanchecker、完整 type/value 闭包、
真实 value-only 有序消费路径、源／对象绑定、四个真实新对象归档和新目录
恢复。新 H 与连续供应必须从实际 F041 私有应用的证明值可达；不通过
无用 `have` 或类型参数强塞路径。相同根失败两次先做缩小诊断。

原统一 H 经典实例和 Maass 分量仍显式未付；其他原字段、原 Above signed
tail 与 hUpper 仍开放。本轮只付必要的合并推导，完整 F041/F043/hUpper/S1
与数值覆盖增量均为 0。原八字段及 `B_EXTERNAL_INPUTS.json` 原字节不变。
