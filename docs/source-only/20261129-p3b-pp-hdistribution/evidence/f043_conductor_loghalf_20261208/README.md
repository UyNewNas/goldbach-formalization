# 主线 B：原双高余项已支付到平方根／对数导子截止

本轮只推进 S1（b=3/4）所需的原主线 B 路径。基线为
`b7d14018dc10de5f8937a43a84f0e6294fe1a0ce`，沿用 B12 已验收的
原系数、owner、符号、physical cuts、keep/tag 和参数选择顺序。

**新的实质结果：原 `Above(D_N,D_N)` 中的导子带，已支付到
`H_N=floor(sqrt(N)/log(N)^2097177)`，且已经接回原上界应用。**
完整 F043、hAbove、hUpper 和 S1 仍为 OPEN；新增闭合冻结公式数为 **0**。

## 1. 精确新增范围

令

\[
D_N=\lfloor N^{191/384}\rfloor,\quad
Q_N=\lfloor N^{3/5}\rfloor,\quad
H_N=\left\lfloor\frac{\sqrt N}{(\log N)^{2097177}}\right\rfloor.
\]

公开定理
`ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_modeHighRemainderAbove_logHalfBand_logAccuracy`
证明同一个原始 tagged mode 上

\[
\|\operatorname{Above}(D_N,D_N)-\operatorname{Above}(H_N,D_N)\|
\le C\frac{N}{(\log N)^{17}}
\]

最终成立。第一个参数是 primitive conductor 截止，第二个是 physical modulus
截止。**第二个参数始终为 D_N**。新增支付的部分准确是

\[
D_N<q\le Q_N,\qquad D_N<\operatorname{cond}(\chi)\le H_N,
\]

并保留原 cell cuts、非 eligible cell 集、实际 owner 和 active rho support。
定理在原 Row 家族中统一选常数和 eventual 阈值，再量化所有 row、owner、cap、
keep/tag；只使用原 active-modulus cap。

原证明请求任意日志精度 P 时，截止为
`floor(sqrt(N)/log(N)^(P+2097160))`。这里 P 保留的是旧接口已经使用的日志精度，
没有建立任意 cutoff API。原上界只消费 P=17。

主证明内部以已验收的幂次压对数结果证明 D_N≤H_N；这足以应用原有限 band
恒等式。源层上，`N^(1/384)/log(N)^2097177 → ∞` 还说明新增带最终非空，
但本轮没有另增公开的严格截止增长定理。

## 2. 原稿推导与复用

冻结来源为 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`
的 `paper/release-20261106/en/coefficient-appendix.tex`，blob
`10f3e2efb2074a9b97148a5151956e1d450be13f`；使用
`coef:low-rank-BV`、`coef:multiplicative-LS`、`coef:induced-characters`、
`coef:large-conductors` 中原有的乘法大筛论证。

B12 的 `highDiscrepancy_sub_norm_sum_le_four_terms` 已经独立保留 physical pool Q
和 conductor endpoint，因此直接复用；两条 inducing coprime masks、实际
alpha/beta、原 beta 的 divisor-order-11 二次矩都沿用。没有重证原有限导子拆分，
没有重审 S01–S08，也没有修改注册外部输入。

沿用原变量

\[
M=2097152,\quad T=2048e^{\mathrm{width}},\quad
U,V\ge N^a,\quad UV\le9TN,\quad a=\frac{2\zeta}{1+\kappa}>0.
\]

每壳 f 的原四项界为固定常数乘以

\[
(\log N)^{M+5}\left(
\frac{UV}{f}+U\sqrt V+V\sqrt U+f\sqrt{UV}\right).
\]

第一项继续用原下导子 D_N 的幂次余量支付；两项交叉项继续复用实际长度下界。
新增推导只改变末项的计费：令 owner 精度为 A，以

\[
f\le\frac{\sqrt N}{(\log N)^{A+M+6}}
\]

得到 `f*sqrt(UV) ≤ sqrt(9T)*N/log(N)^(A+M+6)`。乘回原日志成本、至多
`3 log N` 个导子壳，再用原至多 13 个 owners 和 `36 log(N)^2` 的 mode scalar，
取 A=P+2 即得到总指数 `P+M+8`。P=17 时为 2097177。

这是原大筛的平方根／对数截止。它不是再选一个任意的固定幂次阈值；超过 H_N
的原符号估计仍明确留作困难步骤。

## 3. 实际 consumer 与参数顺序

`UpperConductorLogHalfApplicationCheck.lean` 的私有定理
`checked_original_upper_from_logHalf_tail` 直接调用已验收 B12 的
`checked_original_upper_from_conductor_tail`，后者继续调用原
`eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above`。

新 check 与 B12 check 的完整定理头经过文本级精确对照：唯一改变是待证 hTail
中的第一个 conductor cutoff 从 D_N 换为 H_N。原 8 字段／7 常数的
`ClassicalInputs`、same-rho 的 hMajor/hDensity/hCap、历史首段条件以及所有参数
顺序均保持。

原量词仍为：对每个正 delta、widthMax，先得到同一个正 width≤widthMax，
再取常数和 eventual N，最后量化同 N 的所有实际非 Brun rows。新 band 在
剩余 tail 返回的同一 width 上使用；没有交换 width 与 N/row 的次序。

新剩余前提准确是

\[
\|\operatorname{Above}(H_N,D_N)\|
\le C_A\frac{N}{(\log N)^{17}}.
\]

**该前提尚未证明，也没有被登记为新的外部输入。** 私有 check 只是确认新增
差分确实减少原终端的未付范围，不以条件应用冒充完整上界证明。

## 4. 验收

- 一个新 production module、一个私有 application check 均通过严格 Lean 编译；
  使用 `-DElab.async=false -DwarningAsError=true`。
- 两个新模块分别通过独立 `leanchecker`。
- 新私有原上界应用的 type/value 闭包遍历 **97,357** 个声明：type refs 17,383，
  value refs 96,523，unresolved 0；公理恰为 `propext`、`Classical.choice`、`Quot.sound`。
- 闭包检查要求本轮公开 mode theorem 和 B12 private check 均被最终证明体消费，
  并确认原有限 band、实际 coefficient prefix 和原 upper terminal 的传递依赖。
- B12 八个真实 `.olean`/`.ilean` 对象逐个与接受时的 SHA256 核对一致；本轮没有
  重建旧模块。此轮独立 kernel replay 的范围是两个新增模块，不是全分支重建。

最终 production source SHA256：
`de3af7b8e8774ed96ac84dcb5748e1a9f53c9df42a83300812c7f6b38ae72146`。
私有 check SHA256：
`6c988ba599539c11ef6fd4c2c864d920b04b10d5a2e374524f7eb16f8af48e64`。

首次反馈为多余 tactic，第二次为变量加两百万的隐式规约导致 kernel recursion
限制；改用显式 `Nat.add_assoc` 后通过。没有提高内核递归限额或改变数学目标。
原反馈与最终成功日志均保留，具体命令及资源见 receipts。

## 5. 方向边界与下一项

本轮同时完成的两项有限 supplier 核对不计为证明进度：实际 Full87 tag 包含
多个 stage guards，单纯使 fine mesh 与 d.m 公度不能自动得到整盒 tag 稳定性；
旧 CausalTail 路径修改了 compact policy，density 差恒等式也不支付原 Full87 的
高导子 signed discrepancy。这些路径均未被包装成新假设或新公开 API。

| 项目 | 本轮后状态 |
| --- | --- |
| 原 D_N 至 H_N 导子带 | 编译、独立内核与实际 consumer 检查通过 |
| 原 Above(H_N,D_N) 符号尾项 | OPEN |
| actual same-spectrum binding／matching density endpoint | 沿用原未付边界 |
| 新闭合冻结公式／S1 terminal | 0 / 0 |
| 新必要数值覆盖 | 0 |
| S2、冻结稿及原输入边界 | 保留 |

下一必需数学任务是支付原 **conductor>H_N、physical q>D_N** 的 signed remainder，
保持 Full87 rho/history/owners 和原输入边界。已达到本条普通大筛步骤的自然
平方根／对数截止，不继续添加任意更近的固定幂次变体。

成本选择：直接复用已付有限 band、coefficient moment、signed pool 和 B12 upper
check，只新增实际 endpoint 计费。相比恢复不兼容的 A 联合 context、重复旧
large-sieve 供应者或新建一般接口，本轮未触发旧库重建或批量证书任务。完整
原 signed tail 的剩余成本仍未知。
