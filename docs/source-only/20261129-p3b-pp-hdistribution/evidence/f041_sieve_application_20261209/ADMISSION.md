# B / F041：原 S05 三分量大筛的完整应用

日期：2026-12-09（Asia/Shanghai）。工作分支
`codex/line-b-m001-actual-s1-20261201`，基线
`80cf34446ed27ec335fb2ff7cf6e9a2370b5ea3e`。
当前目标为 S1 b=3/4 的原 F041/F043 共享路线。

## 唯一目标和边界

冻结稿 `analytic-appendix.tex` 的 `app:classical`、
`ana:regular-norm`、`ana:regular-large-sieve` 明确要求把 Drappeau
Proposition 4.7 / Pascadi Lemma H 的三个原非负谱能量转成原正测度上的
`ClassicalInputs.regularSieve`。已登记原定理本体保留为显式输入。
本轮只证明这个稿内应用，并把它送入原 F041 消费者。

原源码中的 S05 假设包含任意有限支持 J、原 k-1 截断、局部 MemLp 和
组合能量界；三个 raw 输入均不提供这些目标。本轮必须自行证明它们。
外部 raw 定理不是新 axiom，也不改名为合成后的 hSieve。
实际 M/E 谱族构造及三个 raw 源定理在该实际谱族上的共同适用性仍开放。
canonical H、native/printed 连续系数、incoming cusp 集、原符号和正测度均保持。

## 来源和最小证明路线

1. 对原 J ⊆ (L,2L] 的系数作零延拓到完整经典区间，证明有限和与平方和身份。
2. 取 K=V+1。原正规 Maass 和是完整 M+E 原能量的非负子和；H 的
   |k-1|≤V 落在 k≤K，负号 H 行按原定义为零。
3. 复用 `nativeR_eq_geometric` 与 `critical_prefactor_norm_sq`，消去连续
   native 能量里的 cosh 分母。保留所有 incoming cusps。
4. 在原 regularMeasure 下证明三分量积分身份，使用原 1/(2*pi) 与 1/pi。
5. 从原有限 Fourier/character/dilation 公式恢复必要的实际系数可测性，
   不增加自由 Measurable 或 MemLp 参数。由有限能量推出原 MemLp 子句。
6. 对全部 V≥1、L≥1/2、δ>0，选统一常数
   D=4*2^δ*(1+1/(2*pi)+1/pi)*max(C,1)，推出原 DN=DM=D 的界。
7. 实际私有消费者用该证明取代原 hSieve 参数，继续构造不变的八字段结构并
   调用 `f041RestrictedMedium_of_classical_spectral_inputs`。

## 复用与剩余成本

原 classical contract、regular packet、canonical H 与连续谱 packet、迹收敛、
Gamma 规范化及 F041 根全部复用。既有必要连续性证明只恢复被实际 S05
消费的有限部分；不导入历史文件中无关 OriginalData/removal 工程。
新代码限制为两个生产模块和一个私有消费者；已验收依赖重编数为 0。

现有缓存/项目/登记源/PaperLib 的有界复核没有找到能直接替换此完整 S05
应用的已验收供应者。完整外部谱大筛或谱基理论的重建超出当前边界；纯
标量或对角引理不能替代该应用。因此选择原完整应用，拒绝另建 S1 弱化链。
实际严格编译和独立验证耗时由机器回执记录，不预估全线完成时间。

## 验收标准

三个新目标 strict 编译；三个目标串行独立 leanchecker；完整声明 type/value
闭包；从私有 F041 消费者出发的真实 proof-value 路径；原供应者源/对象
哈希绑定；六个新 olean/ilean 对象及恢复脚本归档；新目录哈希与导入验证。
仅允许原基础公理 propext、Classical.choice、Quot.sound。

本轮进度计为一个必要的原 S05 条件应用。完整实际 S05、F041、F043、hUpper
和 S1 不因此闭合；完整原 F 与 S1 终端新增数均为 0。S2、其他线路和
G19 任务保持原边界；原八字段及 B_EXTERNAL_INPUTS.json 字节不改。
