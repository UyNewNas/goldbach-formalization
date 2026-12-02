# 主线 C：原始完整起点基线进入同一对实际物理系数

日期：2026-12-02。父提交：`b6a454b7e12d9b3bb4834a3e9c4abec455c1cb0f`。
分支：`codex/mainline-c-f072-20261201`。

**本轮闭合了一个真实的必要祖先：普通起点、原完整历史的六项收益及原恢复项，能够共同供给同一对实际物理下筛系数。原 F089 的完整 \(C_{K_0}\) 与 S1 的最终 `hLower` 仍未闭合。**

## 校准目标与本轮准入

原冻结 F089 保持为

\[
C_{K_0}=C_{11}+P+\frac14\left[
 B_{\rm ord}-H_{\rm rem}
 +\sum_{r=3}^{5}(3I_r(a_s)+I_r(h_s))+T_{h_s}\right],
 \qquad K_0=6.7619.
\]

原第三／第四层 cap 逼近、六项固定策略 \(N\)-极限及原恢复证书全部复用。
本轮没有创建另一套同功能逼近框架，没有把自由行库或定义出来的数值常量当作实际历史策略。

| 准入项 | 本轮实际内容 |
| --- | --- |
| 原稿消费者 | F089 的完整起点密度，及 S1 \(b=3/4\) 所需的较弱同策略下界 |
| 开始前的阻塞 | 六项完整积分与同 \(\rho\) 恢复项已有消费者，但尚未连回无缓冲的实际普通起点，并共同交给实际物理系数 |
| 本轮闭合的边 | 原普通根＋原六项历史积分＋原恢复积分 → 同一对实际 raw 起点 → 同一对实际物理系数 |
| 结束后的阻塞 | 实际定向数值供应者、完整十一项有符号计数装配、同系数 signed PP、最终 `hLower` |
| 验收单位 | 1 个必要祖先；不把辅助声明、编译任务或重复回放作为 F 公式闭合数 |
| 原冻结公式闭合增量 | 0 |
| S1 终端闭合增量 | 0 |
| 新数值格／六项数值证书增量 | 0 |

S1 使用已授权的 \(b=3/4\)、候选 \(K_1=6.761766<6.761767\)，根项成本仍保守按 \(K_0\)。
本轮不计成本反馈、配对或后续表增量信用。S1 较弱消费者单独记账，不修改原 F089。

## 已编译的数学出口

记

\[
O_0=3\frac4{a_s}\bar f(\nu/a_s)+\frac4{h_s}\bar f(\nu/h_s),\quad
\nu=\frac{249}{448},\quad a_s=\frac{417}{5000},\quad h_s=\frac{19}{125},
\]
\[
G=\sum_{r=3}^{5}\bigl(3I_r(a_s)+I_r(h_s)\bigr),\qquad
\mathcal B_{\rm start}=O_0+G+T_{h_s}.
\]

这里 \(T_{h_s}\) 是原 `sourceBank` 上的实际恢复积分之和。
这些是 grouped-start 单位；转入 F089 账本时的 \(1/4\) 不在本定理中提前施加。

[主出口源码](../../../ImbalancedChen/P5OriginalLowerSourceFullBaseline.lean) 中的
`exists_originalLowerSource_full_baseline_physical` 证明：
对任意 \(\delta>0\) 与 beta 小参数上界，存在共同有限策略参数、同一个 beta 参数、
同一个舍入步长与一个共同 \(N_0\)，使所有充分大的偶数 \(N\) 都满足

\[
(\mathcal B_{\rm start}-\delta)\frac{C(N)}{\log N}
 \le 3D_A(N)+D_H(N).
\]

\(D_A,D_H\) 是结论中逐字构造的两组 `physicalDensitySum`，分别来自实际
`originalLowerSourceTable` 与实际 `sourceBankRestoredPolicyFromTable`。
同一结论还给出：

- 两组实际系数的 divisor-sum minorant；
- 两组系数逐点绝对值不超过 \(1\)；
- 两组系数的严格支撑 \(q<N^{299/500}\)；
- 对完全相同的 \(D_A,D_H\) 和相同 \(N_0\)，S1 较弱下界
  \[
  \left(O_0+I_3(h_s)+\frac{5900940623085383187303}{2^{80}}-\delta\right)
    \frac{C(N)}{\log N}
  \le 3D_A(N)+D_H(N).
  \]

最后一个下界通过其余五项实际完整历史积分非负及既有恢复证书推出。
它不删除策略中的动作，不换用另一组物理系数，也不以新的积分数值前提充当证明。

### 参数与误差次序

统一 beta 小参数先由对有限策略一致的已有余量定理选出。
随后先固定普通根连续性半径与原恢复箱的历史 \(\rho\) 上限，再调用已验收的共同完整积分消费者，
选择同一 cutoff、mesh、buffer 与 \(\rho\)。
舍入步长在两份实际系数上共同选择，最后才取得共同的大 \(N\) 阈值。

raw 基线逼近使用 \(\delta/2\)，beta 与舍入交接合计使用另外 \(\delta/2\)。
普通起点的 \(\rho\) 缓冲通过真实连续下筛因子的连续性消去。
整个结论保留原 \(3:1\) 权重与实际历史，未交换不被既有证明允许的极限顺序。

### 文件职责

| 文件 | 必要职责 |
| --- | --- |
| [P5OriginalLowerGainFullLimit](../../../ImbalancedChen/P5OriginalLowerGainFullLimit.lean) | 仅新增三条完整积分非负推论；已验收逼近与极限证明不重写 |
| [P5OriginalLowerGainRawLimit](../../../ImbalancedChen/P5OriginalLowerGainRawLimit.lean) | 将既有原普通根极限、六项收益极限和同 \(\rho\) 恢复项接为同策略 raw 起点极限 |
| [P5OriginalLowerGainBaseline](../../../ImbalancedChen/P5OriginalLowerGainBaseline.lean) | 回到无缓冲原普通根，提供完整 raw 基线与合法 S1 非负裁剪 |
| [P5OriginalLowerSourceCommonPhysical](../../../ImbalancedChen/P5OriginalLowerSourceCommonPhysical.lean) | 两个实际起点共用 beta、舍入步长和阈值，支付原权重下的误差 |
| [P5OriginalLowerSourceFullBaseline](../../../ImbalancedChen/P5OriginalLowerSourceFullBaseline.lean) | 完整起点基线与 S1 下界同时进入同一对实际物理系数 |

已有 `P5OriginalLowerGainFullRestore` 源码不变，仅随修改后的依赖重新编译与回放。

## 严格验证与证据边界

- Lean `4.33.0-rc1`，提交 `62eed1db4d67327ec8120be05f1a1b0847d74561`。
- Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
- Goldbach package `09b97db5764ade1246bfb77206baa1b124760958`。
- 六个本轮直接目标通过 `warningAsError=true`、`autoImplicit=false` 的严格编译。
- 十个公开出口通过完整类型实例检查；十次传递 `#print axioms` 均只有
  `propext`、`Classical.choice`、`Quot.sound`。
- 14 个不同模块通过独立 `leanchecker`；最后一次源码对象对齐后，主出口再次回放通过。
- 最终实际 type/proof 声明图包含 19,186 个项目／Goldbach 声明、586 个模块。
  type 常量与 proof 常量分开记录，不用 `import` 列表代替证明依赖。
- 图中 336 个 `ImbalancedChen` 模块全部完成源码绑定：
  217 个绑定原分支或本提交源码 Git blob，119 个生成模块的源码与对象哈希同时匹配既有 F073 checkpoint。
- 复用的 F073 checkpoint 内 119 份 receipt 指纹、119 份 receipt 文件哈希、1,728 条直接 receipt 边一致。
  既有恢复数值覆盖未增加，不重复计数。

本轮使用经过绑定的已有依赖对象，没有从零重建整个仓库、Mathlib 或 Goldbach package；
本报告不声称完整仓库 CI 已运行。具体对象哈希、源码哈希、回放记录与图在本目录证据文件中。

### 三份旧依赖的最小兼容修正

源码绑定发现三份原 C 源码需要 proof-only elaboration/linter 修正：
`P1ActualUpperClosedParameterUniformity`、
`P1HistoricalFifthJointIntegralSign`、
`P2LowerCapPlanIntegerRetention`。

修正包括显式展开已有集合成员条件／own-cube 重叠、使用当前 Set API、
删除不可达 tactic，以及显式使用原已有的 `hpos`。
独立源码审查核对了 58 个公开声明：声明头逐字节相同，全部定义和结构体正文相同。
没有增删前提、数学定义、cap、积分域或原符号；三份都在当前源码上严格编译和内核回放。
另有五份字节／路径需要重新绑定的依赖直接使用未修改的原 Git 源码重建。
这些兼容工作不记为新数学闭合。

## S1 预算裁剪及原 F089 的验收边界

第一阶段目标为 \(b=3/4\)。本轮保留原始完整历史策略，复用已认证的恢复下界

\[
T_{\rm floor}=\frac{5900940623085383187303}{2^{80}}.
\]

**在原十一项根的实际定向端点得到供应的前提下**，只需再证明同一完整历史的
\(I_3(h_s)\ge3/32\)，即可采用下列保守 S1 数值候选：

\[
C_{11}+\frac14\left(B_{\rm ord}-H_{\rm rem}+\frac3{32}+T_{\rm floor}\right)
-2B_{\rm base}
\approx1.9463409398482818>c_1=1.946.
\]

精确有理余量为

\[
\frac{935181812596377591035406279600907433824013}
{2742952509978644604793778369418231808000000000}>0.
\]

该计算直接使用原保存端点与两份独立预算，不依赖尚未证明的 \(R_{\rm base}\)。
本轮已证明其余五项历史积分对**同一实际完整策略**非负；
`ordinary_third_restore_le_full_baseline` 因而可以合法不计它们的正信用。
本候选也不计优先细分、后续表增量、成本反馈及配对收益。负费用及其完整覆盖仍须全部保留。
上述余量不自动支付任何尚未核定的根端点偏差。

**\(I_3(h_s)\ge3/32\) 仍是未证明的数值积分前提。**
本轮完成的是普通起点、完整历史收益与同 \(\rho\) 恢复项到实际 raw 密度、再到共同物理下筛系数的连接。
它没有给出这个数值积分下界，也没有消除原第六项 \(L_6/Y_6\) 的实际供应者、其余根项的定向估计或同一系数的 signed PP 义务。
`savedL6` 的数值定义不能替代实际第六项积分或计数下界。

原 F089 仍严格按用户指定的三个终端检查验收：

| 终端检查 | 当前真实边界 |
| --- | --- |
| 六项积分属于同一认证完整历史，并继承原 parent cap 与原数值证书 | **OPEN**。完整历史、继承 cap、共同参数及六项极限复用既有证明；本轮补入真实完整起点密度并证明合法非负裁剪。原六项数值端点尚未全部连接，S1 的 \(3/32\) 下界也尚未证明。 |
| 与 \(C_{11},P,B_{\rm ord},H_{\rm rem},T_{h_s}\) 保持原符号、预算及取极限次序 | **OPEN**。起点部分保持原 \(3:1\) 权重、同一 \(\rho\) 及先选有限参数再令 \(N\to\infty\) 的顺序；原完整十一项实际供应与最终有符号账本尚未装配完毕。S1 裁剪单独记账，不改原 F089。 |
| 严格建立原 \(K_0=6.7619\) 的 \(C_{K_0}\) 基线，供 F090 使用 | **OPEN**。本轮未向 F090 提供原始精确基线；S1 的真实 `hLower` 同样未闭合。 |

本轮该预算裁剪新增数值格 **0**；S1 终端闭合 **0**；原冻结 F089 闭合 **0**。
已认证恢复数据只作复用，不重复计入数值覆盖，也不重证六项极限。

## 后续最小工作

下一条 S1 数值边是对已有实际完整历史积分证明 \(I_3(h_s)\ge3/32\)，
复用现有实际连续上筛因子解释器和有向有理包围，不再建立第三／第四层逼近框架。
与此同时，原十一项账本必须供应实际根项和负费用，尤其不能用 `savedL6` 定义代替原第六项的实际供应者。
signed PP 必须作用于这里已经固定的同一对物理系数，之后才可闭合真正的 `hLower` 并交给终端。

## 证据索引

- [精确类型与声明图生成器](F089S1BaselineAudit.lean)
- [编译、公理输出](s1-audit.log)
- [实际声明图（gzip）](s1-declaration-dag.json.gz)
- [全部项目源码／对象绑定](s1-source-bindings.json)
- [独立内核回放](s1-kernel-replay.json)
- [最终单对象重建、复审与主出口回放](s1-final-object-rebind.json)
- [旧依赖兼容修正编译](s1-provider-rebuild.json)
- [验收记录](receipt.json)
- [S1 精确预算审计](../20261202-s1-c-budget/README.md)

