# 主线 B 范围与类型审查

日期：2026-12-07。性质：**source review**，审读本轮候选源码并与旧源码比较；本文不构成编译、kernel 或依赖闭包证书，这些验收由 root 单独记录。基线为 `edc0dcb35cffb8dc3da64c74e9649ccf7e8973d9`。

冻结稿 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/coefficient-appendix.tex` 已实际读到标签 **`coef:low-rank-BV`**。该引理要求两系数与求和模数无关，具有固定阶 L² 界、双边长度下界及辅助 SW。其大导子四项为 $UV/D+U\sqrt V+V\sqrt U+D\sqrt{UV}$。这里 $191/384$ 仅限制完整物理模数 $q=a\cdot q_{\rm rough}$，不限制 rough 部分或导子来代替物理模数。完整 $Q\le N^{3/5}$ 范围不能由该论证支付：末项最高可达 $Q\sqrt x\asymp N^{11/10}$，增大对数 cutoff 不能消除此项。大模数余项继续保留。

新增八模块 Energy、Prefix、Finite、Shell、Budget、Above、Subhalf、SubhalfRemainder，完成既有解析供应者在原 actual owner 上的稿内应用，没有重证或增添外部定理本体。原 $\tau^{11}$ 系数经平方使用固定除数阶 $2^{22}$，对应对数次数 $4194303$；开方成本用 $M=2097152$ 支付。shell 的 $M+5$ 次对数、shell 数的一次对数和 floor 的额外一幂，均计入 $B=P+M+7$。Prefix 保留原载体与系数，两端取整后乘积不超过 $9TN$。常数及阈值先于 row、owner 和策略量化。

LowConductor 仅抽出私有 `ownerError_le_active_pool`：同权、同两道 cut、同 cell 补集上的物理乘法单射与重索引证明被复用。原 `lowOwner_le_active_pool` 完整声明逐字保留。Above 的新增条件是 `D < a*q`；原 `rho`、符号、owner bank 及 `highCells \ physicalEligibleCells` 不变。

另四个旧模块的 diff 只含 lint 修复：ConductorPayment、ShellPayment 的未用私有参数分别改名 `_hq`、`_ha`；ShellScalar、HighGlobal 的 `field_simp … <;> ring` 改为顺序执行。无假设删除、命题类型或数学 statement 改变。

最终消费者中 `ClassicalInputs` 的完整消费参数块，以及从 `hK` 到 `inputs` 的原策略、历史与几何假设，已与旧消费者逐字比较，一致；八字段合同未改。仅固定导子指数并把余项替换为同一 Above 对象，保留 active cap 和 non-Brun 范围。精度按 owner 的 $P+16$、mode 的 $P+14$、外层的 $P$ 连接，支付原 $\log^{14}N$ 损失。

本轮完整 F 节点闭合增量 **0**，S1 roots 增量 **0**，numeric rows 增量 **0**。F043、`hUpper` 与主定理仍开放；本文不把子范围支付记为这些目标的闭合。
