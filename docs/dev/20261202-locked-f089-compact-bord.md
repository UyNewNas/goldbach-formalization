# F089：共同历史紧域积分与原始 B_ord 下界

## 本轮验收

已验收两个必要供应者：真实共同有限历史的紧域积分逼近，以及原 B_ord 的实际筛函数下界。新增完整锁定 F 公式闭合数为 **0**；F089 和交给 F090 的实际 C_K0 基线均保持 **OPEN**。

基底提交：ecf54934b552f0f52c867b374bf5d7a4406d8b35。工作分支：codex/mainline-c-f072-20261201。日期：2026-12-02。

严格保持校准后的公式：

\[
C_{K_0}=C_{11}+P+\frac14\left[B_{\rm ord}-H_{\rm rem}
+\sum_{r=3}^{5}\{3I_r(a_s)+I_r(h_s)\}+T_{h_s}\right],
\qquad K_0=6.7619.
\]

原始来源是 [冻结数值附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex) 与 [共同有限历史逼近证明](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/proof-library/source/lower-start-joint-finite-approximation.tex)。源文件的固定 blob、工具链与目标源码哈希均记入本轮回执。

## 1. 同一真实有限策略接入六项紧域积分

新增 [P5OriginalLowerGainCompactLimit.lean](../../ImbalancedChen/P5OriginalLowerGainCompactLimit.lean)。主要消费出口是 ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_originalLowerGain_common_compact_limit。

对原 first/second 起点的两个 CompactStart 和任意正 eta，定理选出同一个有限 m、正有理 e 和正 rho；两起点的 mesh 均小于 e/10，rho 不超过 1/2500。该有限策略的完整 3+1 加权积分，与相同原历史的理想紧域积分相差小于 eta，同时具备原 actualLowerStageGain 的固定策略 N 极限。

存在性实际使用

\[m_n=25000(n+1),\qquad e_n=\rho_n=\frac{1}{2500(n+1)}.\]

先选择并冻结一个 n，随后才调用既有的 tendsto_actualLowerStageGain_grouped_normalized。有限策略不随算术 N 变化，也没有交换两种极限。

三个秩的实际历史均保留：第三层的原 baseline 准入门；第四层继承完整第三层 cap；第五层使用完整第四层 parent cap，并保留第三层历史门。奇数层是上筛 parent 减 child，第四层是下筛 child 减 parent。a_s 侧的三项整体乘 3，h_s 侧乘 1，尚未施加 F089 外部的 1/4。

证明直接复用 lowerGainThree_ideal_enclosure、lowerGainThreeNew_le_ideal、lowerGainFourOld_ideal_enclosure、lowerGainFour_ideal_enclosure 和 tendsto_lowerGain_joint_caps。现有第三/第四层逼近与六项固定策略 N 极限没有重写。新增的私有逐点核与支配收敛步骤只用于这个实际积分消费者。

公开积分定义在奇数层使用原 lowerGainPlusProfile；连续延拓仅用于内部连续性与支配收敛证明。三个逐层积分极限、一个共同加权积分极限以及最终有限策略存在性出口全部经过精确类型核验。

本结果的范围是固定正 cutoff。Sa.epsilon、Sh.epsilon 可各自固定；需要共同 epsilon 的消费者可实例化同一个值。eta 属于完整 3+1 加权增益单位，进入 F089 后对应 eta/4。此处没有证明去 cutoff，也没有认领六项原数值证书、有限原子分布估计或最终计数下界。

## 2. 原 B_ord 的实际函数下界

新增 [P5OriginalOrdinaryStartBound.lean](../../ImbalancedChen/P5OriginalOrdinaryStartBound.lean)。出口 ImbalancedChen.P5OriginalOrdinaryStartBound.original_ordinaryStartChange_le_Bord 是无前提的闭合命题，直接证明

\[
-\frac{141178561378510030798830300751831}{2596148429267413814265248164610048}
\le \frac4h\bar f(\nu/h)
-4\left[(1/h+1)\bar f((1+h)/(2h))-\bar f(249/50)\right],
\quad \nu=249/448,\ h=19/125.
\]

Lean 结论逐字使用现有 ordinaryStartChange 和真实 thirdTailLowerFactor。三个实际参数是 31125/8512、72/19 和 249/50；负的中间项使用上界，两个正项使用下界。原预算、归一化和符号均未变化。

新数值步骤只解决真实 lower(249/50) 所需的精度。令 u(z)=(3-z)/(1-z)，A(z)=H(u(z))-1，C(z)=L(u(z)+1)-log(u(z))，其中 L、H 是现有真实耦合筛函数的归一化分子。由既有 hasDerivAt_H_tail 和 hasDerivAt_L 推出

\[
A'(z)=\frac{\log((1+z)/(1-z))}{1-z},\qquad
C'(z)=\frac{2A(z)}{(1-z)(3-z)}.
\]

两个显式 24 阶多项式的有限残差恒等式给出下界。闭区间上使用连续性，导数仅在内部使用；z=0 只使用 H(3)=1、L(4)=log 3。随后在 z=49/149 取值，结合现有三个 log_bounds 32 有向界，内核直接核验其支付原 ordinaryStartChange 下端点。没有引入下一节点值、积分值或最终预算假设。

补充的独立有理算术记录见 [数值核对](20261202-locked-f089-compact-bord-numerics.json)。采用的有限下界向下舍入到 2^-112 后，相对原下端点仍有 1215047666359860288200 / 2^112 的正余量，约 2.3400966845e-13。该显示余量是补充算术记录；正式 Lean 接受依据是实际函数不等式及其内核回放。原独立 Python producer 不在已读取的紧凑包内，本轮没有声称读取或复跑该脚本。

## 3. 源码与验收证据

Lean 固定为 4.33.0-rc1，Mathlib 固定为 e4c91783ca8e6a7c693ae624ade32fd22d4e43c1。目标编译使用 -j1 -M14000 -DwarningAsError=true -DautoImplicit=false。

| 最终有效验收 | 退出码 | 秒 |
| --- | ---: | ---: |
| 原 B_ord 新目标严格编译 | 0 | 16.045 |
| P1FourthNearOneKernel 依赖源码对齐后严格编译 | 0 | 5.645 |
| 紧域积分新目标在对齐后严格编译 | 0 | 11.984 |
| 六个公开出口的精确类型及公理检查 | 0 | 6.532 |
| P1FourthNearOneKernel 独立内核回放 | 0 | 6.243 |
| 紧域积分目标独立内核回放 | 0 | 8.605 |
| 原 B_ord 目标独立内核回放 | 0 | 6.422 |

六个新公开出口的传递公理并集只有 propext、Classical.choice、Quot.sound；没有新增公理、sorry、admit、native_decide 或 unsafe。源码文本筛查与内核证据分别记录，不以文本筛查代替依赖审计。

最后的供应者源码核对发现，P1FourthNearOneKernel 的既有缓存来自已经存在的 proof-only 兼容修复版。此次将这些证明写法修复同步到当前 C 源码，保留所有定义、声明类型与数学内容，然后重新编译依赖及紧域目标、重新检查精确类型并分别回放。只修改原供应者，不新增同功能包装。该依赖的原 blob、缓存来源 blob、对齐后 blob 和对象哈希都保存在回执中。

核验范围为两个新目标、一个实际依赖修复、12 个选定供应者的源码/对象记录，以及三个目标的独立内核回放；不是全仓库重建或所有导入的逐个回放。

- [机器回执](20261202-locked-f089-compact-bord-receipt.json)
- [精确类型与公理审计源码](20261202-locked-f089-compact-bord-audit.lean)
- [实际验证日志](20261202-locked-f089-compact-bord-verification.log)

## 三个终端检查与本轮 delta

| F089 终检 / 实际消费者 | 本轮之前的必要缺口 | 本轮已验收进展 | 仍须完成 |
| --- | --- | --- | --- |
| 1：六积分属于同一原始完整历史 | 已有 cap 夹逼与固定策略 N 极限，缺共同实际紧域积分传递 | 同一 m/e/rho 的 3+1 紧域积分收敛，策略先于 N | 去 cutoff，或实证原证书的共同正支撑；完整六套数据、parent cap、替换及不交累加规则的实际适用性 |
| 2：原始有号预算组合 | H_rem 已验收，原 B_ord 实际函数下端点仍缺 | 原 B_ord 无前提下界；直接复用前轮 H_rem | C11、P、T_hs 的实际连接，以及原符号、预算和算术适用性下的最终组合 |
| 3：实际 C_K0 基线交给 F090 | 基线仍缺 | 上述两个必要祖先已供应 | 完整 F089 基线仍 OPEN，F090 不能据此认领实际输入 |

新认证数值覆盖：B_ord 的一个原实际组合下端点，其中 249/50 的尖锐实际下筛界为新补；六套历史积分证书新增独立行/格覆盖数为 **0**。新增完整 F 公式闭合数为 **0**。

下一处分析缺口无需重证筛函数二次衰减。当前 [ActualSieveGapTailBounds.lean](../../ImbalancedChen/ActualSieveGapTailBounds.lean) 已有 actualSieveGap_normalized_le_three_div_sq 和 tendsto_mul_log_div_pow_zero；必须把它们真正应用到原三种核及有序尾积分，再接完整证书。若改用有限正支撑子域，仍须从原数据证明每一选中域的正下端点、完整历史适用性与保存总数；现有非负子域比较本身并不证明这些事实。上述下一步没有在本轮认领为已证明。

