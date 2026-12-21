# F086 单式复核：ALL16 rank-one → F043 retained atlas
2026-12-21。**F086 OPEN / UNPROVED_MATH。** 仅核对原源码等式及第一处不匹配；未编译、未重放数值、未扩大研究范围。

## 可引用的精确等式（SOURCE_ONLY）

固定原 ALL16 common-beta 参数。令 $E_N$ 为真实采用的 P1E0E1 删除掩码，$\varrho$ 为 $w=N^\varrho$ 的原指数，$B$ 为原共同 attachment 参数。记 $c_N(q)=\mathrm{jointPresievedSigma}(n,N,\eta,N^\varrho,B,E_N;q)$，$Q_N=\{q\in\mathrm{jointSupport}:c_N(q)\ne0\}$。不得把 $c_N$ 换成 native sigma、上界 $|c_N|$ 或 F043 tagged 上支权重。令 $J_N$ 为原 uncut、原目标 $N$、独立单槽 $[2,N]$ 上的 primitive signed PP：

$
J_N=\sum_{q\in Q_N}c_N(q)\sum_{p\le N,\,p\text{ prime}}
\left(\mathbf1_{p\equiv N\ (q)}-\frac{\mathbf1_{(p,q)=1}}{\varphi(q)}\right).
$

这里的 uncut 指不加物理模数 $q>Q_0$ 门槛；原素数上限 $p\le N$ 仍在。它是原 li-centred AP 的 prime/product 插入项，不是把实际 li 主项差直接等同于 primitive mean。以原相同 $c_N,Q_N$、单槽常数 $1$ licence、原 trim 和按原尺度选出的 medium 门限，

$
J_N=\mathrm{Trim}
 +\sum_{j\in\mathrm{chartBank}(N,1)}
 (\mathrm{Medium}_j+\mathrm{NoMedium}_j
 -\mathrm{ProperPower}_j+\mathrm{RoughPrime}_j).
$

[原 singleton 定义与等式 L21–50](https://github.com/UyNewNas/goldbach-formalization/blob/bc8dc4503ed2885f999b6becc4f96c9de931f86c/docs/source-only/20261214-f086-long-tensor/src/ImbalancedChen/P5OriginalJointPresievedSingletonAtlas.lean#L21-L50)（blob 4a55009e104afdd58071b197c4ffa8cbb33e5ca4）。这是原有限 prime-only/HB 图册分解，不是估计。逐物理 $q$ 的有限线性展开经[采用掩码原银行 L121–154](https://github.com/UyNewNas/goldbach-formalization/blob/bc8dc4503ed2885f999b6becc4f96c9de931f86c/docs/source-only/20261214-f086-long-tensor/src/ImbalancedChen/P5OriginalJointPresievedLocalQuery.lean#L121-L154)给 `certifiedKeys` 三组原权与 `remainderRho` 非笛卡尔真补集；后一项不能删。一个**实际独立**已选中 first-Medium 纤维的测试是 $H_f(q)=\sum_y\mathrm{hbSlots}(y)\mathrm{occurrenceMode}(y)\mathrm{residueTest}(N,q,\mathrm{completeProduct}(y))$。取 $x=U V$, $A=Ux^{-\zeta}$，$U,V$ 是该纤维的两个实际 dyadic lower；$A$ 先于 $q$、gamma owner 以及保留的 Fourier 相位 $\xi$ 确定，再套[同一三卷积的局部等式 L28–77](https://github.com/UyNewNas/goldbach-formalization/blob/bc8dc4503ed2885f999b6becc4f96c9de931f86c/docs/source-only/20261214-f086-long-tensor/src/ImbalancedChen/P5OriginalJointPresievedLocalMedium.lean#L28-L77)：原 signed cell 恰等于 $(-1)^r$ 和原 HB 恢复标量的乘积，再乘 F043 owner 三重 signedError（不逐 owner 取绝对值）。其中 $B=N^{\nu_0\epsilon}$ 依 F043 条件先于 $\kappa,\mathrm{trim}$ 固定；这不改变真实掩码、原普通/W source 带或全物理模数。

## 第一处未付条件

实际 F043 的 [`exists_live_medium_atom_threshold` L37–66](https://github.com/UyNewNas/goldbach-formalization/blob/2e7509b439e5f98166a072b431036b4328fdbc29/verification/f043-v4/candidates/F043V4LiveMediumAtom.lean#L37-L66)（blob 039626426ae5c9278105d2e40bee78ed152dbd54）在 L43–50 即要求一个真实 `F : Family kStar`、同原 integerChartWeight 的非零点、completeProduct 的原 support，以及相同 firstMedium。F086 现有 rank-one `singletonUnitLicence` 只给 prime 上恒 1 的 smooth extension，原 atlas 文件 L5–8 明示它**不是**这套 ambient support/导数 licence；仅有 `p ≤ N` 离散截点并未给出可实例化的同对象 Family/occurrence dictionary。F043 [live window L6–12](https://github.com/UyNewNas/goldbach-formalization/blob/2e7509b439e5f98166a072b431036b4328fdbc29/verification/f043-v4/candidates/F043V4AllGroupLiveWindow.lean#L6-L12)也把同一处明确留给调用方。不是断言不存在这种 Family，更不是证明半素数界失败。

- **Sharp cap.** [原 trim L93–133](https://github.com/UyNewNas/goldbach-formalization/blob/bc8dc4503ed2885f999b6becc4f96c9de931f86c/docs/source-only/20261214-f086-long-tensor/src/ImbalancedChen/P5OriginalJointPresievedSmoothTrim.lean#L93-L133)的补项仅支撑于 $p\le 2N^{1-\mathrm{trim}}$，不是顶端 $p\simeq N$ 的 collar。按原硬边界调用必须找到合法 finite-cap 定理；若改变为光滑 cap，必须用同一 $c_N,E_N,N$ 证明原有号端层误差可支付。固定宽度薄层的朴素质量或底端 trim 不能代付。
- **后续并未核销。** 即使另证缺失的 Family 绑定，才可尝试 SOURCE_ONLY 的 hAdm/HeadWindow 和 [HeadWindow → uniform hSW L145–168](https://github.com/UyNewNas/goldbach-formalization/blob/2e7509b439e5f98166a072b431036b4328fdbc29/verification/f043-v4/candidates/F043V4AllGroupMediumSW.lean#L145-L168)。历史 [tagged eligible Medium L344–375](https://github.com/UyNewNas/goldbach-formalization/blob/e26103cd9bdf7b82f13f12c36c785e2d76ecde70/docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BActualTaggedRegularSum.lean#L344-L375)使用 `Row/keep/tag` 以及 `ClassicalInputs`，并不是原共同 $c_N$ 的 theorem 实例。无出处的 rho 相等不成立为推论。NoMedium 及原算术补集亦不因局部 Medium 等式而已支付。

实际入账：新已验收数学供应者 0，有限数值覆盖 0，关闭冻结公式 0。停在首个精确实例化不匹配，无进一步动作。