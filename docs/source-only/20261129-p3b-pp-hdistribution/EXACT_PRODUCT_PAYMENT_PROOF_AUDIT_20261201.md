# 主线 B：原始精确乘积删除的一阶成本已统一支付

日期：2026-12-01。授权仓库 `UyNewNas/goldbach-formalization`，分支
`audit/p3b-pp-to-distribution-20261129`，本轮父提交
`79cc679b7a85c817714dabb58c7280d1a5089163`。

**本轮新增闭合 1 个稿内解析子项：Cauchy 之前，删除原始
`nm = residue` 的一阶成本，对全部实际 dyadic 分块一起给出统一幂次节省，
进而给出任意对数精度。生产节点新增闭合数为 0。**

三个新模块的八个公开定理均已通过准确源码编译、命名公理审计、目标模块内核重放及
普通 Lake 目标检查。下面区分稿内对应、证明供应、核验范围和仍开放的解析步骤。

## 1. 冻结稿与本轮精确目标

稿件固定为 `UyNewNas/chen-imbalanced-semiprimes` 的
`b09e5791235ea2249ebc100db9d728251b276efa`，文件
`paper/release-20261106/en/analytic-appendix.tex`。原始 Git blob 为
`7cf3bbb16cd8924565eb439e474e0674f04631da`，原始字节 SHA256 为
`e2d46ac61f2ae2add02a9c432bc4defec3fd3449230e586d5445a44da01d1548`。
[冻结字节](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex)
保留原文件换行，不使用旧稿或规范化后副本替代。

锁定位置是 `ana:variance` 之前关于先删除 `mn = mathfrak a` 的段落：
其一阶成本须由原始长度条件支付。上一轮已证明精确有限分解和带除数因子的预算；
本轮完成剩余的统一渐近支付。这里直接证明足以支付该步骤的**全块范数之和**，
没有把某个自由误差预算作为假设。

记 `x = a.scale = U*V`，`tau(n) = n.divisors.card`，
`E[j,k] = actualDyadicExactProductCorrection a j k`。两个索引均取
`dyadicIndexCarrier (actualProductCap a)`，保留原始
`z = x^(1/(log log x)^3)`、`y = x^(1/log log x)`、全部 gamma、
实际物理模数载体及原始有符号整数剩余类。

最终结论是：固定 `B`、`sigma > 0`、`kappa`，存在 `C > 0`，使得对每个
`c0 > 0` 和每个满足原始 `MediumAdmissible B sigma kappa c0 a` 的原子，

\[
\sum_{j,k}\|E[j,k]\|\le Cx^{1-8\sigma}.
\]

对任意实数 `A`，又存在 `x0 > 1`，先于所有 `c0` 和原子选择，使得
`x >= x0` 时

\[
\sum_{j,k}\|E[j,k]\|\le \frac{x}{(\log x)^A}.
\]

这不要求 UniformAuxiliarySW、不要求另给平滑函数预算，也不调用 E1/E2。
本轮没有单独把原稿的逐块 `Y R x^{o(1)}` 记号封装为新的定理；
计入进度的是上述对原始总误差足够的统一一阶支付。

## 2. 从原始数据到支付的证明链

### 全部物理对只计一次

`actualDyadicExactProductCorrection_sum_norm_le` 证明

\[
\sum_{j,k}\|E[j,k]\|
\le 8Q_1Q_2Q_3\,\tau(|\mathfrak a|)^{B+1}.
\]

先用已验收的 `literalLambda_sum_reindex`（取常值函数 1）和
`sum_selectedModuli_eq_lambdaFactorTuples`，把每个块的 Lambda 系数和精确还原为
其原始 `selectedModuli` 上的 `gamma2(q2)*gamma3(q3)` 和。单块范数受控于
`card(factorCarrier Q1) * card(selectedModuli[j,k]) * tau(|a|)^(B+1)`。

随后 `sum_retainedModuli_eq_sum_selectedModuli` 的常值 1 特例给出
全部 selected 载体基数之和等于 retained 载体基数。每个保留物理对只有一个
dyadic 归属；其并集包含于原始 `factorCarrier Q2 × factorCarrier Q3`。
三个已有 `factorCarrier_card_le_two_mul` 产生常数 8，因而不乘分块数量，
也没有新增分块对数损失。`exactProductMass_norm_le` 支付原始 alpha/beta 的
精确乘积质量，剩余的 `tau(|a|)^(B+1)` 保持显式。

### 原始长度与移动剩余类

`mediumAdmissible_factorProduct_le_scale_pow` 只用原始前两个长度单项式以及
`U,Q1,Q2,Q3 >= 1`。由

\[
Q_1<Ux^{-\sigma},\qquad U^2Q_2Q_3^2<x^{1-8\sigma}
\]

及 `U*Q3 >= 1` 得

\[
Q_1Q_2Q_3\le x^{1-9\sigma}.
\]

`divisor_pow_subpower` 复用 `fouvryTau_pow_le`、`fouvryTau_two`、
已有除数全矩均值及实数幂渐近，证明每个固定除数幂对所有正整数的统一 subpower 界。
`residue_divisor_pow_subpower` 进一步使用原始剩余类范围
`0 < c0*x <= |residue| <= x^(1+kappa)`。取
`K = max 1 (1+kappa)` 和 `eta = epsilon/K`，得到

\[
\tau(|\mathfrak a|)^{B+1}\le C_{B,\kappa,\varepsilon}x^\varepsilon.
\]

常数在 `sigma,c0,a` 之前选择；对 `kappa` 不附加符号条件。正的下界保证除数参数
非零。取 `epsilon = sigma` 后，总量界成为 `C*x^(1-8*sigma)`。
Mathlib 的 `isLittleO_log_rpow_rpow_atTop` 再支付任意固定的对数幂。

三个私有 subpower helper 是此前已验收供应者中的最小证明抽取，不另计稿内进展。
直接导入已有公开点态模块会引入尚未验收的 Weil/completion 或 dispersion 链；
抽取的来源、哈希和量词审计见
[除数支付来源记录](evidence/exact_product_payment_20261201/residue_subpower_provenance.md)。

### 回到原始 signedError

`signedError_sub_tail_sub_deleted_sum_norm_le` 复用上一轮的
`signedError_eq_smoothTail_add_deleted_blocks`，对同一原子证明

\[
\left\|\mathrm{signedError}
 -\mathrm{smoothTailSignedError}
 -\sum_{j,k}\mathrm{actualDyadicDeletedSignedBlock}(j,k)\right\|
 \le \frac{x}{(\log x)^A}.
\]

扣除的是原始 smooth-tail 精确补集与完整的有符号删除后块之和；
两者均没有被替换成新参数。等式消去后正好是 `sum E[j,k]`，
由范数三角不等式接入刚证明的全块范数和。此处没有估计 smooth tail 本身，
也没有估计删除后分块的色散主项。

## 3. 编译、公理、重放及证据完整性

<!-- MODULE_TABLE_START -->
| 模块 | 公开定理 | 源码 SHA256 前缀 | P2 成功作业 | 四项门槛 |
|---|---:|---|---|---|
| [P3BM001ExactProductPartition](ImbalancedChen/P3BM001ExactProductPartition.lean) | 1 | `2483dafd7e8179d6` | `96fce3c6dfc442bab609de2a4eaac172` | [通过](evidence/exact_product_payment_20261201/partition_r1/receipt.json) |
| [P3BM001ResidueSubpower](ImbalancedChen/P3BM001ResidueSubpower.lean) | 3 | `f00e97ecc3429679` | `76afdfc0e2424a8b93d6c8fed5a7ea6b` | [通过](evidence/exact_product_payment_20261201/residue_r2/receipt.json) |
| [P3BM001ExactProductPayment](ImbalancedChen/P3BM001ExactProductPayment.lean) | 4 | `98922e81ff4f8c86` | `22520f372cf14a818c7f33998fcc9f0e` | [通过](evidence/exact_product_payment_20261201/payment_r1/receipt.json) |
<!-- MODULE_TABLE_END -->

八个公开定理仅依赖允许的 `propext`、`Classical.choice`、`Quot.sound`。
准确新源码无 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe`。
Payment 模块有一条无害的 `unnecessarySeqFocus` 风格警告；其已验收源码保持冻结。

所有目标实际执行了以下四项门槛（`M` 为表中模块）：

```text
lean -j2 -M12000 -o .lake/build/lib/lean/ImbalancedChen/M.olean ImbalancedChen/M.lean
lean -j2 -M12000 Audit_BPayment_M.lean       # 全部公开声明的 #print axioms
leanchecker --verbose ImbalancedChen.M
lake env lean -j2 -M12000 ImbalancedChen/M.lean
```

Lean 固定为 `4.33.0-rc1`，编译器提交
`62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib 固定为
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；goldbach 依赖固定为
`09b97db5764ade1246bfb77206baa1b124760958`。
P2 编译工作树的 Git HEAD 是 `94790d4bedaccb85871c25a774d13d35d1a30a1f`；
其准确源码 overlay 由已验收源/对象哈希和历史凭据绑定到本轮分支基线 `79cc679`。
本轮接受的是这三个准确目标及其命名依赖审计，**不是对分支整仓做 fresh 重建**。
`leanchecker` 范围为固定 imports 上的目标模块重放，未使用 `--fresh`。

只读环境检查核对 27 个此前接受的当前目标/供应者源码、24 个对应对象，另核对
177 个历史源码快照和 77 个历史主对象。总计 204 个源码路径和 101 个主对象路径的
哈希匹配不等于本轮新编译了 204 个模块。历史仅有源码的记录明确标为 HASH_ONLY；
环境检查新增内核重放数为 0。

原有 `Part3ComplexDispersion` 依赖继续使用上一轮已核验的审计副本，
与仓库规范文件只差末尾一个 LF；证明体相同。本轮没有重新编译该供应者或修改生产文件，
来源绑定沿用
[既有准确字节记录](evidence/actual_cauchy_20261201/dependency_source_binding.json)。

失败记录完整保留：Residue 第一候选仅在自然数侧条件 `1 <= 2^r` 的 `positivity`
调用失败；第二候选换为已有 `one_le_pow₀` 后四门通过。Partition 与 Payment
均首候选通过。没有替换已编译数学结论或隐藏失败日志。

独立本地复核重新检查准确源快照、源码/对象记录、全部 stage 日志哈希、命名公理输出、
远程作业终态以及父环境/新模块依赖凭据。见
[独立证据复核](evidence/exact_product_payment_20261201/root_receipt_integrity.json)、
[核验交接](evidence/exact_product_payment_20261201/verifier_handoff.json) 和
[完整清单](EXACT_PRODUCT_PAYMENT_SOURCE_MANIFEST_20261201.json)。

## 4. 进度边界与下一个精确缺口

本轮关闭的是原始精确乘积删除的**线性一阶渐近支付**，并接回原始 signedError。
上一轮 Cauchy/有限方差、之前的主方差界均不重复计数。

`ana:mean`、`ana:cross`、平方之后 S3 的 clean-set 删除与恢复、
实际 Poisson/CRT 非零频率和 E1/E2 仍开放。smooth-tail 支付、实际 HB 族
UniformAuxiliarySW 的完整冷依赖链、M001/F041/F042/F043、hUpper/hLower 亦未闭合。
特别是，这次一阶删除成本不能替代平方后恢复项。

下一步锁定原始 `ana:mean`：从实际 S1 的对偶和展开，实例化固定 psi 的平滑互素计数，
并支付带原始 Lambda/totient 权重的误差和。只读复用审计已找到
`ImbalancedChen.Part3.smoothProfile_primitiveMean_norm_le`
（`Part3TwoLongSmooth.lean`）这一标量供应者；它要求正模数和尺度、Schwartz profile、
负轴消失、完整有限支持以及统一的二次 Fourier 衰减。
须在实际模数 `ell*r*s`、实际 psi 与实际 `smoothMajorantCarrier` 上证明这些前提，
再完成 `U^2*(log x)^C/Y` 的权重求和。现有 E4 谱均值和外层光滑权重的互素消去
不是该 S1 结论。

另已定位 `Part3GevreyCutoff` 的固定 cutoff、精确 `[1/2,5/2]` 支持与 Schwartz
实现，作为同一平滑函数的候选供应者；本轮仅检查其源码，尚未编译验收。
该模块的阶四导数估计和单独的 log-fifth Fourier-tail 结论，不能表述为已经证明
原稿字面的 Gevrey-2 导数条件。历史 `GramRestoration` 同样仅有源码快照匹配记录，
仍需核验后才能作为下一步的已验收输入。

这项只读审计及精确缺口见
[下一步 mean 供应审计](evidence/exact_product_payment_20261201/next_mean_supplier_audit.md)。
它未计入本轮编译或闭合数。所有新增源码与证据保留在授权 source-only 目录，
不改生产状态或看板颜色。
