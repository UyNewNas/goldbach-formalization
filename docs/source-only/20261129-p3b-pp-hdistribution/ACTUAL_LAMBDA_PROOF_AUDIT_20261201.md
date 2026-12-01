# 主线 B：实际 Lambda 分块与主方差接线（2026-12-01）

## 验收结论

本轮接续 `825c03f5bd1e2cdb64b6f04981ff9c691a3e6819` 的固定支撑主方差估计，完成了
**原 signedError 到实际平滑尾项及全部无重计 Lambda 块的有限恒等式**，并将主方差估计
应用到这些实际保留块。最终估计不再要求调用者另给分块占用、平滑尺度上界、粗变量上界
或 `Y/2 <= qd <= floor(8Y)` 等几何前提。

同时补齐冻结稿 `ana:Lambda` 的精确系数界 `norm Lambda(d,r) <= tau(d*r)`。
它使用刚证明的平滑／粗拆分唯一性，不需要平方自由假设。

进展按稿内目标计数：**新增 1 个 `ana:Lambda` 构造及实际有限分解子项**。
精确系数界属于同一子项；上一轮已经验收的主方差公式本轮完成实际支撑与几何实例化，
不再次计为新的稿内公式。**生产节点关闭数为 0，完整 M001、F041/F042/F043、hUpper 均未关闭。**

## 固定来源和工作范围

- 形式化基线：`UyNewNas/goldbach-formalization@825c03f5bd1e2cdb64b6f04981ff9c691a3e6819`。
- 工作分支：`audit/p3b-pp-to-distribution-20261129`，仍是 [Draft PR #16](https://github.com/UyNewNas/goldbach-formalization/pull/16)。
- 冻结稿：`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
  [analytic-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，
  blob `7cf3bbb16cd8924565eb439e474e0674f04631da`。
- 对齐内容：`ana:Lambda` 前的平滑／粗拆分及截断、`ana:Lambda`、其后的实际分块、
  `ana:dispersion-lengths` 中本次使用的尺度门槛，以及 `ana:principal-variance` 的既有估计。
- 新数学源码全部位于当前 PR 的 `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/`。
  生产源码、工具链、看板状态均未修改。

## 1. 拆分采用原稿端点并保留全部素数幂

对每个正整数 \(q\)，定义

\[
 s_z(q)=\prod_{\substack{p\mid q\\p\le z}}p^{v_p(q)},\qquad
 u_z(q)=\prod_{\substack{p\mid q\\p>z}}p^{v_p(q)}.
\]

`P3BM001SmoothRoughSplit` 证明 \(s_z(q)u_z(q)=q\)，两个因子均为正，
平滑因子的所有素除数满足 \(p\le z\)，粗因子的所有素除数满足 \(p>z\)，且满足这些条件的
因子对唯一。`canonical_split_eq` 把任何占用的合法因子对识别为这个实际素数幂构造。

检索到的历史 source-only 候选使用的是 \(p<z\)／\(p\ge z\)，与本次冻结稿不同。
本轮没有导入该旧候选；\(p=z\) 已明确归入平滑侧。重复素数幂不被删除，也没有增加 squarefree 前提。

## 2. 物理模数和 literal Lambda 的双向身份

`selectedModuli` 先在原 \(q_2\in\mathrm{factorCarrier}(Q_2)\)、
\(q_3\in\mathrm{factorCarrier}(Q_3)\) 中筛选，再用上述实际拆分检查四个个别支撑以及
\(d=s_z(q_2)s_z(q_3)\)、\(r=u_z(q_2)u_z(q_3)\) 的块归属。

`selectedModuli_eq_image_lambdaFactorTuples` 证明它与原四因子选择的像完全相等。
唯一拆分又给出 `physicalFactors` 在这些选择上的单射，因此求和没有重数损失。
这两个方向均由源码证明，没有输入 `PhysicalSplitWitness`、support-equivalence 或重排恒等式。

`actualLambdaBlockSignedError_eq_literalLambda` 随后把同一原物理模数块写为

\[
 \sum_{q\in\mathrm{factorCarrier}(Q_1)}\gamma_1(q)
 \sum_{d\in D}\sum_{r\in R}\Lambda_d(r)\,\Delta_a(qdr).
\]

这里 \(\Delta_a\) 就是原 `MediumAtom.discrepancy`。原 \(\alpha,\beta,\gamma_1,
\gamma_2,\gamma_3\)、移动剩余类和互素均值全部不变；没有将任何带符号系数改成绝对值。
所有 \(d\) 仍在同一个块和中，未在这里逐 \(d\) 应用 Cauchy。

## 3. 原 signedError 的完整有限分解

实际个别支撑为

\[
\begin{aligned}
 S_i&=\{s:1\le s\le\lfloor2Q_i\rfloor,\ s\text{ 是 }z\text{-smooth},\ s\le y\},\\
 U_i&=\{u:1\le u\le\lfloor2Q_i\rfloor,\ u\text{ 是 }z\text{-rough}\},\qquad i=2,3.
\end{aligned}
\]

四个支撑在所有块指标和模数求和之前固定。物理乘积条件 \(us\in\mathrm{factorCarrier}(Q_2)\)、
\(vt\in\mathrm{factorCarrier}(Q_3)\) 继续留在 `literalLambda` 内。

取

\[
 D_j=[2^j,2^{j+1})\cap\mathbb N,\quad
 M=\lfloor2Q_2\rfloor\lfloor2Q_3\rfloor,\quad
 J=\{0,\ldots,\operatorname{log2}(M)\}.
\]

每个正整数由 `Nat.log2` 唯一归属一个半开块。`dyadicCarrier_unique` 证明端点不重计，
`dyadicIndexCarrier_card` 给出每个指标库的精确基数 `Nat.log2 M + 1`。
原物理支持及实际因子不超过原整数的性质证明两个乘积指标都落入此有限库；没有用一整数一块的线性库。

最终定理
`ImbalancedChen.Part3.M001.signedError_eq_smoothTail_add_literalLambdaBlocks`
在仅有 \(Q_2,Q_3\ge1\) 的域条件下，对任意实数 \(z,y\) 证明

\[
\boxed{
\begin{aligned}
 a.\mathrm{signedError}
  ={}&\mathrm{smoothTailSignedError}(a,z,y)\\
   &+\sum_{j\in J}\sum_{k\in J}
     \sum_{q\in\mathrm{factorCarrier}(Q_1)}\gamma_1(q)
     \sum_{d\in D_j}\sum_{r\in D_k}
       \operatorname{literalLambda}(a,S_2,S_3,U_2,U_3,d,r)\,
       a.\mathrm{discrepancy}(qdr).
\end{aligned}}
\]

尾项是原物理模数中 \(s_z(q_2)\le y\) 且 \(s_z(q_3)\le y\) 的明确补集，
仍保留全部原系数。每个原物理对恰好在尾项中出现一次，或在唯一保留块中出现一次。
这个有限恒等式不需要 SW，也不需要任何尾项估计。

## 4. 原稿的精确除数界现在也已证明

`P3BM001LiteralLambdaSharp` 的两个公开定理证明：对同一 \(z\) 的平滑／粗支撑，
\(\Lambda_d(r)\) 等于实际物理 slice 上的 \(\gamma_2(q_2)\gamma_3(q_3)\) 之和。
其中每一对满足 \(q_2q_3=dr\)，故该 slice 是 \((dr)\) 的因数分解反对角的子集。
在原系数一有界条件下，

\[
\boxed{\quad |\Lambda_d(r)|\le\tau(dr).\quad}
\]

定理 `literalLambda_norm_le_tau_product` 允许任意自然数 \(d,r\)，没有增加非零或平方自由前提。
它使用有符号原系数的三角不等式与已经证明的单射。上一轮用于支付主方差的
较宽 \(\tau(d)\tau(r)\) 界保持不变；本轮另把稿内较尖锐的性质补齐，供后续步骤复用。

## 5. 几何前提从实际块导出

令 \(D=2^j,T=2^k,Y=Q_1D\)。如果块内有一个非零 \(\Lambda_d(r)\)，
`literalLambda_nonzero_factors` 从原复数双和中提取真正的因子选择，继而证明

\[
 D\le y^2,\qquad T\le4Q_2Q_3.
\]

这一步不假设系数为正；若所有 Lambda 由于无支持或复数抵消而为零，整个主方差直接等于零。

原平滑 q 载体精确定义为
\([\lceil Q_1/2\rceil,\lfloor5Q_1/2\rfloor]\)。与半开 d 块相乘后，
`smoothMajorant_dyadic_product_bounds` 证明

\[
 Y/2\le qd\le\lfloor8Y\rfloor.
\]

本轮复用并以原字节重新验证了两个当前生产供应者，未复制其数学到新模块：

| 当前供应者 | 本轮使用的已证结论 |
|---|---|
| `ImbalancedChen.Part3.eventually_e1SplitScale_reserve`，位于 `Part3E1MediumMargins` | 当 \(\sigma>0\)、\(x\) 充分大时，\((x^{1/\log\log x})^2\le x^{\sigma/2}\) |
| `ImbalancedChen.Part3.medium_e1_factorLengths_le_scale`，位于 `Part3E1MediumCaps` | 原 `MediumAdmissible` 推出 \(Q_2Q_3\le x\) |

结合原 \(Q_1<Ux^{-\sigma}\)，实际占用块满足

\[
 Y\le Ux^{-\sigma/2}\le Ux^{-\sigma/3},\qquad T\le4x\le4x^2.
\]

这些正是上一轮主方差供应所需的范围。零块在另一分支逐项归零，不留下占用前提。

## 6. 实际主方差端点

`actualDyadicPrincipalVariance` 直接取原稿

\[
 z=x^{1/(\log\log x)^3},\qquad y=x^{1/\log\log x},
\]

以及上述实际 \(S_2,S_3,U_2,U_3,D_j,D_k\) 和平滑 q 载体，调用原
`literalPrincipalVariance`，因此仍有同一个 \(\psi(q/Q_1)\) 和 \(h_0=\int\psi\)。

最终定理 `uniformAuxiliarySW_actualDyadicPrincipalVariance` 取：

- 原族 `F` 及原 `MediumAdmissible B sigma kappa c0`；
- 原 `UniformAuxiliarySW F C0`；
- \(\sigma>0\)、任意实精度 \(A\)、固定 \(0\le\psi\le1\)。

随后给出 \(\exists C>0,\exists x_0>1\)，对所有 \(x\ge x_0\) 的族成员和所有自然数 \(j,k\) 同时有

\[
\boxed{\quad
 \|\mathcal P_{i,j,k}\|
 \le C\frac{V_iU_i^2}{(Q_{1,i}2^j)(\log x_i)^A}.
\quad}
\]

量词顺序仍是固定族、参数、SW、\(A,\psi\)，然后统一 \(C,x_0\)，然后原子及两块指标。
没有自由 `eta`、自由 `h0`、额外占用或几何预算输入。

## 验证证据

7 个新模块的 **47 条公开定理与 20 个公开定义**，以及原字节复验的 2 个生产模块中
**16 条公开定理与 2 个公开定义**，共 9 个目标模块、85 个命名公开声明，全部通过：

1. 固定环境 `lean -j2 -M12000 -o <target.olean> <exact source>`；
2. 全部命名公开声明的 `#print axioms`；
3. `leanchecker --verbose <module>` 的目标模块内核重放；
4. 正常 `lake env lean -j2 -M12000 <target source>`。

上述 9 个最终目标的验证命令均 exit 0，最终编译与正常 Lake 检查日志均无 warning。
没有新增 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe`，
没有出现 `propext`、`Classical.choice`、`Quot.sound` 之外的公理。
有些纯定义没有公理依赖；不将这些定义冒充新增数学定理。

| 新模块 | 公开定理 / 定义 | 成功任务 |
|---|---:|---|
| `P3BM001SmoothRoughSplit` | 15 / 4 | `337385ccf5e641349c57b9247724d51e` |
| `P3BM001LambdaReindex` | 3 / 0 | `1c8e402d1f0d4347a263c6bc0eddafda` |
| `P3BM001ActualLambda` | 3 / 5 | `06f28a47e5c4407894f623c1225df344` |
| `P3BM001DyadicOwnership` | 16 / 9 | `b8672a7856d34be68b32a4f04a254f30` |
| `P3BM001ActualBlockGeometry` | 7 / 1 | `cf73843f4bda44d4ad80e20601f63467` |
| `P3BM001ActualPrincipalVariance` | 1 / 1 | `b7d742f8601041ef8dd12e28b2eb145d` |
| `P3BM001LiteralLambdaSharp` | 2 / 0 | `02363ffe06fc44e28a1441066d5cedbd` |

两个生产模块的任务分别为 `c05bada95acc425ba9c1befd21a3f556`、
`269cd0f7f2e646e58eed34b84888faf9`。这部分只是当前原字节供应者的验证，不计新证明数量。

固定工具链为 Lean `4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`；
Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；goldbach
`09b97db5764ade1246bfb77206baa1b124760958`。
P2 工作树 HEAD 仍为 `94790d4bedaccb85871c25a774d13d35d1a30a1f`，本轮通过精确 overlay
源码和对象哈希绑定上述 `825c03f...` 基线及新目标。没有把工作树 HEAD 冒充新分支 HEAD。

环境恢复核对了之前已验收的 10 份源和 8 份对象，随后每个目标的配置继续核对新增的
已验收依赖源／对象。**重放范围是固定导入环境上的目标模块，没有运行全传递 `--fresh`
重放，也没有新建构整个生产 DAG。**

完整源码 SHA256、对象 SHA256、逐目标公开声明、公理列表及原日志哈希见
[source_manifest.json](evidence/actual_lambda_20261201/source_manifest.json)。主要回执为
[实际分解](evidence/actual_lambda_20261201/dyadic_r1/receipt.json)、
[实际主方差](evidence/actual_lambda_20261201/principal_actual_r1/receipt.json)、
[精确除数界](evidence/actual_lambda_20261201/sharp_r1/receipt.json)。

## 失败轮次与完整性

三个数学源码首轮问题均属于 elaboration，未改变公开定理的数学前提或结论：

- `smooth_r1`：filter lambda 变量被 coercion 推为实数，显式标注自然数后通过。
- `lambda_r1`：simp 后留下真命题合取，补齐真值规范化后通过。
- `actual_r1`：嵌套 Prod 的投影类型推断不匹配，先写出四个自然数坐标等式后通过。

其余新增数学目标首轮通过。环境首次查找遇到 P2 未安装 `rg`，转用已有检索方式；
探索性 API probe 中两个猜测名称不存在，其非零状态也保留，不计作任何证明验收。
所有失败日志及冻结源码快照一并保留，输入传输配置和临时草稿不作为交付模块。

根代理独立复核了最终源、审计声明覆盖、对象记录、全部逐阶段日志哈希及 exit 状态，
见 [root_receipt_integrity.json](evidence/actual_lambda_20261201/root_receipt_integrity.json)。

## 仍未完成的义务

1. 本轮给出了精确 `smoothTailSignedError`，尚未证明其任意对数精度上界；
   冻结稿 `ana:smooth-tail` 的 Shiu／Rankin 输入适用性与实际支付仍须接通。
2. 已完成的是 d、r 两个乘积变量的唯一 dyadic 分块。四个个别支持采用实际固定全支撑，
   未进一步 dyadic 细分；若 E1/E2 的原证明需要这些更细区间，应在那里补齐并支付块数。
   本轮身份在每个给定 `MediumAtom` 内成立，不新增跨不同原子的原始区间 ownership 结论。
3. 实际块主方差估计不等于该块 signed discrepancy 的估计。原 Cauchy／dispersion 接线、
   精确乘积删除与恢复、S1/S2'/S3' 的匹配和 E1/E2 的解析支付仍需合成。
4. 实际 HB row family 的统一 SW 编译接线仍需原 primeSW → richert418 依赖链；
   本轮没有把 `P3BM001BDHActualSW` 或 `P3BM001ActualFilteredBDH` 的旧 SOURCE_ONLY 状态改绿。
5. F042 的实际 fallback 许可、F043、A/C 的全部真实分布供应以及最终 hUpper/hLower 均不能
   由这组有限身份与主方差估计单独推出。

下一项直接工作是让原保留块的 signed discrepancy 进入已经固定的 dispersion 方差，
保留精确乘积删除、同一系数及全部 d 的共同求和；本轮的身份、系数界和主方差供应可以直接复用。
