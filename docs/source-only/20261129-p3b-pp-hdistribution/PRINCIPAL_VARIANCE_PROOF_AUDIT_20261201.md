# 主线 B：原系数主方差估计验证记录（2026-12-01）

## 本轮结论与计数

本轮将上一轮已验收的 filtered-BDH 接到原复系数的有限主方差，得到冻结稿
`ana:principal-variance` 随后的

\[
  \|\mathcal P\|\le C\frac{VU^2}{Y(\log x)^A}.
\]

**验收范围是：固定个别支撑上的原式主方差估计，在原统一辅助 Siegel–Walfisz、
原一有界系数和明示几何前提下已证。** 其中 \(\Lambda_d(r)\)、
\(\psi(q/Q_1)\) 和 \(h_0=\int\psi\) 已在最终声明中绑定；没有把所求主方差界
作为输入，也没有留下自由 `eta` 或自由 `h0` 的预算前提。

本轮计 **1 个稿内固定支撑估计子项**，并有若干有限支撑与除数均值引理。
3 个模块、10 条公开声明是验证覆盖数，不是 10 个独立稿内公式。
**生产节点关闭数为 0；F041、F042、F043、完整 M001 与无条件 hUpper 均未据此关闭。**
这属于校准后主线 B 的共同分布供应工作，可供 A/C 后续接线使用。

## 冻结稿与基线

- 本轮基线：`goldbach-formalization@a62cd7b34b69f9cf7df5f736a97da2d9fa82b89f`。
- 审核分支：`audit/p3b-pp-to-distribution-20261129`，[Draft PR #16](https://github.com/UyNewNas/goldbach-formalization/pull/16)。
- 稿件：`chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
  [analytic-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，
  Git blob `7cf3bbb16cd8924565eb439e474e0674f04631da`。
- 对齐位置：`ana:Lambda`、`ana:principal-variance`、`ana:filtered-BDH` 及其后主方差上界。
- 公式锁：`dev-short@f29c3904d08b0e2c4b6d14894b68fad8e6491286` 的
  [docs/FORMULA_LOCK_1106.md](https://github.com/UyNewNas/goldbach-formalization/blob/f29c3904d08b0e2c4b6d14894b68fad8e6491286/docs/FORMULA_LOCK_1106.md)。

所有新增数学源码仍放在当前 PR 的 `docs/source-only/20261129-p3b-pp-hdistribution/`
审核目录。目录名称不代表编译状态；本轮的真实验证结果见下表和逐阶段回执。

## 最终声明实际证明了什么

设 \(F\) 是同一个 `MediumAtom` 族，\(x=(F i).\mathrm{scale}=UV\)。固定
\(C_0\in\mathbb N\)、\(\sigma>0\)、\(A\in\mathbb R\)，以及同一个
\(\psi:\mathbb R\to\mathbb R\)、\(0\le\psi\le1\)。沿用这个族的
`UniformAuxiliarySW F C0`，并要求原 \(\alpha,\gamma_2,\gamma_3\)
在各自物理载体上模长不超过 1，\(U,V\ge1\)。则存在统一 \(C>0,x_0>1\)，
对所有 \(x\ge x_0\) 的族成员和满足下述条件的有限载体成立：

\[
\begin{gathered}
1\le Y\le Ux^{-\sigma/3},\qquad 1\le T\le4x^2,\\
q,d>0,\qquad T\le r\ (r\in R),\qquad
R\subseteq[1,\lfloor2T\rfloor],\\
Y/2\le qd\le\lfloor8Y\rfloor\quad(q\in Q,d\in D).
\end{gathered}
\]

四个个别支撑 `Is It Iu Iv` 是固定的有限集合，表示稿内已经选定的分块。
`literalLambda` 对 `d.divisorsAntidiagonal`、`r.divisorsAntidiagonal` 求和，
恰好编码 \(st=d,uv=r\)，同时保留四个支撑条件和原物理条件
\(us\in\mathrm{factorCarrier}(Q_2),vt\in\mathrm{factorCarrier}(Q_3)\)。
每一项仍是原 \(\gamma_2(us)\gamma_3(vt)\)，且 \(\Lambda\) 没有 \(q\) 参数。

最终定义为

\[
\begin{aligned}
\mathcal P={}&V\left(\int_{\mathbb R}\psi(t)\,dt\right)
\sum_{q\in Q,d\in D}\psi(q/Q_1)\varphi(qd)\\
&\qquad\cdot\sum_{r,s\in R}\Lambda_d(r)\overline{\Lambda_d(s)}
c_{qd}(r,s)\sum_b^*d_r(b)\overline{d_s(b)}.
\end{aligned}
\]

使用的仍是原 `varianceBlock`、同一个中心化误差和原复 \(\alpha\)。
外部 \(\varphi(qd)\) 只有一份；没有改用 \(|\alpha|\) 或删除辅助互素筛。
`varianceBlock_im_eq_zero` 通过交换 \(r,s\) 和共轭精确证明虚部为零，
`varianceBlock_norm_eq_re` 再利用已有 Gram 非负性得到范数等于实部。
`literalPrincipalVariance_re_nonneg` 证明同一个 \(\mathcal P\) 的实部非负。

最终定理是
`ImbalancedChen.Part3.M001.uniformAuxiliarySW_literalPrincipalVariance_bound`。
其量词顺序为

\[
\text{固定族、SW、}C_0,\sigma,A,\psi
\quad\Longrightarrow\quad
\exists C>0\ \exists x_0>1\ \forall i,Y,T,Q,D,R,I_s,I_t,I_u,I_v.
\]

因此统一常数不依赖后选的原子、块尺度、有限载体或四个个别支撑。
\(\int\psi\) 被吸收到 \(C'=C(|\int\psi|+1)\) 中。

## 除数与对数代价如何支付

### 1. 原系数的有限除数上界

`literalLambda_norm_le` 由两个真正的因数分解反对角及原系数的一有界性推出

\[
  |\Lambda_d(r)|\le\tau(d)\tau(r).
\]

这比稿中写出的 \(\tau(dr)\) 上界宽，但足以支付全部主方差。
本轮没有证明、也不认领更尖锐的 \(\tau(dr)\) 中间界。

### 2. 有限 Gram 对角与 \(qd\) 纤维

复用上一轮已验收的 `varianceBlock_re_le_centeredEnergy`。
对正整数 \(n\)，使用已证明的 \(1/\varphi(n)\le\tau(n)/n\)，配合
\(d\mid\ell\)、\(\tau(d)\le\tau(\ell)\)、\(\tau(\ell r)\le\tau(\ell)\tau(r)\)。
倒 totient 和复系数平方给出 \(\tau(\ell)^4\tau(r)^4\)。
\((q,d)\mapsto qd=\ell\) 的纤维向 \(\ell\) 的除数集合单射，进一步支付一份
\(\tau(\ell)\)，所以模数上的权重是 **5 次方**。

在 \(Y\le qd\le H\)、\(r\ge T\)、\(|R|\le2T\) 下，有限结论为

\[
\operatorname{Re}\mathrm{Var}
\le\frac{2}{YT}\sum_{r\in R}\tau(r)^4
\sum_{1\le\ell\le H}\tau(\ell)^5E_{\ell,r},
\qquad E_{\ell,r}=\sum_b^*|d_r(b)|^2.
\]

实际平滑模数载体允许 \(qd\ge Y/2\)，因此合成时系数变为
\(4/(YT)\)。这个因子 2 在 Lean 中显式保留，并吸收进最终统一常数。

### 3. 精确支付辅助整数的除数矩

调用已验收的 `uniformAuxiliarySW_filteredBDH`，取模数权重 \(w=5\)，
对数精度取 \(A+E\)，其中

\[
 j=4+2C_0,\qquad E=2^j-1.
\]

其产生的 \(\tau(r)^{2C_0}\) 与已有 \(\tau(r)^4\) 合并后，用普通除数均值：

\[
 \sum_{r\in R}\tau(r)^j
 \le2T\bigl(1+\log(2T)\bigr)^{2^j-1}.
\]

当 \(T\le4x^2,x\ge e\) 时，
\(1+\log(2T)\le(3+\log8)\log x\)。因而 \(T\) 完全约去，
精度 \(A+E\) 支付全部 \((\log x)^E\)，留下所需 \((\log x)^{-A}\)。
若 filtered-BDH 的常数为 \(C_{\rm BDH}\)，主方差中可用
\(8C_{\rm BDH}(3+\log8)^E\)，再吸收固定 \(|\int\psi|\)。
作为指数示例，若 \(C_0=1\)，这里 \(j=6,E=63\)；未将实际族的 \(C_0\) 固定成 1。

这是显式支付固定除数矩的证明；没有把 \(\tau(r)^{2C_0}\) 放进依赖 \(r\) 的“常数”。

## 真实验证与源码身份

| 模块 | 命名公开声明 | 最终成功任务 | 状态 |
|---|---:|---|---|
| `P3BM001VarianceDivisor` | 1 | `f5752cf90ab34607b623405757afea46` | 编译、公理审计、目标 replay、正常 Lake 检查通过 |
| `P3BM001PrincipalVariance` | 3 | `833745086fad442abd4b0284d5085cc4` | 编译、公理审计、目标 replay、正常 Lake 检查通过 |
| `P3BM001LiteralLambda` | 6 | `44725d5f492b4787bed9041538de24db` | 编译、公理审计、目标 replay、正常 Lake 检查通过 |

每个最终模块实际运行了：

1. `lean -j2 -M12000 -o <target.olean> <exact source>`，生成对应对象。
2. 对全部命名公开定理执行 `#print axioms`；10 条都只含
   `propext`、`Classical.choice`、`Quot.sound`，`unexpected_axioms` 为空。
3. `leanchecker --verbose <module>`，对目标模块进行内核重放。
4. `lake env lean -j2 -M12000 <target source>`，正常 Lake 环境检查。

本轮没有新增 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe`。
最终 `LiteralLambda`、`VarianceDivisor` 无 warning；`PrincipalVariance`
只有 `<;>` 风格和冗余 tactic 的非阻塞 linter warning，全部验证命令 exit 0。

固定工具链为 Lean `4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`；
Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；goldbach
`09b97db5764ade1246bfb77206baa1b124760958`。
P2 实际工作树 HEAD 仍为 `94790d4bedaccb85871c25a774d13d35d1a30a1f`，
通过精确 overlay 源码及对象哈希绑定上述 `a62cd7b...` 的已验收供应。
没有把 P2 的工作树 HEAD 写成新的分支 HEAD。

环境恢复回执核对了导入路径上的已验收源与对象。
其中 `P3BM001BDHActualSW`、`P3BM001ActualFilteredBDH` 是上轮明确未验收、且本轮未导入的
实际 row 包装，环境中其文本不匹配或缺失的记录如实保留；它们不属于已验收闭包，不能由本轮回执获得信用。

**重放范围是固定导入环境上的目标模块重放，未运行所有传递依赖的 `--fresh` 重放，
也未认领整个生产 DAG 的新构建。**

完整最终源哈希、对象哈希、公开声明清单与依赖身份见
[source_manifest.json](evidence/principal_variance_20261201/source_manifest.json)。
三个最终回执为
[divisor_r2](evidence/principal_variance_20261201/divisor_r2/receipt.json)、
[principal_composition_r1](evidence/principal_variance_20261201/principal_composition_r1/receipt.json)、
[literal_r2](evidence/principal_variance_20261201/literal_r2/receipt.json)。
根代理独立核对了 9 组环境/尝试的日志 SHA、冻结源快照，以及全部最终公开声明的审计覆盖，见
[local_receipt_integrity.json](evidence/principal_variance_20261201/local_receipt_integrity.json)。

## 失败轮次保留

- `divisor_r1`：倒 totient 比较中的乘 1 规范化，以及纤维注入的投影等式类型调整。
  第二轮仅修正这两个 elaboration 问题，定理条件和结论不变。
- `principal_r1`：实数数字转换与局部别名的归一化；`principal_r2`：加法单调 API 的方向。
  加权和在 `principal_r3` 通过；其后独立完成主方差合成，并在
  `principal_composition_r1` 重新通过全部门。
- `literal_r1`：`|h0|*` 的解析空格问题。第二轮修复后也纳入精确
  `psi(q/Q1)`、同一积分及固定 majorant 的最终端点，共 6 条公开声明全部通过。

失败回执、完整日志和当时源码快照均保留在上述证据目录；不将部分阶段成功写成整轮成功。
输入传输和临时草稿不计入交付源码。

## 尚未完成的实际身份与分析义务

1. 从原 signed discrepancy 的实际 smooth/rough 分块，证明到这四个个别支撑上
   `literalLambda` 的完整 ownership/reindex 恒等式。当前模块以已经固定的分块载体为参数，
   没有证明整份原误差的分解，也没有证明实际分块自动满足全部几何门槛。
2. 实际 HB row family 的统一辅助 SW 接线仍保留原 primeSW → richert418 依赖链；
   `ActualSW` 和 `ActualFilteredBDH` 包装没有因此改为已验证。
3. 原零频恢复的等式、实际对角/坏对恢复代价与 \(E_1,E_2\) 的分析支付仍须依照同一版本逐项接入。
4. F042 的实际 fallback 许可、F043 及 A/C 的完整供应、无条件 hUpper 均未由这个子公式推出。

下一项直接工作是实际分块到 `literalLambda` 的身份及几何绑定，随后复用本轮已验收端点；
它不需要重新证明 filtered-BDH 或再加一个主方差预算假设。
