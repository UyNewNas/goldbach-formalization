# 主线 B：原始保留块的删除、Cauchy 与色散入口

## 验收结论

本轮闭合 **1 个稿内有限证明子项：`ana:variance` 的精确恒等式及其原始保留块 Cauchy 入口**。六个新模块已经通过真实目标编译、全部公开声明的公理依赖审计、目标模块内核重放和普通 Lake 检查；原有 `Part3ComplexDispersion` 的声明和证明体复用，并对准确记录的审计副本重新核验。主方差的互素筛选转移属于既有公式接入，不重复计数。

生产节点闭合数为 **0**。完整 M001、F041/F042/F043、`RestrictedMediumObligation`、`hUpper`、`hLower` 均未因此闭合；生产源码与看板状态未修改。

仓库为 `UyNewNas/goldbach-formalization`，工作分支为 `audit/p3b-pp-to-distribution-20261129`，本轮父提交为 `10bd2da2c927cd79caa41db98ace4005b1670010`，关联 Draft PR 为 [#16](https://github.com/UyNewNas/goldbach-formalization/pull/16)。所有新证明和证据保存在当前 `docs/source-only/20261129-p3b-pp-hdistribution/` 审计目录；目录名不替代本报告中的实际核验状态。

## 冻结稿与实际数据

唯一稿源为 [2026-11-06 冻结附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex)，提交 `b09e5791235ea2249ebc100db9d728251b276efa`，Git blob `7cf3bbb16cd8924565eb439e474e0674f04631da`。本轮重新取回全文并验证原始字节；SHA256 为 `e2d46ac61f2ae2add02a9c432bc4defec3fd3449230e586d5445a44da01d1548`。旧本地副本仅换行编码不同，逐行内容一致。证据保存了本轮准确字节快照。

锁定范围是附录从“all values of d remain in this single sum”到 `ana:variance` 的定义和有限推导，以及该入口所需的线性精确乘积修正。原始数据均取自 `MediumAtom`，并保留：

- 同一个 `alphaCarrier`、`betaCarrier` 和原始复数系数；
- 整数剩余类 `residue` 与等式 `((n*m : ℕ) : ℤ) = residue`；
- `MediumAdmissible` 中原始活跃 `gamma1/gamma2/gamma3` 的互素许可；
- 上一轮唯一素数幂分解给出的实际 `z,y`、固定 smooth/rough 支持与 literal Lambda；
- 半开区间 `dyadicCarrier j = [2^j,2^(j+1))`，整块所有 d 在同一次 Cauchy 之前求和。

## 已证明的数学链

### 1. 从原始 discrepancy 删除精确乘积

`dispersionC` 与 `deletedX` 对应稿中的

\[
C_r(m)=\frac{1_{(m,\ell r)=1}}{\varphi(\ell r)}
  \sum_{n\in I,\,(n,\ell r)=1}\alpha_n,
\qquad
X'_r(m)=\sum_{n\in I,\,(n,\ell r)=1}\alpha_n
  (1_{nm\equiv\mathfrak a\ (\ell r)}-1_{nm=\mathfrak a}).
\]

`discrepancy_eq_deletedX_sub_dispersionC_add_exactProductMass` 证明原始 discrepancy 正好等于 deleted 入口加原始精确乘积质量。接着，`mediumAdmissible_literalLambda_coprime` 和 `mediumAdmissible_gamma1_literalLambda_coprime` 从实际非零系数证明物理模数的互素条件，最终得到

\[
\mathcal S_{j,k}=\mathcal S'_{j,k}+E^{\mathrm{exact}}_{j,k}.
\]

原始物理块对应 `actualDyadicSignedBlock`，删除后的入口对应 `actualDyadicDeletedSignedBlock`。`signedError_eq_smoothTail_add_deleted_blocks` 进一步给出原始 `signedError` 的精确全分解：显式 smooth tail 加所有唯一拥有的 deleted 块与线性修正。这里没有估计或丢弃 smooth tail。

### 2. 原始 q 的互素许可保留到平方以后

实际 q 载体为

\[
Q^*_{\psi}=\{q:\ Q_1/2\le q\le 5Q_1/2,\ (q,|\mathfrak a|)=1\}.
\]

`deletedSignedBlock_eq_primitive_rows` 先由原始 gamma1 许可证明被筛掉的系数为零，获得有符号和的等式，再应用 Cauchy。平滑扩展仍保留这一互素筛选。附录显示的求和号省略了这一继承自系数支持的条件，本实现将它显式记录。没有声称筛选前后的平方方差相等。

### 3. 一次 Cauchy、原始 beta 二次矩和精确方差

复数有限 Cauchy 直接复用生产声明 `ImbalancedChen.Part3.complex_finset_cauchy_norm_sq`。索引是 `((Q ×ˢ D) ×ˢ M)`，所有 d 和所有原始复数 r 项均留在该结构中。

设 \(D=2^j\)、\(\mathcal R=2^k\)、\(Y=Q_1D\)、\(e_B=2^{2B}-1\)。原始 beta 的二次矩满足

\[
\sum_{m\in\betaCarrier}|\beta_m|^2
\le 2V(1+\log(2V))^{e_B}.
\]

这由已验收的 `principalVariance_rough_divisor_mean` 取矩阶 `2*B` 得出。结合 `#factorCarrier Q1 ≤ 2Q1` 与 `#dyadicCarrier j = 2^j`，得到显式乘子

\[
K_{B,j}=4VY(1+\log(2V))^{e_B}.
\]

`actualDyadicSignedBlock_cauchy_dispersion` 的结论是

\[
\boxed{\quad
|\mathcal S_{j,k}-E^{\mathrm{exact}}_{j,k}|^2
\le K_{B,j}\bigl(S_1-2\Re S'_2+S'_3\bigr).
\quad}
\]

其中三个 S 都使用相同实际 Lambda、相同原始 alpha 区间、相同 primitive q 载体及相同 m 平滑载体。`S2` 保持为复数，交叉项是完整的 `XRow * star CRow`。`actualDyadicDeletedVariance_eq_dispersion` 证明精确等式，非负性另有证明。

有限入口只要求 psi 非负并在 `[1,2]` 等于 1。直接保留原始 divisor-bounded beta 是一个有效的有限推导；本轮没有把它计作附录另一个 beta 归一化及丢弃尾项段落的证明。

### 4. 线性精确乘积成本

令 \(\tau_a=\tau(|\mathfrak a|)\)。精确乘积对属于 `|residue|.divisorsAntidiagonal`，从而

\[
|\mathrm{exactProductMass}|\le \tau_a^{B+1}.
\]

该证明从原始带符号整数等式出发，只在因子计数时取 `natAbs`。在最终调用中，非零剩余类由原始 `c0>0`、`c0*x≤|a|` 和 `U,V≥1` 推出。

结合 literal Lambda 的已验收除数界和两个一阶除数均值，得到

\[
|E^{\mathrm{exact}}_{j,k}|
\le 8Y\mathcal R\,(1+\log(2D))(1+\log(2\mathcal R))\tau_a^{B+1}.
\]

`actualDyadicSignedBlock_norm_le_correction_add_sqrt_dispersion` 因而把原始块范数直接界为这项线性成本加 \(\sqrt{K_{B,j}(S_1-2\Re S'_2+S'_3)}\)。这不是平方以后恢复对角项的预算，也尚未宣告该显式成本已经获得统一 `x^{o(1)}` 或 power-small 支付。

### 5. 接回上一轮的主方差界

`actualPrimitiveDyadicPrincipalVariance_norm_le_full` 使用每个完整 q Gram 块的非负性，证明互素筛选后的主方差范数不超过上一轮全平滑 q 载体上的主方差范数。它先使用 `varianceBlock_norm_eq_re`，再对移除的每个 q 使用 `varianceBlock_re_nonneg`；没有对任意复数和假设子集单调性。

`uniformAuxiliarySW_actualPrimitiveDyadicPrincipalVariance` 因而沿用上一轮同一个常数和阈值：

\[
\exists C>0,\ x_0>1,\ \forall i,\ x_i\ge x_0,\ \forall j,k,
\quad |\mathcal P^*_{i,j,k}|
\le \frac{CV_iU_i^2}{(Q_{1,i}2^j)(\log x_i)^A}.
\]

输入仍为原始 `UniformAuxiliarySW` 和 `MediumAdmissible`。常数与阈值仍先于族成员和两个 dyadic 指标选择。这里没有证明当前 S3-prime 的零频率已经等于这个主方差对象；那一步仍属于恢复／Poisson 分析。

## 精确源码与编译证据

六个新模块共 **36 个公开定理、23 个公开定义**。复用的 `Part3ComplexDispersion` 有 14 个公开定理、12 个公开定义；合计七个目标、85 个公开声明。声明数量仅用于审计覆盖率，不作为稿内进展指标。

| 模块 | 定理 / 定义 | 源码 SHA256 前缀 | P2 成功作业 | 四项门槛 |
|---|---:|---|---|---|
| [P3BM001CauchyMultiplier](ImbalancedChen/P3BM001CauchyMultiplier.lean) | 5 / 0 | `9a8e1638b9b9fc80` | `512054cb944248c5a0b105ad6076e79c` | [通过](evidence/actual_cauchy_20261201/multiplier_r1/receipt.json) |
| [P3BM001DeletedProduct](ImbalancedChen/P3BM001DeletedProduct.lean) | 5 / 5 | `4fc389cb9bdc69ee` | `38a7cdb6fbc242c7b181d2cd653f0e8a` | [通过](evidence/actual_cauchy_20261201/deleted_r2/receipt.json) |
| [P3BM001CauchyVariance](ImbalancedChen/P3BM001CauchyVariance.lean) | 15 / 15 | `6cc82f3f3cdecb76` | `29070d6f589e4f48b7e217e82f65ec26` | [通过](evidence/actual_cauchy_20261201/cauchy_variance_r1/receipt.json) |
| [P3BM001ExactProductBudget](ImbalancedChen/P3BM001ExactProductBudget.lean) | 4 / 0 | `c8332a5131e63a89` | `9b12bfd91f964f9e895f5f17bf57faf6` | [通过](evidence/actual_cauchy_20261201/exact_budget_r2/receipt.json) |
| [P3BM001PrimitivePrincipalVariance](ImbalancedChen/P3BM001PrimitivePrincipalVariance.lean) | 2 / 1 | `3a509c2c7809eb8b` | `a3bfead01c6b4e12bd6f748a58877f22` | [通过](evidence/actual_cauchy_20261201/primitive_principal_r1/receipt.json) |
| [P3BM001ActualCauchyDispersion](ImbalancedChen/P3BM001ActualCauchyDispersion.lean) | 5 / 2 | `94eaaf98d2721e78` | `06b6f4d0870146359f84af84f59c9eaf` | [通过](evidence/actual_cauchy_20261201/actual_cauchy_r2/receipt.json) |
| [Part3ComplexDispersion](evidence/actual_cauchy_20261201/complex_dependency_r2/sources/ImbalancedChen/Part3ComplexDispersion.lean) | 14 / 12 | `40af4ffa46af7b75` | `070df0701310453d8b17aa7135676fa8` | [通过](evidence/actual_cauchy_20261201/complex_dependency_r2/receipt.json) |

每一目标都完成以下实际命令，完整参数、退出码、日志和 SHA256 在对应 receipt 中：

```text
lean -j2 -M12000 -o <exact-target.olean> ImbalancedChen/<target>.lean
lean -j2 -M12000 Audit_BCauchy_<target>.lean
leanchecker --verbose ImbalancedChen.<target>
lake env lean -j2 -M12000 ImbalancedChen/<target>.lean
```

全部公开声明的 `#print axioms` 已覆盖，依赖仅包含允许的 `propext`、`Classical.choice`、`Quot.sound` 或空集。没有 `sorryAx`、新公理或禁止的证明捷径。重放范围是 **目标模块及固定导入环境，没有进行 `--fresh` 全部传递依赖重放**。

复用模块的字节绑定也单独核对：仓库 `Part3ComplexDispersion` 的 Git blob 为 `62f3e6b26329dcf849cbf7d2a25f976ca119a958`，源码 SHA256 为 `edb3249a3e84576148d7e1ff881debb5467005d1cac772d33505320a14d6c7c4`。实际编译副本只在最后的 `end` 之后多一个 LF；所有声明与证明体逐字节一致，编译副本 SHA256 为 `40af4ffa46af7b753d704ba3fb2c2cf524840efa3b355833dbbd8b1971db9676`。这是已经精确记录的文件末尾空白差异，不将两份不同字节虚报为同一个 hash。生产文件未修改，关系证明与准确原文件保存于 `dependency_source_binding.json` 和 `frozen/`。

工具链固定为 Lean `4.33.0-rc1`、Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`、goldbach `09b97db5764ade1246bfb77206baa1b124760958`。P2 工作树基底仍为 `94790d4bedaccb85871c25a774d13d35d1a30a1f`，以准确源码 overlay 绑定本轮父提交；没有将缓存工作树 HEAD 错称为当前分支 HEAD。

本轮初始环境检查核对了 20 个既有源码 hash、17 个既有对象 hash，以及上一轮九个 accepted receipt 的日志 hash。独立本地复核另行核对本轮 13 个 receipt 的日志、源码快照、七个最终目标的公开声明覆盖及成功作业结果，记录于 `evidence/actual_cauchy_20261201/root_receipt_integrity.json`。最终新源码的禁止 token 筛查为空。

保留的失败／续跑记录如下：

- `deleted_r1` 的整数 natAbs 归约与互素分支问题，在 `deleted_r2` 修复，数学陈述未改。
- `exact_budget_r1` 留下一次有限求和换序，在 `exact_budget_r2` 用 `sum_comm` 闭合。
- `actual_cauchy_r1` 因拆解局部假设后继续引用它而失败，在 `actual_cauchy_r2` 保留完整假设后通过。
- 初始环境检查假设 P2 配置了 origin remote；实际没有。修正后的检查如实记录这一状态，并继续按实际 GitHub 分支与源码 hash 绑定授权仓库。
- 原有 ComplexDispersion 的首次 55 秒作业上限在普通 Lake 阶段终止。前三项门槛已成功；第二份 receipt 保留同一源码、对象和前三项日志 hash，并记录成功的 Lake 续跑。它不是另一次完整重编译的虚构记录。

最终 `DeletedProduct` 有两个 unused-simp 警告，`CauchyVariance` 有四个 unused-binder 警告，其余目标无诊断。均为已记录的 linter 提示，不是待证明目标或编译错误。源码在各自最终核验后保持冻结。

## 验收边界与下一阻塞

本轮可验收状态：候选源码已完成真实编译、公理依赖审计和目标内核重放；`ana:variance` 的有限恒等式与原始 Cauchy 入口子项闭合。主方差的 primitive q 转移已编译并保持既有输入边界。

仍需完成：

1. smooth-tail 的解析节省，以及精确乘积显式成本的统一 subpower／power-small 支付。
2. 对稿中实际 psi 的构造、导数／Fourier 输入和必要的全求和支持识别；本轮使用的是明确有限载体上的最小 majorant 条件。
3. `ana:mean` 的 S1 主项、`ana:cross` 的 S2-prime 清理与恢复，以及 S3-prime 在保留双重精确乘积排除下的 clean-set 清理、恢复和 CRT／Poisson 接线。
4. 真正 E1/E2 解析预算以及由它们推出的 `ana:dispersion-bound`。
5. 实际 HB 系数族的 UniformAuxiliarySW 冷链；已有条件式 SW 供应者不能替代这一验证。

这一进展仍服务于校准后的主线 B 公共分布供应链，可供 A/C 在精确声明匹配后复用；它不把任何完整上层生产节点标绿。
