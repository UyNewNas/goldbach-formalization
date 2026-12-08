# 主线 B：原 Above 余项的中间导子区间已支付

日期：2026-12-08（Asia/Shanghai）。活动目标：S1，b=3/4。
工作分支：`codex/line-b-m001-actual-s1-20261201`。
基线：`ead08c28c185b084dcbcfd9cca98b75ddb857b42`。

**本轮已证明并验收一个新的实际解析子范围。完整 F043、hUpper 和 S1 根仍 OPEN。**
没有改变原 rho/keep/tag、owner、符号、物理截点、冻结 1106 公式或八字段 ClassicalInputs。
没有重做已完成的 S01–S08 来源应用审查，也没有形式化登记的稿外定理本体。

## 1. 精确新增结论

记

\[
 R_N=\lfloor(\log N)^{2097178}\rfloor,\qquad
 D_N=\lfloor N^{191/384}\rfloor,\qquad
 Q_N=\lfloor N^{3/5}\rfloor.
\]

对原实际 row，在原 active support cap 下，本轮证明

\[
 \left\|\operatorname{modeHighRemainderAbove}(R_N,D_N)
       -\operatorname{modeHighRemainderAbove}(D_N,D_N)\right\|
 \le C_B\frac{N}{(\log N)^{17}}.
\]

两个表达式仍使用同一个实际 N、cap、w、z、tau、L、keep、tag 和 row。
这次新增支付的域是

\[
 D_N<q\le Q_N,\qquad R_N<\operatorname{cond}\chi\le D_N.
\]

此前已验收的 subhalf 结果只支付物理模数 q≤D_N；它没有包含这块域。
因此本次不是重新命名旧 below-half 结论，也没有抬高原物理截点。
仍需证明的核心是同一实际和中的

\[
 q>D_N,\qquad \operatorname{cond}\chi>D_N.
\]

本轮不声称此核心、完整 hAbove、F043 或 hUpper 已被证明。

## 2. 来源与复用证明

冻结来源为 [coefficient-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex)，blob `10f3e2efb2074a9b97148a5151956e1d450be13f`，原 `coef:induced-characters`、`coef:large-conductors` 与 `coef:prime-product-insertion`。
新应用保留原导子分解及两个 inducing coprime masks。
它不把完整 below-half BV 结论套到 N^(3/5) 的物理模数上。

对固定实际 owner d，首先证明精确差分

\[
 \Delta_{R,D}(q)=\operatorname{highDiscrepancy}(R,N,d,q)
               -\operatorname{highDiscrepancy}(D,N,d,q)
 =\frac1{\varphi(q)}
   \sum_{\substack{\chi\ne1\\R<\operatorname{cond}\chi\le D}}
        \chi(N) A_q(\chi) B_q(\chi).
\]

R≤D 由固定幂的 log/rpow eventual 界给出；下端严格、上端包含。
字符按实际 conductor.log2 分配到 shellBank D R。壳端可重叠的上界仅用于非负范数，未被误写为精确不交分解。

原 `actual_high_shell_le_energy` 的物理池 Q 与导子壳 f 是独立参数。
这里物理 Q 取 Q_N，而壳银行止于 D_N。原四项界为

\[
 2400 Z(\log N)^5\left(
  \frac{UV}{f}+U\sqrt V+V\sqrt U+f\sqrt{UV}\right).
\]

物理 Q_N 只在 harmonic 因子中出现，用 Q_N≤N 支付同一对数成本。
危险的最后一项依赖导子壳 f，且 f≤D_N；因此可直接复用原
`eventually_highConductor_logBudget`，将该标量预算中的上界参数取 D_N。
这里没有交换两个参数的意义，也没有把物理范围缩回 D_N。

实际系数仍是原 one-bounded alpha 及 divisor-order 11 的 beta。
原 `actual_conductor_prefix_data` 给出相同能量和取整后长度界：

\[
 U,V\ge N^{2\zeta/(1+\kappa)},\qquad UV\le9TN,
 \qquad Z=H^M(\log N)^M,
\]

其中 M=2097152、T=2048 exp(width)、H=2+|log(2T)|。
原两条 inducing masks 的能量只减不增，既有有限大筛证明直接复用。
壳数仍≤3 log N，owner 常数可取

\[
 C_{\mathrm{owner}}=3(2400H^M)(5\cdot9T).
\]

最后对既有 `ownerError_le_active_pool` 取
F(q)=1_{D_N<q} Δ(q)。先在原 signed cell 内作差，再使用同 rho 的 active support。
原 hCap 仅要求 rho(q)≠0 的模数受界；未增强为整个 support 的无条件 cap。
cell 中 q 的实际意义是完整物理积 a*q，small attachment、rank sign、
N^(21/100) cut、unitSlotLegal cut、highCells minus physicalEligibleCells 均保持原样。
至多 13 个 owner 和 mode scalar 的 36 log²N 给出模式常数 36·13·C_owner。

## 3. 精度与量词

| 层次 | 原有精度关系 |
| --- | --- |
| 一般模式目标 p | owner 请求 p+2 |
| 原 PP 最外目标 P | mode P+14，owner P+16 |
| 当前 upper P=3 | mode 17，owner 19 |
| 固定导子指数 | subhalfConductorExponent 19 = 2097178 |

本轮没有增加 R_N 的指数。owner 常数及所有阈值先于 N、row、owner 和模数；
模式层还在同一个最终 N 之后统一遍历实际 cap、w、z、tau、L、keep、tag。

[UpperConductorBandApplicationCheck.lean](UpperConductorBandApplicationCheck.lean)
直接应用原 upper consumer，并仅用已付差分构造其原 hAbove 前提。
它保持 `forall delta,widthMax>0, exists one width` 的顺序：先用
min(widthMax,(κ/(4(1+κ))-trim)/2) 请求剩余 tail，再在返回的同一 width 上取得
本轮 band 常数。原 hCap、tail 和 band 的阈值在同一个 N 处取交。
最终常数为 C_B+C_A。外层消费者继续支付 log¹⁴，返回 N/log³N。

验收文件的完整声明头与原 upper 头逐字比较：将验收头的 `hTail` 还原为
原 `hAbove`，并还原声明名称后完全相同。原 majorant、density、政策、参数、同谱
ClassicalInputs 类型和八个字段均保留。该文件只有 private 验收根，不新增一套公开上界 API。

## 4. 新源码与直接供应关系

共同命名空间：`ImbalancedChen.P3BActualTaggedSmoothRemainder`。

| 新模块 | 必要公开声明 |
| --- | --- |
| [P3BActualTaggedConductorBandFinite.lean](../../ImbalancedChen/P3BActualTaggedConductorBandFinite.lean) | highDiscrepancy_sub_eq_band；highDiscrepancy_sub_norm_sum_le_four_terms |
| [P3BActualTaggedConductorBand.lean](../../ImbalancedChen/P3BActualTaggedConductorBand.lean) | eventually_owner_conductorBand_logAccuracy |
| [P3BActualTaggedConductorBandRemainder.lean](../../ImbalancedChen/P3BActualTaggedConductorBandRemainder.lean) | eventually_modeHighRemainderAbove_conductorBand_logAccuracy |

四个新公开声明均出现在真实 upper 验收根的递归 type/value 闭包中。
原 upper consumer 与新 mode band 声明同时出现在该根的 direct proof value 中。
见 [ROOT_CONSUMPTION.json](ROOT_CONSUMPTION.json)。
没有修改任何旧 Lean 文件。原 canonical ClassicalInputs blob 仍为
`3176576378d6e4c145794a96984889b78229c589`，原 upper blob 仍为
`ef0ad20eba2f4692f6fb284e31c8e33adbd9b17a`。

## 5. 真实验收

环境：Lean 4.33.0-rc1，commit 62eed1db4d67327ec8120be05f1a1b0847d74561；
Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1；
基础 Goldbach 09b97db5764ade1246bfb77206baa1b124760958。
只读复用 20 个既有模块的 40 个对象，SHA256 全部与旧验收 manifest 匹配。
原 19 个 subhalf 链源码 blob 与当前分支完全相同。没有重建这些模块。

| 新目标 | strict 编译 | 独立 leanchecker |
| --- | --- | --- |
| ConductorBandFinite | PASS，33.923 s | PASS，9.625 s |
| ConductorBand | PASS，8.356 s | PASS，8.421 s |
| ConductorBandRemainder | PASS，7.339 s | PASS，7.859 s |
| 原 upper 完整应用 check | PASS，4.515 s | PASS，7.875 s |

使用 `-DElab.async=false -DwarningAsError=true`。以上用时是实际每目标观测，
包含导入，不外推为新数学计算吞吐。首次隔离环境因顶层模块路径解析缺少旧
object alias 退出；建立隔离的只读 alias 后四个证明均首次 elaboration 通过。
旧缓存和旧源没有被修改。见 [RUN_RECEIPTS.json](RUN_RECEIPTS.json)。

[AuditConductorBand.lean](AuditConductorBand.lean) 对最终真实应用遍历
**97,347 个声明**，项目声明 **6,463**，项目模块与验收模块合计 **604**；
未解析引用 **0**。原四个复用入口和本轮四个公开声明均实际消费。
完整 type/value 图另保存在对象归档中。
公理仅 **propext、Classical.choice、Quot.sound**；没有 sorryAx 或新公理。
审计实际 64.760 s，峰值 RSS 8,096,456 KB。
这不是全工程空缓存构建，也不是对所有 604 个模块重新做 kernel replay。

## 6. 对象归档与恢复

归档记录见 [archive-summary.json](archive-summary.json)，源/对象精确绑定见
[source-object-manifest.json](source-object-manifest.json)。归档只含本轮三个模块、
一个实际应用 check 的 **8 个真实 olean/ilean 对象**及相应源码、证据、恢复说明。
旧兼容导入仍按原 pinned 环境复用，不把增量归档误称为完整项目镜像。

已生成 `f043-conductor-band-20261208.zip`，共 48 个归档成员、2,218,368 字节，
SHA256 为 `953908bc1412ac324249f312595581c8f3f666b8073430ac286b51e136974ae3`。
ZIP 完整性、逐项 payload SHA256、新目录恢复后的严格导入均 PASS；恢复导入
实际 32.949 s。八个新增对象都从 ZIP 解出，均为真实文件，未链接回本轮编译目录。
只为原导入创建 1,113 个 alias；旧路径的一个已不存在分量原样保留并记录，
余下 18 个分量与原导入顺序保持一致。见 [restore-record.json](restore-record.json)
及 [RESTORE.md](RESTORE.md)。首次归档检查因过严地要求该空路径存在而停止；
修正归档脚本后通过，证明源码和对象没有变动。

下载副本已取回并另行保存；整包 SHA256、所有 payload、四个本地源码与归档
源码逐字比较均 PASS，见 [LOCAL_ARCHIVE_VERIFICATION.json](LOCAL_ARCHIVE_VERIFICATION.json)。
当前 GitHub 连接有 Git 提交能力，但没有可调用的 Release 创建或资产上传接口；
本轮编译环境网络隔离，因此 `release_uploaded=false`。对象包可下载不等同于
已经上传 Release，后续只能以实际上传成功回执更新该字段。

## 7. 剩余成本与终端增量

完整 original hAbove 的困难解析估计仍未解决；重走全部 Medium cover 或
重复 S01–S08 文献审查不能支付它。本次选择原大筛已支持的独立导子区间，
新增三个必要模块和一个真实消费者验收文件；无需新的外部输入、整个 A/B
上下文重建或 Mathlib 升级。完整 hard-tail 证明的剩余成本未知。

对 A 的限界只读检查发现：旧 pin 后的新进展仍保留同原积分余项，原 Full87
selector 没有新增 matching rawBudget 数值端点。本轮不开展 A 证明/数值任务。

| 终端增量字段 | 本轮 |
| --- | --- |
| 活动根 | S1 b=3/4，原 B F043 → hUpper |
| 前置缺口 | same actual Above(R_N,D_N) 的 N/log¹⁷N；同谱绑定；matching density |
| 复用 | actual_high_shell_le_energy、原四项预算、实际能量、active pool、原 upper |
| 新验收必要解析进展 | above 物理范围中的 R_N<conductor≤D_N，及其原消费者应用 |
| 新数值证书覆盖 | 0 |
| 后置缺口 | same actual Above(D_N,D_N) 的 N/log¹⁷N；同谱绑定；matching density |
| 新完整冻结 F / 新 S1 根 | 0 / 0 |
| 根是否闭合 | 否 |
| 下一必要动作 | 原实际双重大域 tail 的解析节省，保留同系数和原 width/δ 顺序 |

原 S2、冻结公式含义、外部本体边界和所有先前已验收记录均保留。
