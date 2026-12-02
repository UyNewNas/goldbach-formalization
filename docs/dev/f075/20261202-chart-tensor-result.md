# 主线 C：原 starts charts、signed W tensor 与 full-von-Mangoldt 接线

日期：2026-12-02（Asia/Shanghai）。

本轮完成三个新增 Lean 模块、六个公开定理。最终源码均通过严格目标编译、独立目标模块内核重放及指定声明的传递公理审计。新增整条锁定公式闭合数为 **0**；F043、F072、F075 的剩余义务列在文末。

## 固定来源与实际对象

- 工作分支：`codex/mainline-c-f072-20261201`。
- 源码审查与开发基底：`5f363a3f226b89b6f0380f6a018f53ae07747761`。
- 冻结手稿：`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，2026-11-06 版本。
- 原文对应：[coefficient-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/coefficient-appendix.tex) 的 `coef:tensor-identity`、`coef:collision` 与 `coef:prime-product-insertion`。原 starts 插入次序与端点还参照 [sieve-appendix.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex) 的 `app:cross-review`。
- 使用现有实际 `singletonSmoothProfile`、`singletonSmoothChartWeight`、`compiledSmoothFullVonMangoldtPP` 与 rounded W 的 `rho`。没有引入替代系数、额外分布许可或未证明公理。

基底已经完成的 profile 导数、原 dyadic charts、full-von-Mangoldt 支撑及计数接线，不计为本轮新增证明。

## 1. 实际归一化 starts chart 的统一导数界

源码：[P5OriginalStartsSmoothChartDerivativeBudget.lean](../../../ImbalancedChen/P5OriginalStartsSmoothChartDerivativeBudget.lean)。

公开定理：

```lean
ImbalancedChen.P5OriginalStartsSmoothTail.exists_singletonSmoothChartWeight_derivative
```

令实际归一化图为
\[
W_{\kappa,N,j}(y)
=F_{\kappa,N}(2^j y)\,[T(2-y)-T(2-2y)].
\]
证明的量词顺序是
\[
\forall k\in\mathbb N,\quad
\exists C_k>0,\quad
\forall\,0<\kappa<1,\quad
\forall^{\mathrm{eventually}}N,\quad
\forall j\in\mathbb N,\ \forall y\in\mathbb R,
\]
\[
|D^k W_{\kappa,N,j}(y)|
\le C_k(2+\log^7N)^k.
\]

因此 \(C_k\) 独立于 \(\kappa,N,j,y\)。最终 \(N\) 的阈值仍允许依赖 \(\kappa\)，没有声称对全部 \(\kappa\in(0,1)\) 统一。

证明直接使用原图：

1. 在 \(y<1/2\) 或 \(y>2\) 的邻域内，固定窗口为零，所以所有阶导数为零。
2. 两个端点保留在闭区间 \([1/2,2]\) 内。固定窗口各阶导数在该区间上的界由紧性给出。
3. 取 \(S=2^j\)。在闭区间上 \(S\le2Sy\)，把现有 profile 的 scaled derivative 界转为 dilation 后的普通导数界。
4. 使用有限阶常数包络和已有二项 Leibniz 预算，得到全图统一界。
5. 原 inclusive lower-cut 的 eventual supplier 在证明内部支付 collar separation；公开定理没有将它新增为假设。

这补齐的是实际几何 chart 的导数预算。离散 \(\Lambda(n)/\log n\) 的算术部分、HB 后混合导数、Fourier 范数及 SW/PP 估计仍有独立义务。

## 2. 同一 rounded W 系数的带符号张量与完整碰撞修正

源码：[P2OriginalLowerWRoundedSignedTensor.lean](../../../ImbalancedChen/P2OriginalLowerWRoundedSignedTensor.lean)。

公开定理：

- `original_rounded_W_signed_coefficients`
- `original_rounded_W_signed_tensor`
- `signed_group_collision_has_rough_square`

在实际分组系数中放入各自的 Möbius 符号：
\[
\Gamma_1(a)=\mu(a)G_1(a),\qquad
\Gamma_2(b)=\mu(b)G_2(b),\qquad
\Gamma_3(c)=\mu(c)G_3^{\mathrm{attached}}(c).
\]

第一、第二组保持原 rough carrier，第三组保持从同一 rounded cell 的实际 \(\rho\) 读取的 small-beta active mask。三个权重均满足
\[
|\Gamma_i(n)|\le1,\qquad
\Gamma_i(n)\ne0\Longrightarrow(n,N)=1.
\]

对任意测试函数 \(H\)，证明精确恒等式
\[
P_{\mathrm{cell}}(H)
=
\sum_{a,b,c}K\Gamma_1(a)\Gamma_2(b)\Gamma_3(c)H(abc)
-
\sum_{\substack{a,b,c\\\neg\mathrm{Squarefree}(abc)}}
K\Gamma_1(a)\Gamma_2(b)\Gamma_3(c)H(abc).
\]

这里左端仍是原 small-support 与物理 cell 上的实际 \(\rho\) 双重求和；右端使用同一实际分组、支撑和外部 multiplicity scalar。完整模数的非平方自由修正项被精确保留。

另证明
\[
\Gamma_1(a)\Gamma_2(b)\Gamma_3(c)\ne0,\quad
\neg\mathrm{Squarefree}(abc)
\Longrightarrow
\exists p\ge w,\quad p\text{ prime},\quad p^2\mid abc.
\]
第一、第二组来自原 rough carrier，第三组的带符号系数非零推出 \(c\) 平方自由。于是碰撞必定横跨组，且共享素因子至少进入第一或第二组，达到原 rough cutoff。该论证没有把第三组附着的小素数错误地当成粗素数。

### 归一化与假设边界

现有 Lean 使用分组计数除以组总秩阶乘 \(r_i!\)，外部 scalar 为
\[
K=\frac{r_1!\,r_2!\,r_3!}{M}.
\]
原稿的 \(M_i\) 则表示各组重复标签重数阶乘的乘积。这是已有 normalization 恒等式连接的两种精确等价表示，不能把 \(r_i!\) 直接称为原稿 \(M_i\)，也不能从三个权重 one-bounded 推出 \(K\le1\)。

新恒等式保留既有实际 regrouping 的 `hN`、`htau`、carrier membership 与 allocation permutation `hperm`。它没有额外假设三因子两两互素或解析小量。实际 allocation 的几何条件仍须在主线应用处实例化。

粗平方支撑结论没有支付 `coef:collision` 的解析误差；完整支撑、scalar／除数因子、\(\varphi(q)\) 项及完整乘积恰等于 \(N\) 的单独项仍须处理。

## 3. full-von-Mangoldt discrepancy 精确展开到原 charts

源码：[P5OriginalStartsFullVonMangoldtCharts.lean](../../../ImbalancedChen/P5OriginalStartsFullVonMangoldtCharts.lean)。

公开定理：

- `singletonSmoothMangoldtWeight_eq_sum_originalCharts`
- `compiledSmoothFullVonMangoldtPP_eq_sum_originalCharts`

新增实际图权重
\[
M_{\kappa,N,j}(n)
=
W_{\kappa,N,j}(n/2^j)\frac{\Lambda(n)}{\log n}.
\]
证明在 \(n\le2N\) 上，原 full-von-Mangoldt 权重等于
\[
\sum_{j<\operatorname{Nat.log}_2(2N)+2}M_{\kappa,N,j}(n).
\]
随后利用有限和线性性，将 `compiledSmoothFullVonMangoldtPP` 精确写成上述 charts 的 discrepancy 总和。

展开完整保留：

- 原 `rho policy ... q`；
- 完整物理模数 \(q\)、中心 \(N\) 与 `Finset.range (2*N+1)`；
- 原 congruence 条件和精确 coprime mean。

\(n=0\) 用真实零 von Mangoldt 权重单独处理；\(n=1\) 使用 Lean 中除法的真实总定义，没有消去零分母；上界为非严格 \(n\le2N\)，因此包含 \(2N\)。\(N=0\) 也由零点分支覆盖。

这使前述 chart 预算直接连接到既有计数接口消费的 full-von-Mangoldt discrepancy；仍需 HB 截断、粗性 projector、多变量 Fourier 分离与 signed arithmetic cancellation。

## 最终验收

最终验收任务：`job_1daf787d4b5f40f4a99bb80c022b981c`，状态 `succeeded`，exit code **0**。完成于 2026-12-02 08:38:05（Asia/Shanghai），任务运行 47.210 秒，峰值 RSS 7,175,192,576 字节。

环境：

- Lean：`4.33.0-rc1`；
- Mathlib revision：`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；
- 严格参数：`-j1 -M14000 -DwarningAsError=true -DautoImplicit=false`；
- 目标源文件、对象、直接导入对象、Lean 与 leanchecker 的 SHA-256 均记录在 receipt；
- `LEAN_PATH` 首项为本轮输出的 `/workspace/mainline-c-chart-tensor-20261202/lib`，独立 replay 的三个模块名对应本轮刚生成的目标对象。

| 目标模块 | 严格编译 | 独立 leanchecker replay |
|---|---:|---:|
| `P5OriginalStartsSmoothChartDerivativeBudget` | exit 0；6.486 s | exit 0；8.585 s |
| `P2OriginalLowerWRoundedSignedTensor` | exit 0；5.842 s | exit 0；7.202 s |
| `P5OriginalStartsFullVonMangoldtCharts` | exit 0；5.921 s | exit 0；7.201 s |

六个 compile／replay 日志均为空，receipt 中记录其空文件哈希。额外的 axiom audit 编译 exit 0，用时 5.860 s；名单含九个本轮公开声明／定义和三个既有接线声明。**12 项全部只有 `propext`、`Classical.choice`、`Quot.sound`。**

新 Lean 源码禁用词扫描通过；未使用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe` 或 `sorryAx`。独立只读源码审查未发现阻塞性的数学对应错误；源码审查与编译／内核证据分别记录。

### 可复核证据

- [机器可读 receipt](20261202-chart-tensor/receipt.json)
- [最终任务元数据](20261202-chart-tensor/job.json)
- [最终任务完整输出](20261202-chart-tensor/job-output.log)
- [12 项公理原始输出](20261202-chart-tensor/axioms.log)
- [审计输入](AuditChartsSignedTensor.lean)
- [本轮实际执行的验收脚本](20261202-chart-tensor-validate.py)

Receipt SHA-256：
```text
bc1926ac994e8c8e80651082767b08ccd21f5d82ce327337756af58394f46bae
```
该哈希同时出现在成功任务的 `VERIFIED_RECEIPT` 输出，并与后续独立读取的 receipt 字节匹配。不能仅凭路径上存在旧 receipt 接受一次失败的重跑。

| 源文件 | 最终源码 SHA-256 |
|---|---|
| `P5OriginalStartsSmoothChartDerivativeBudget.lean` | `f4f290110873c6cdcce3161be019eacc9ca1757f7423eae4537f6b5fc423ffb1` |
| `P2OriginalLowerWRoundedSignedTensor.lean` | `b7f85f99eda3166cd781e907a9881b6eac7b3787b796fa6ba1de40b251e0fcc9` |
| `P5OriginalStartsFullVonMangoldtCharts.lean` | `3802d3f472b119f6d6d2cd4d1b4cd60da4e1313e21517127cecb98e00c36125b` |

### 验证范围

接受等级为本轮目标的 **COMPILED + DEPENDENCY_AUDITED**，另有三个目标模块的独立内核重放。传递公理检查针对列出的十二个声明。

上游 provider 复用现有编译对象，记录直接导入对象的哈希；本轮没有逐个重建全部传递依赖源码，也没有声称全部对象已与基底源码逐一核验。F073 的已接受 `Final.olean` 以预定哈希
`a51438ad2863a43175832c53e9f733cbfa48462d130d369ac07556f57670c179`
硬性匹配后复用，没有重新执行数值证书 DAG。

开发期间的失败包含新 overlay 的模块搜索路径、严格 lint、`ContDiff` 阶数强制转换及有限和 `simp` 目标修正；这些失败轮次不计入验收。一次资源调度拒绝也没有执行证明。最终 receipt 只对应上述固定成功任务与最终源码。

## 未闭合义务与下一推进点

**新增整条锁定公式闭合数：0。** 这轮关闭三个局部证明缺口，尚不构成 F043、F072、F075 或 `hLower` 的完整证明。

1. 将实际 signed W 权重及 allocation 接入需要的 MediumAtom 支撑、几何参数与许可；当前实际 selector 的 rank-3 W admission 仍未关闭。
2. 对完整 nonsquarefree correction 实施原稿 `coef:collision` 支付，保留实际总支撑、外部 multiplicity scalar、\(\varphi(q)\) 及完整乘积等于 \(N\) 的单独贡献。
3. 从原 charts 接入 HB 与多变量光滑／Fourier／SW 接口，保持原粗性 projector。
4. 证明同一个实际 \(\rho\) 的 signed PP 小量，继续闭合完整 F075 starts 估计与 `hLower`。

现有 `docs/source-only` 下发现的 squarefree-removal 候选仍须核验真实来源、编译与全部应用前提，未在本轮作为已接受供应者使用。
