# 主线 C：实际光滑 PP 计数与整盒辅助层级

## 验收状态

**已通过验收：29 个模块严格编译、29 次独立 `leanchecker` 重放、53 个唯一声明公理审计。** 作业 `job_458247d214ac447cb7646c04fcc53b3d` 成功退出，退出码 0；运行 408.851 秒，峰值聚合 RSS 为 7,233,859,584 字节。

新增的是三个实际 C 数学模块；B 的除数供应者和其他依赖均作为复用/兼容验证处理，不重复计入数学进展。新增完整锁定公式关闭数为 **0**。

回执 SHA256：`674785fe64f8dc7170fc3f7929c3914ef5c601105c44ccffae8abd5c36963c7e`。原始证据见 [验证回执](20261201-smoothed-starts-receipt.json)、[作业终态](20261201-smoothed-starts-job.json)、[公理输出](20261201-smoothed-starts-axioms.log) 和 [开发诊断记录](20261201-smoothed-starts-attempts.json)。

基底为 `mainline-c-20261130@a10156655d26ecea4a206c78ce0f63323d099e2e`。本轮复用已认证的 F073 全量结果，没有重跑数值 DAG，也没有将 Python 编排或数值重放计作 Lean 证明。

## 1. 明确构造的实际光滑权重

`P5OriginalStartsSmoothTail` 固定同一个真实函数

\[
h_N=\frac{N}{(\log N)^7},\qquad
F_{\kappa_0,N}(x)=T\!\left(\frac{x}{N^{1-\kappa_0}}-1\right)
T\!\left(1+\frac{N-x}{h_N}\right),
\]

其中 `T = Real.smoothTransition`，代码参数 `kappa` 对应稿内下端截断参数 \(\kappa_0\)。定义不依赖物理模数 q。

公开结论包含光滑性、`0 ≤ F ≤ 1`、三个平台和紧支撑：在 \(x\le N^{1-\kappa_0}\) 为零，在 \(2N^{1-\kappa_0}\le x\le N\) 为一，在 \(x\ge N+h_N\) 为零。没有要求调用者另行提供一个满足这些几何条件的自由函数。

`compiledSmoothTailPP` 使用与 `compiledTailPP` 完全相同的：

- `compiledTailModuli B epsilon N z tau policy`；
- `P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N) (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)`；
- 中心 N、完整物理模数 q、符号及精确互素均值。

素数前缀 cap 扩为 `2*N` 以容纳上端光滑区。`prefix_truncation_discrepancy_eq` 把原 inclusive sharp prefix 精确嵌入该前缀；没有更换 coefficient 或丢弃任意算术子集。

## 2. 上下端误差的实际支付

上端取 `D = ceil(N/log(N)^7)`。同余误差按 `distance N p` 的正因数计费，均值误差使用同一 Q 上的倒 Euler 函数质量。偶数 `N ≥ 3` 排除中心素数，得到

\[
|\text{upper correction}|\le40N/(\log N)^4.
\]

固定指数七满足稿对最终所用精度三的严格要求 `7 > 3+3`。

下端复用既有 `originalSingletonLowerCut`、`eventually_originalSingletonLowerCut_bounds` 和 `singletonLowerTrimWeight`。截口严格为

\[
Y=\lceil2N^{1-\kappa_0}\rceil.
\]

以主线 B 已验收的 `Part3.M001.divisor_pow_subpower`（取 `r=1`）及当前 rounded rho 的单位界，对同一实际 Q、rho、互素均值证明

\[
|\text{lower trim PP}|\le
3\left(C_\tau+\frac8{\kappa_0/2}\right)N^{1-\kappa_0/2}.
\]

这里仅复用 U5 模块中的标量 cutoff/trim 定义和通用除数引理，没有把 U5 的 `physicalRho` 识别为当前 compiler rho。上端与下端均支付到任意正的 `eta * singularNormalization N`。

公开的实际桥为

```lean
P5OriginalStartsSmoothTail.
  eventually_sourceBank_restored_starts_tailPP_sub_smooth_normalized
```

它对第一起点的 literal compact policy 与第二起点的 `sourceBankRestoredPolicy` 给出加权 `3+1` 差的绝对值界。阈值先于所有展示的 policy、bank、buffer、B、rho、epsilon、tau；同一恢复策略的严格物理支撑与系数单位界由已验收供应者直接给出。

## 3. 认证恢复增益进入实际光滑计数

新的实际出口是 `ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_sourceBank_restored_certified_smoothed_count`，源码位于 `P5OriginalSourceBankSmoothedCount.lean`。其结论为

\[
\begin{aligned}
\Pi(N)\bigg(&3\,\mathrm{raw}_A(N)+\mathrm{raw}_{H,\mathrm{old}}(N)\\
&+\left(\frac{5900940623085383187303}{2^{80}}-\delta\right)
\frac{\mathfrak S(N)}{\log N}\bigg)
+3\,\mathrm{smoothPP}_A(N)+\mathrm{smoothPP}_{H,\mathrm{rest}}(N)
-\eta H_N
\le3U_1(N)+U_2(N).
\end{aligned}
\]

恢复增益仅出现一次。旧密度仍是原 boxed selector 的实际值，第二个 PP 使用恢复后的实际策略。两个物理系数的非零支撑仍严格满足 `q < N^(299/500)`。

证明只组合上轮 `exists_sourceBank_restored_certified_count_beyond_classical` 和本轮实际光滑桥，二者各用 `eta/2`，合并自然数阈值并使用绝对值下侧。数值、旧策略、恢复策略及同一 epsilon/rho/tau 均未变。

参数顺序保留为

```text
固定 0 < kappa_0 < 1、delta/eta/epsilonMax
→ 存在 B 和共享 epsilon
→ 任意实际 coarse policies/bank 和正 buffer
→ 存在共同 rho
→ 任意正 tauMax
→ 存在正 tau 和 N0
→ 所有 N ≥ N0 的偶数目标
```

该顺序是 boundary/count 结论的真实统一性，不是对任意 bank 的最终分布许可。

## 4. F072：实际有理盒的辅助层级二分法

`P2OriginalLowerBoxAuxiliary` 直接使用既有 `boxOfCode S code`、其有理端点和原网格步长。它定义

\[
\Gamma=\max\left(\frac{1+\mathrm{lo}_0}{2},
\frac{153}{256}-\frac38\mathrm{hi}_2\right),\qquad
\lambda=\Gamma-2e.
\]

`rescueFloor_isLeast` 证明这是整个闭 Cartesian 盒上原 `max(A,W)` 的精确最小值。极值角点不必有序，所以没有把它等同为盒内某个有序子区域的 infimum。

辅助层级按原整盒选择分成 `ell=lambda+e/4` 与 `ell=lambda+e`。在 `e>0`、原网格宽度 `< e/10` 及 medium residue 参数 `kappa ≤ e/4` 下，tent 分支给出 `ell+e/8 ≤ actualSelectedSubproductV (1+3*kappa) x₀`；W 分支对整盒每个真实点给出四项余量：

\[
\ell-A(x_0)\ge9e/20,\quad
W(x_2)-\ell\ge e,\quad
1-\ell-2x_1\ge3/256,
\]

\[
\mathrm{actualSelectedSubproductUpper}(1+3\kappa,\ell)
-(2\ell-1)-x_2\ge(235/96)e.
\]

最后一个量保留原 `min` 的两个上约束。`exists_uniform_auxiliary_mesh` 从既有网格步长趋零证明一个统一的网格阈值；该阈值先于全部 code 和算术 N。

本模块的 `kappa` 是 medium residue 参数，与光滑模块中的 lower-trim `kappa` 角色不同。物理层级 lambda 与辅助 ell 的用途保持区分；当前 selector 的 W 拒绝分支没有因此被改写。

## 5. 验证与来源

最终记录由 `verify_restored_rounding.py --smoothed-starts` 产生。29 个准确源码逐个使用 `-j1 -M14000 -DwarningAsError=true -DautoImplicit=false` 编译并独立重放，随后执行 `AuditSmoothedStarts.lean` 的全部 53 个唯一声明。审计只允许标准 `propext`、`Classical.choice`、`Quot.sound`；没有禁用 lint 的最终验收。

| 本轮实际 C 模块 | 严格编译 / 秒 | 独立重放 / 秒 | 准确源 SHA256 前缀 |
|---|---:|---:|---|
| `P2OriginalLowerBoxAuxiliary` | 9.014 | 6.911 | `0f1e111bc18900ed` |
| `P5OriginalStartsSmoothTail` | 9.568 | 7.198 | `c9afa82acc879360` |
| `P5OriginalSourceBankSmoothedCount` | 6.807 | 7.725 | `8c11b6369de7b8b4` |

验证覆盖准确目标及所列复用依赖；其余 imports 以对象哈希绑定复用。它不是整仓 CI、全部传递源码重建或 F073 数值 DAG 重跑。开发阶段曾集中收集 warnings，那个诊断作业不作为验收；最终 29 项全部按上述严格标志重新编译。旧依赖只作未使用参数命名、无效 tactic/simp 清理及公开除数供应者替换，原数学条件和结论保留。

主线 B 的 `P3BM001ResidueSubpower.lean` 从已验收提交 `e417d577fc4a1bc96fce294367ee6978c095cb3e` 原样复用，源码 SHA256 为 `f00e97ecc342967939b6fe75b0b6f9d024ef9310c0de2ba5b5e10af2bb0b0271`。旧 U5 与本轮 starts 共用其公开除数幂次界，不引入 Weil/completion 导入链。该复用不计作新增 C 数学进展，来源绑定见 [准确源码记录](20261201-divisor-supplier-provenance.json)。

冻结稿来源为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`：

- `paper/release-20261106/en/sieve-appendix.tex`，blob `bf8bae30ff18f21d716138af0cc6d9fbb4a80747`，`app:cross-review` 的端点、下端截断、同系数和参数次序。
- `paper/release-20261106/en/coefficient-appendix.tex`，blob `10f3e2efb2074a9b97148a5151956e1d450be13f`，原第 48–79 行的物理/辅助层级与整盒二分法。

Lean 目标不包含 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe`。Python 只编排、绑定哈希和收集编译器结果。

## 6. 仍开放的准确义务

本轮新增完整锁定公式关闭数为 **0**。完成局部供应者和消费者不等于关闭整个 F072、F043、F075、hstarts、hLower 或主线 C。

- F072：原完整 W-inclusive 策略仍需实际 full/selected squares、完整因式分解与分布许可、真实选择库及旧基底密度。闭盒 Gamma 不能无证明地替换有序子区域的 infimum。
- F043：`compiledSmoothTailPP` 的真实小量估计仍开放；本轮只支付 sharp/smooth 两端差。不能由单位界和 `299/500` 支撑独自推出分布结论。
- B 的最新 `e417d577` 已支付原精确乘积删除的全块一阶成本，但最终仍保留其算术 smooth-tail 补集与删除后的色散块。其 `smoothTailSignedError` 不等于这里使用 C∞ 素数权重的 `compiledSmoothTailPP`，不能直接消去本轮两个实际尾项。
- 光滑族：`ContDiff` 与紧支撑没有自动给出原稿需要的 polylog mixed Euler 导数、dyadic partition、HB/Fourier 与 SW 许可。后续须按固定有限族、reserves、beta、tau、moment orders、medium kappa、lower-trim kappa_0、N 的源顺序实例化。
- 当前 epsilon 先于任意正 buffer 的统一边界结论，不自动提供未来 factorization/distribution 所需的 epsilon 相对 buffer 的小量。任意固定 kappa_0 的 boundary theorem 也不替代依赖实际有限族的 moment 预算。
- F073 全量编号、共享认证表、精确分子和实际积分连接保持已验收；本轮没有新增抽样盒，也没有更改源公式、数值或最终整体四分之一。
