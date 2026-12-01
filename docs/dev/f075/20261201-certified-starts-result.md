# 主线 C：全量恢复增益进入实际物理密度与同系数 PP 尾项计数

日期：2026-12-01。源码基底：`7ae87d29753302a1725cd80c48e027696fa8a95e`。
目标分支：`UyNewNas/goldbach-formalization/mainline-c-20261130`。
冻结手稿：`chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，
筛法附录 `sv:restoration-density`、`sv:physical-lower`，数值附录 `num:restoration-integral`。

## 实际数学出口

本轮将已经验收的完整 F073 证书消费到实际 raw 密度、同一个物理系数的密度下界，以及原 `3U1+U2` 计数式。
同时，经典短模数范围和完整 modulus-prime 均值修正已经接到这两个实际 rounded 系数，剩下的分布项被精确保留为同系数的 singleton PP 尾项。

记

\[
C_{\rm restore}=\frac{5900940623085383187303}{2^{80}},\qquad
H_N=\operatorname{singularNormalization}(N),\qquad
\Pi_N=\#\operatorname{chenPrimePrefix}(N).
\]

`exists_sourceBank_restored_certified_raw_gain` 使用同一个实际旧策略

```lean
retainEven (boxedPlan S (select S bank buffer) buffer rho)
  (S.epsilon : ℝ) (startCutoff S.start : ℝ) (baselineCap rho) N
```

并证明：存在一个固定 `0 < rho ≤ 1/2500`，对每个正余量 δ，充分大偶数 N 有

\[
V_{\rm old}(N)+(C_{\rm restore}-\delta)
 \frac{\mathfrak S(N)}{\log N}\le V_{\rm restored}(N).
\]

这里 `rho` 的选择在所有 δ 和 N 之前。F073 提供的是实际积分的下界；本轮没有把它改称积分等式。
证明直接消费 `tendsto_sourceBank_restore` 和 `sourceRestoreIntegral_bound`，再用正的 singular series 与 `log N` 清除分母。
没有重建单盒结构、重新抽样、重复认证对数或 CDF，也没有重跑数值 DAG。

`exists_sourceBank_restored_certified_physical_density` 将收敛误差和物理实现误差各支付 δ/2，得到

\[
V_{\rm old}(N)+(C_{\rm restore}-\delta)
 \frac{\mathfrak S(N)}{\log N}
\le\sum_q\frac{\rho_N^{\rm physical}(q)}{\varphi(q)}.
\]

同一个 `P2LowerFiniteCellBetaCompiler.rho` 同时满足逐点 rough-indicator minorant、绝对值至多 1，以及非零项完整模数严格小于 `N^(299/500)`。
beta 参数先于实际 coarse policy，源 buffer 与恢复参数先于 fine mesh，fine mesh 先于目标 N。
此直接密度定理独立选择 epsilon；没有将它与计数定理独立存在的 epsilon 见证等同。

## 已进入实际计数式的确切结果

最终出口为

```lean
ImbalancedChen.P5OriginalRestoreThirdEnvelope.
  exists_sourceBank_restored_certified_count_beyond_classical
```

对任意正 δ、η 和 epsilon 上限，先选一个 `B ≥ 0` 和公共 epsilon。
对实际 first-start compact policy 及实际 second-start source bank，选择同一个源参数 rho 和固定 fine mesh tau 后，充分大偶数 N 满足

\[
\begin{aligned}
\Pi_N\left(3V_A(N)+V_{H,\rm old}(N)
 +(C_{\rm restore}-\delta)\frac{\mathfrak S(N)}{\log N}\right)
 +3\operatorname{PPtail}_A(N)+\operatorname{PPtail}_H(N)-\eta H_N
 \le 3U_1(N)+U_2(N).
\end{aligned}
\]

第一系数来自 `retainEven (compactPlan Sa Ta rho) ...`，第二系数来自实际 `sourceBankRestoredPolicy Sh bank buffer rho N`。
主项中的第二起点已经写成恢复前密度加认证增益；第二个 PP 尾项仍使用**恢复后的实际物理系数**。
两个系数共用该计数定理自己的 epsilon、tau、rho，并各自保留严格 `299/500` 支撑结论。

中间出口 `exists_sourceBank_restored_certified_count` 保留原来的两个 `sharpError`。
它以 δ/9 调用原已验收计数入口：已有 beta 与 rounding 支付合计 `8δ/9`，恢复差值的收敛余量为 `δ/9`，总共恰为 δ。
最终出口再把中心损失与经典/均值修正分别取 η/2，总共恰为 η。所有符号和 `3+1` 权重保持。

原恢复核的因子 4 已包含在 `C_restore` 中。这些定理仍处于 raw/physical density 和 `3U1+U2` 单位；
最终 Chen 泛函中的整体 1/4 尚未在这里执行，不能额外乘或除一次。

## 同一个 rounded rho 的经典范围与均值修正

`P5OriginalStartsClassicalTail` 首先从真实 small/rough 支撑的互素乘积证明完整物理模数平方自由，并证明它与实际目标 N 互素。
公开实际族的最终定理不留自由的系数一有界、平方自由、互素或支持帽假设。

`compiledTailModuli` 对完整物理模数 q 使用严格尾部条件

```lean
panModulusCutoff N B < q
```

再删除同一个实际 rounded 系数为零的项。其补集是包含端点的 `q ≤ panModulusCutoff N B`。
`compiledTailPP` 为

```lean
Part3.primeProductSignedError 1 N N
  (compiledTailModuli B epsilon N z tau policy)
  (P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N))
  (P5S1SingletonPP.singletonWeight N (fun _ => 1))
```

它保留原 inclusive prime prefix、精确 coprime mean 和实际 signed rho。
没有把未舍入的 `actualLowerSmallRoughRho` 代入 rounded compiler 位置。

短模数项直接复用原 `eventually_prefixAP_short_paid` 的数学证明；仅在原 U5 模块末尾公开 alias `eventually_totalPi_short_paid`，原文件全部字节保持为前缀。
尾部的 total-pi mean 与精确 coprime mean 之差，由既有 `abs_singleton_PP_sub_total_pi_error_le` 支付完整 prime-divisor correction，
上界为 `4 * (1 + log(max 1 Q))^2`。实际非零支撑给出 `Q ≤ N`，再由原 power-log 预算支付任意 η。

公开定理 `eventually_sourceBank_restored_starts_sharpError_sub_tailPP_normalized` 在所有实际 coarse policy、buffer、epsilon、tau 之前统一选择 B 和最终阈值，并证明

\[
\left|(3E_A+E_H)-(3\operatorname{PPtail}_A+\operatorname{PPtail}_H)\right|\le\eta H_N.
\]

其内部每项取 η/4，权重 `3+1` 后恰为 η。该差估计不证明 PP 尾项本身小量。

## 源码修复与依赖复用

`P5PrimeDivisorMeanCorrection` 的全部原定理陈述保持不变。为使真实源码在固定环境编译，修复了三处局部证明表达式：
predecessor 注入中的 beta reduction、harmonic/log 线性比较的加法顺序、以及绝对值改写对 totient 的明确定位。
这十四条既有声明的重新验收不计为十四项新增数学结果。

当前 P1 库缺少 U5 的两个直接 provider，因此从当前仓库原字节补编 `P5OriginalU5PhysicalSupport` 和 `P5OriginalU5ProjectionReserve`。
检查了该入口 146 个项目模块的依赖清单，只补所缺对象，没有重建全仓库或修改两份 provider 的源码。

## 验收记录

最终任务 `job_e6198a19dbec4d34bb9c4f05201e0a81`，状态 `succeeded`，退出码 0；用时 102.485 秒，记录的进程树峰值 RSS 为 7,190,425,600 字节。
全部七个模块使用 `-j1 -M14000 -DwarningAsError=true -DautoImplicit=false`，随后逐个运行独立 `leanchecker`。
35 条声明的传递公理并集仅为 `propext`、`Classical.choice`、`Quot.sound`。
新增源码与改动源码没有引入公理，也未使用 `sorry`、`admit`、`native_decide` 或 `unsafe`。

| 模块 | 严格编译（秒） | 独立重放（秒） | 退出码 |
|---|---:|---:|---|
| `P5PrimeDivisorMeanCorrection` | 7.999 | 7.261 | 0 / 0 |
| `P5OriginalU5PhysicalSupport` | 6.751 | 6.856 | 0 / 0 |
| `P5OriginalU5ProjectionReserve` | 6.486 | 6.439 | 0 / 0 |
| `P5OriginalU5ClassicalBV` | 6.536 | 7.367 | 0 / 0 |
| `P5OriginalStartsClassicalTail` | 7.405 | 6.804 | 0 / 0 |
| `P5OriginalSourceBankCertifiedGain` | 6.186 | 6.902 | 0 / 0 |
| `P5OriginalSourceBankCertifiedCount` | 6.586 | 7.512 | 0 / 0 |

[原始验收回执](20261201-certified-starts-receipt.json)、[公理输出](20261201-certified-starts-axioms.log)、
[任务元数据](20261201-certified-starts-job.json) 和 [审计入口](AuditCertifiedStarts.lean) 已同源码归档。
回执 SHA-256：`3c983ea3154a305b11d59cb949e90423c6ccf48ff4433bf85e8d7af6c08f9a6b`。
根任务再次将七份当前源码与回执逐一绑定，检查 35 条声明、公理集合、所有编译/重放退出码及原 F073 Final 对象哈希。


本轮三个新目标模块、两个发生改动的既有模块，以及两个原字节直接 provider 均纳入最终编译/重放。
审计清单还包含原 F073 整数目标和实际积分下界。Python 仅作调度、哈希检查和回执导出，不计作 Lean 证明。
独立重放指这些目标模块在固定导入环境中的 `leanchecker` 重放；未声称重新构建或逐一重放全部传递依赖，也未运行完整仓库 CI。

## 仍开放的精确义务

**本轮新增完整锁定公式关闭数为 0。** 已完成的是以上实际供应者与消费链。

| 义务 | 当前状态 |
|---|---|
| F073 全部 98,668 盒、精确整数目标、实际恢复积分 | 保持已验收；本轮只复用。 |
| 实际恢复 raw/physical 密度中的完整认证增益 | 本轮接通，无自由积分或密度下界假设。 |
| 实际 `3U1+U2` 中的恢复增益与经典/均值修正 | 本轮接通；保留确切同系数 PP 尾项。 |
| F072 W 分支许可和完整原始旧策略 | OPEN。当前 `formRankEligible (3, .wSlot _) = False`；不能把 upper/joint W16 的许可当 lower starts 的许可。 |
| 完整原始旧策略的已保存数值基底 | OPEN。任意 `CandidateBank` 不等于认证了 `3*savedL1 + savedL2 + ordinaryStartChange - removedH248 + weightedSixIntegrals`。 |
| F043 同一实际 rounded rho 的长模数 PP 小量 | OPEN。经典支付、均值修正及支持界不替代该分布估计。 |
| 完整 F075、hstarts、hLower、主线 C | 未宣布关闭。 |

## 复验

使用固定 Lean `4.33.0-rc1`、Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
当前隔离目录复用上一轮已验收库，并将原 F073 generated namespace 合并到同一个 `ImbalancedChen` 搜索根，
不能用不同的部分 namespace 覆盖真实 Mathlib 或项目 provider。

```bash
export PATH="/workspace/toolchains/lean-4.33.0-rc1-linux/bin:$PATH"
export LEAN_PATH="$LEAN_PATH:/workspace/mainline-c-f075-certified-gain-20261201/lib"
python3 /workspace/mainline-c-f075-certified-gain-20261201/verify_restored_rounding.py \
  --source-root /workspace/mainline-c-f075-certified-gain-20261201/src \
  --output-lib /workspace/mainline-c-f075-certified-gain-20261201/lib \
  --audit /workspace/mainline-c-f075-certified-gain-20261201/AuditCertifiedStarts.lean \
  --out /workspace/mainline-c-f075-certified-gain-20261201/verified-final \
  --certified-starts
```

`ImbalancedChen.F073Auto.Final` 是既有生成证书模块，其源与对象仍由 F073 流水线提供，详见 `../f073/README.md`。
本次验证器要求其已接受对象 SHA-256 精确为
`a51438ad2863a43175832c53e9f733cbfa48462d130d369ac07556f57670c179`。
新环境若没有匹配证书，须恢复原流水线及回执；不能以本轮的消费者编译替代全量数值认证。
