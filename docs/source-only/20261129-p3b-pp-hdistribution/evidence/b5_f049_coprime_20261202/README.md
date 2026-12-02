# B5：F049 严格质量公式验收与 F044 实际修正供应者

## 本轮结论

**原冻结公式新增闭合 1 条：F049。S1 所需公式新增验收 1 条：同一 F049 在 b=3/4 的实例；两项统计不相加。hUpper、主线 B 和最终计数根仍为 OPEN。**

F049 的实际质量极限已经覆盖全部 `0<b<1`，强于冻结稿所需的 `1/2<b<1`。本轮直接复用已有无条件 PNT/Mertens 质量供应者，只补上冻结稿 `rq<N` 与现成源 `rq≤N` 之间的单点端点，然后完成精确源、编译、公理、声明图和独立回放验收。

F044 得到当前实际 compact 系数下完整的 prime-slot 算术估计及同 W 质量前提下的 `o(H_N)` 定理。**原 F044 和 S1 全 G1–G16 策略仍为 OPEN**：当前第三祖先冻结的 compact 系数与原稿更深层策略的最终系数尚无身份桥；原 limsup 到新终端 `hMass` 的 Lean 适配和其他实际 W 的实例化也未完成。

F041 得到实际振幅 Fourier 分离、正确正规化及 coprime packet 平方质量分割的纸面推导；本轮没有把这些纸面推导计为 Lean 或原公式闭合。

本轮没有新增有限数值证书覆盖，没有修改冻结 F 编号、手稿陈述、旧常数、short 锁表或项目总看板数字。

## 1. 固定来源与当前预算

| 项目 | 固定身份 |
|---|---|
| 工作仓库/分支 | `UyNewNas/goldbach-formalization` / `codex/line-b-m001-actual-s1-20261201` |
| 基础提交 | `a87d67baf3f2c95b548695870e027da820a7a02f` |
| 基础 Git tree | `352922b39a83159c957ff3b88f3144ae9e43de2a` |
| 原式锁表 | `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` |
| 冻结手稿 | `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` |
| argument.tex blob | `90234d94460f1d7d59982635d7bf54c9b19250da` |
| analytic-appendix.tex blob | `7cf3bbb16cd8924565eb439e474e0674f04631da` |
| 技能规则 | Goldbach Fast Formalization 0.1.5 |
| Lean | 4.33.0-rc1，既有固定工具链 |
| Mathlib | `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| Goldbach/MathlibNt 输入基线 | `09b97db5764ade1246bfb77206baa1b124760958` |

S1 继续采用已校准候选：`b=3/4`、`K1=3380883/500000=6.761766<K*=6.761767`、G1–G16、原两份上界误差和未配对十一项 W。`K0=6.7619` 仍只作下界根成本参考，不能套用现有动作表作为已认证上界。本轮 F049 证明不依赖这些数值预算；也未新增 K1 常量包装。

冻结原式见 [argument.tex](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/argument.tex)，当前分类见 [FORMULA_LOCK_1106.md](https://github.com/UyNewNas/goldbach-formalization/blob/3d34cbc3cd9982c6664e3666f6edf6299f45a458/docs/FORMULA_LOCK_1106.md)。

## 2. F049：实际严格源质量闭合

冻结公式为

\[
J_b=\int_0^1dy\int_{b/(1+b)}^{1/2}\frac{dt}{t(1-t)}=\log(1/b).
\]

令 `S_N=realHalfProductSource b N (manuscriptHalfProductCutoff κ N)`。源中保留原来的全部条件：素数 r、q，`r≤q`，严格 `q^b<r`，以及 `2N^(1−κ)≤rq≤N`。源按乘积整数计数；现成 `realHalfProductPairs_card_eq` 以有序素因子唯一性证明它与有序素数对等势，平方 r=q 也只计一次。

已有无条件供应者：

```lean
ImbalancedChen.tendsto_realHalfProductSource_manuscriptCutoff_mass_of_suppliers
```

直接调用锁定依赖中的真实 PNT 和加权 reciprocal-prime Mertens 定理，不含 `hPNT`、`hMertens`、`hDensity` 或 `hPP` 入参。实际 smooth outer mass 消费者已在原代码中调用此供应者，无需重建质量或二维积分框架。

新增 `ImbalancedChen/RealHalfProductMassEndpoint.lean` 证明

\[
S_N^{<}=\{m\in S_N:m<N\}=S_N\setminus\{N\},\qquad
\bigl|\#S_N^{<}-\#S_N\bigr|\le1.
\]

复用已有 `cutoff+1` 微小误差预算后，得到精确终端：

```lean
ImbalancedChen.tendsto_realHalfProductSource_strict_manuscriptCutoff_mass_of_suppliers
    {b κ : ℝ} (hb : 0 < b) (hb1 : b < 1) (hκ : 0 < κ) :
    Tendsto (fun N : ℕ =>
      (((realHalfProductSource b N
        (manuscriptHalfProductCutoff κ N)).filter (fun m => m < N)).card : ℝ) /
          ((N : ℝ) / Real.log (N : ℝ)))
      atTop (𝓝 (Real.log (1 / b)))
```

`AuditF049Endpoint.lean` 还直接检查了原双积分等式：内积分调用既有 `halfProduct_integral`，外层 y 积分是长度 1 的常数积分。这个验证 example 不计新供应者或第二条公式。

**验收范围：**F049 原精确总质量及其 S1 实例。没有额外因子 2，没有把 H_N 或 singularSeries 误作无筛质量尺度，平方一直保留。一般二维密度 F048、全部径向 uniform limit 和最终 bad 上界 F050 不由此自动闭合。

## 3. F044：完整算术与渐近供应者，原式范围仍开放

两个新增模块位于既有 source-only B 目录的 `ImbalancedChen/` 下：

- `P3BActualCoprimeMeanCorrection.lean`；
- `P3BActualCoprimeMeanCorrectionTerminal.lean`。

第一步是原始素数槽的真实 reciprocal-totient 预算。对 p 为素数、q>0、p|q，先证 `φ(q)≥(p−1)φ(q/p)`，再利用 q↦q/p 的单射性与已有常数 4 的 reciprocal-totient 总预算，得到

\[
\sum_{\substack{q\in Q\\p\mid q}}\frac{|\rho(q)|}{\varphi(q)}
\le\frac{4(1+\log\max(1,D))}{p-1}.
\]

对当前 actual compact policy 的原 `attachedUpperModuli` / `attachedUpperCoefficient`，已证明的 active support 给出 `q≤N^(299/500)≤N` 和 `|rho|≤1`。对 k 个原始素数槽作 union bound，得到

\[
\left|\sum_q\frac{\rho(q)}{\varphi(q)}(X_W^{(q)}-X_W)\right|
\le8kX_W N^{-a_*}(1+\log N).
\]

这里 W 非负，rho 保持可带符号；主定理没有自由 `hcoprime`、`hBudget`、任意 rho 或待证 support 预算。完整 labelled carrier 包括重复素数、乘积=N 和乘积>N，未删对角或引入 tau(0)。

第二个模块接同一 W 的明确前提

\[
\exists C\ge0,\quad\forall^{\!\mathrm{ev}} N,\quad
2\mid N\Longrightarrow X_W\le C N/\log N.
\]

原有限界因此至多 `16kC N^(1−aStar)`。固定 `aStar>0` 后，直接调用已有 `eventually_powerLog_le_singularNormalization`，证明任意 tolerance>0 下最终偶数 N 满足 `|Correction|≤tolerance*H_N`。没有假设所求 correction、PP 或 density。

**为什么不计 F044 闭合：**当前系数在第三祖先冻结 level；冻结稿包含第 4/5/6 层及选中第 8 层改动，原稿还只给一般 `|rho|≤M`。没有证明这两套实际系数相同，也没有证明当前 compact 系数已覆盖 S1 所选 G1–G16。原 even-limsup 到 hMass 的纸面推理成立，但本次未新增对应 Lean 适配或其他 marked/switched W 的实际实例。当前 bad smooth pair 已有精确零修正，不为它重复添加包装。

独立范围审查保存在 `F044_independent_scope_review.md`；原 F044 和 F044-S1 继续 OPEN。本次接受的是其必要算术供应者，而非全策略或正乘积总消费者。

## 4. F041：实际振幅与 packet 分割的纸面推进

推导从已验收的实际 Poisson 项 `D/c * ψ̂(mD/c) * S(...)` 出发。移出 D/C 后，用 Kuznetsov 的分母 c√z 正规化，外因子为 **C√Z**，振幅保留

\[
\sqrt\zeta\,
\psi\!\left(\frac{\sqrt{vw/\zeta}}{\eta}\right)
\widehat\psi\!\left(\sigma\frac{PD}{C}\eta\sqrt{v\zeta/w}\right).
\]

报告对实际固定 Schwartz Fourier 变换证明全部所需导数在 r=PD/C≥0 上一致控制。三变量 Fourier 分离保持所有 level 共用 `1_I(m)e(k1*m/(4P))`。分离前须先利用原 ψ 的支撑扩展 c 求和；每个分离项仍由新测试函数支撑限制到 c≤20C，但不能逐项保留原 sharp c carrier。

另一个必要点是：保留 coprime packet 条件定义 Cν² 时，唯一 smooth/coprime 分解给出 `Σ Cν²=B²`；放宽后的 Bν² 会重复计数，不能直接代替这个分割。已有 `packet_power_cancellation` 负责后续标量消去，不重写。

这些是可审查的纸面推导，未作为新的 Lean 验收。实际 Kuznetsov/spectral array、原经典输入的适用核验、regular/exceptional 范数估计及 Eq24 仍缺；F041/F043 和实际 signed PP 均保持 OPEN。

## 5. 实际验证与信任边界

P2 隔离目录：`/workspace/line-b-manuscript-f049-20261202-b5`。只复用既有固定缓存及 namespace overlay，没有删除缓存或复制整个依赖树。

**十个模块分别取得匹配同一源字节和对象哈希的 fresh compile 与独立 leanchecker 回执：**

`HalfProductGeometry`、`RealHalfProductSource`、`RealHalfProductMass`、`RealHalfProductMassSplit`、`RealHalfProductMassSuppliers`、`RealHalfProductMassEndpoint`、`PowerErrorBudget`、`TotientReciprocalBudget`、`P3BActualCoprimeMeanCorrection`、`P3BActualCoprimeMeanCorrectionTerminal`。

典型实际命令是固定 `LEAN_PATH` 下的

```text
/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean -o lib/ImbalancedChen/<Module>.olean ImbalancedChen/<Module>.lean
/workspace/toolchains/lean-4.33.0-rc1-linux/bin/leanchecker --verbose ImbalancedChen.<Module>
```

完整绝对命令、cwd、退出码、耗时、日志、源/对象 SHA 均在 `compiler/logs/*.receipt.json`；上面只是可读的命令形状。该 leanchecker 的成功输出是 `replaying ImbalancedChen.<Module>` 且退出 0，不捏造其他成功标记。

两份公理审计共检查 12 个指定声明，结果仅有 `propext, Classical.choice, Quot.sound`。F049 和 F044 的声明图分别展开了 **115** 和 **306** 个项目声明，并分别记录 type constants 与 proof-value constants；导入的外部声明作为边界叶节点明确保留。

| 云任务 | 实际结果 |
|---|---|
| `1268af3f968d40b293d4626cf1abfd18` | 五个原质量模块重新编译、公理/图审计、独立回放，exit 0 |
| `5c639fee530941bb8236461d40157fa1` | endpoint 编译通过；F044 首轮在绝对值重写的类型匹配处失败，整体 exit 1 |
| `8e273ff3691b4cd4aab5bcff0c6122a4` | 保留 signed rho 修正重写；F044 有限界和 endpoint 完整审计通过，exit 0 |
| `6e4ee20f1e9147b19cda6e401fb703cc` | 两个原预算模块、两个最终 F044 模块编译/公理/图/独立回放通过，exit 0 |

所有四个任务日志均未截断。失败首轮和成功后续保留在 history 与任务状态中，没有把混合失败任务标为整体 PASS。

**明确边界：**这是固定依赖环境中的 targeted builds 和上述十个模块的独立 replay，不是整个仓库、全部 Mathlib 或全部外部输入的 clean rebuild/replay。PNT、Mertens、SmallRosser 等现成输入对象保持已记录固定缓存边界。新源筛查与公理审计均未发现新增 axiom/sorry/admit/native_decide/unsafe 数学入口，但不称“无公理”。

`acceptance.json` 和本 README 是最终验收记录。`compiler/` 及子代理审查报告保留各自生成时的历史状态，部分中间文件仍写 pending/SOURCE_ONLY；不能把历史快照覆盖最终回执，也不能反向声称子代理执行了 root 的编译。

## 6. 终端变化与剩余必需工作

| 目标 | 原缺口 | 本轮验收 | 仍缺 | 根状态 |
|---|---|---|---|---|
| F049 / F049-S1 | 真实全 b 质量供应者未独立验收；严格 m<N 端点未绑定 | 复用真实 PNT/Mertens 质量；补单点端点；原积分与单计数；完整指定验证 | 此质量公式无剩余自由分析前提 | SOURCE_CLOSED |
| F044 / F044-S1 | 一般原始素数槽修正；最终真实 rho 身份及范围 | 当前 actual compact 系数有限界和同 W hMass 下 o(H_N) | 最终深层 rho 身份、原 limsup 适配及所用其他 W 实例 | OPEN |
| F041 / F043 | actual spectral estimate / signed PP | 实际振幅与 coprime packet 纸面推导，准确定位下一算术祖先 | 实际谱表示与范数、Eq24、真实分布消费者 | OPEN |
| S1 hUpper(K1) | 同 rho density、retained modes；最终策略范围 | F049 质量必要祖先完成 | 实际 density(K1)、signed PP/modes、所选策略同一性 | OPEN |
| 最终 D_(3/4)(N)>0 | hUpper、hLower 及同源组合 | 本轮不宣称终端闭合 | 真实上/下界与正余量的完整输入 | OPEN |

下一项有源定义、且不需要假设 Eq24 的谱祖先，是对 `f041BetaImage` 的真实非零 dyadic 子集证明 coprime packet 平方质量分割，保留原 `f041ActualBeta`、符号及每个 fibre 的唯一性。深层系数身份需与 A 的实际 G1–G16 策略核对；不能用另一个名义上界或有条件 density 消费者绕过。

