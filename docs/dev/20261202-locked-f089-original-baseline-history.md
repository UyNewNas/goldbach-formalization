# F089 — 原始基线与同一历史的 cap 连接

新增连接状态：DEPENDENCY_AUDITED，并已通过独立目标内核回放。
F089 正式目标状态：OPEN。新增完整 F 闭合数：0。

## 唯一正式目标

固定 `K0 = 67619 / 10000 = 6.7619`，F089 保持冻结稿的

\[
C_{K_0}=C_{11}+P+\frac14\left[B_{\rm ord}-H_{\rm rem}
 +\sum_{r=3}^{5}(3I_r(a_s)+I_r(h_s))+T_{h_s}\right].
\]

稿源为 `UyNewNas/chen-imbalanced-semiprimes` 的
`b09e5791235ea2249ebc100db9d728251b276efa`，
`paper/release-20261106/en/numerical-appendix.tex` 的原始六积分与
`C_{K_0}` 组合，以及
`proof-library/source/lower-start-joint-finite-approximation.tex`。
工作基底为 `UyNewNas/goldbach-formalization` 的
`4d3db72fdd888204bd8e94b71675e1237a6994ee`，授权分支
`codex/mainline-c-f072-20261201`。

F089 仅保留以下三项终端检查。局部 cap 连接不增加新的终端目标。

| 终端检查 | 本轮处理及仍需完成的部分 |
|---|---|
| 1. 六积分适用于已认证的完整原始历史 | 复用现有六项固定有限策略的积分极限；本轮只补实际第三、第四、第五 cap 的共同点态连接及实际父层历史。仍需共同加权积分的逼近与原六项数值证书的适用性。 |
| 2. 与其他项组合保持原符号、预算和极限次序 | 复用现有 `directAtK0`，保留 `P` 在四分之一之外，完整扣除 `H_rem`，六项使用准确 `3+1` 权重，恢复项只计一次。本轮不消耗任何最终数值余量。完整 `B_ord` least-prime 分解对应与 `H_rem` 上界的实际供应仍须核对、补齐。 |
| 3. 证明原始 `C_K0` 基线，再交给 F090 | 保持 OPEN。现有有理重构不是实际解析下界；在前两项完成前，不将 `directAtK0_value` 或 `adopted_baseline_value` 当作 F089 闭合。 |

## 直接复用的已有供应者

- `P5OriginalLowerGainOddIntegral.tendsto_actualLowerStageGain_grouped_normalized`
  已在同一个 `m,e,rho` 下，合并两个起点的三、四、五层实际 gain，
  沿正偶数 `N` 取极限，权重恰为
  `3*(I3a+I4a+I5a)+(I3h+I4h+I5h)`。
  不重写另外六条积分极限或 grouped 包装。
- `P5OriginalLowerGainResidual.lowerGainDensity_old_eq_ordinary_add_gains`
  与 `tendsto_lowerGainDensity_grouped_two_normalized` 保留同一实际策略的
  普通基底及三个 signed ordinary residual gains。
- `P5OriginalLowerGainIdealThird.lowerGainThree_ideal_enclosure`
  与 `lowerGainFourOld_ideal_enclosure` 原样复用；不另写第三层逼近。
- `P5OriginalLowerGainTentStability.lowerGainFourNew_ge_tent` 与
  `lowerGainFiveNew_ge_tent` 原样复用，处理具体原始掩码的整盒稳定性。
- `P5OriginalLowerGainCertificateRestriction` 的非负性和子域比较继续复用。
- 已认证的恢复项使用 `sourceRestoreIntegral_bound`、
  `exists_originalLowerSource_certified_raw_gain` 及其实际物理密度供应者。
- `P5OriginalCoefficientArithmetic.directAtK0`、
  `directAtK0_eq_adopted_add_surplus`、`baselineContinuation` 与
  `adopted_baseline_value` 保持原样；不增加 F089→F090 算术封装。

这些文件名用于定位；lower gain 声明的实际命名空间为
`ImbalancedChen.P5OriginalRestoreThirdEnvelope`。

## 本轮唯一新增连接

新增 `ImbalancedChen/P5OriginalLowerGainIdealSuccessors.lean`。
第四层保留全部原始新槽掩码 `8..15`，第五层保留 `16..31`。
每个新端点必须满足严格 full、inherited-selected、own-selected 支撑。
函数在历史域外只是全域扩展，不给予新的历史准入许可。

`lowerSource_candidate_idealSupport` 证明实际有限表选中的整盒分支在盒内
实际点有严格支撑，且 buffered cap 不超过原 tent 端点。
反向从实现理想最大值的合法分支的有限严格门槛，自动推出正容差
`delta > 0`；正容差不是未实例化的外部输入。
继承或并列分支直接保留父 cap，尤其不删除 `C4=C3` 的区域。

令

\[
d=\frac{w-\epsilon}{m+1},\qquad
E=\rho+\frac72e+\frac{21}{2}d.
\]

在 `2e+27d/2 <= delta`、原第三历史余量及

\[
t_1+t_2+t_3+3t_4+E+6d<C_3
\]

下，`lowerGainFour_ideal_enclosure` 和
`lowerGainFive_ideal_enclosure` 使用同一实际表证明第四、第五 cap 都满足
`C_r-E <= finiteCap_r <= C_r`。
第四历史随后在实际有限父 cap 下核验；不能直接用理想父 cap 许可它。
继承误差不增加，活跃候选损失 `2e+(3/2)|I|d` 被同一个 `E` 覆盖。

`tendsto_lowerGain_joint_caps` 对同一个实际细化序列
`m_n,e_n,rho_n`，在原误差条件、`e_n,rho_n,d_n→0` 及固定严格准入
compact 点下证明三个 cap 共同收敛，
并最终满足实际父层的第四整盒历史余量。前缀网格严格投影，
父 cap 不随后续坐标重算。它没有交换算术 `N` 与策略细化参数的极限，
也没有断言第四、第五单独 gain 单调。

本结果与已有固定策略的 `N→∞` 六积分极限不同；它只补两者之间
缺失的实际 cap／历史连接。不将点态 cap 收敛计作积分或数值证书闭合。

## 核验

- 最终任务：`job_b05166b55edc4221b79bdf4f378f7139`，实际退出码 0。
- Lean `4.33.0-rc1`，Mathlib
  `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；在实际工作环境核对版本与提交。
- `lean -j1 -M14000 -DwarningAsError=true -DautoImplicit=false`
  编译目标源码，退出码 0，9.621 秒。
- `leanchecker ImbalancedChen.P5OriginalLowerGainIdealSuccessors`
  独立回放本轮目标，退出码 0，9.540 秒。
- 审计文件严格编译，退出码 0，5.269 秒。
  6 个新增公共定理和 2 个复用出口的依赖检查都只有
  `propext`、`Classical.choice`、`Quot.sound`。
  同时在编译环境内 `#check` 三个原有 rank 极限及其 grouped 出口，
  确认固定同一 `m,e,rho` 与准确 `3+1` 权重。
- 新源码禁用构造筛查通过；没有新增非标准公理。
- 源码 SHA256：
  `4bced705ddda74411bad2e1e6a4882d7d2df79a3ba3b1148c85225bfaed75955`。
- 编译对象 SHA256：
  `3e4bc246c85af8ee2564aeb8ae01df2d93e0e271eec963b5e08f5aa7dce628bf`。
- Git 源码 blob：`ed1f373078424949dd6a5ace7fa61a3479cb23b2`。
- 已有第三层供应者源码 SHA256 与先前已验收字节匹配：
  `465dd5194a92ea24588b4f1cb8389db75fed8a20caf05c0625b66ba1ef7bd4fd`。

本轮是目标模块严格编译、传递公理审计及目标内核回放；不宣称重新
构建整个仓库或重放所有 Mathlib 导入，也未重算原恢复数值证书。
完整命令和实际输出见同目录的 receipt、audit 与 verification 文件。

## 下一项实际连接

直接使用现有 grouped 积分极限和原数值证书，连接同一完整历史的共同
加权泛函；随后将其与原 `B_ord-H_rem`、`C11`、`P`、`T_hs` 的真实供应者
接到现有 `directAtK0`。在这一连接闭合以前，F089 和对 F090 的实际基线
供应均保持 OPEN。
