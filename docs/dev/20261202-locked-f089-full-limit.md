# F089：完整历史积分去截断与同一策略的原恢复项

## 本轮结果与验收边界

本轮闭合两个必要祖先：六项完整原历史积分到共同有限策略的逼近，以及这些增益与原认证恢复项在同一策略、同一 rho 上的联合 N 极限。原第三/第四层 cap 逼近、六项固定策略 N 极限、B_ord 与 H_rem 的已验收供应者均复用。

**新增完整锁定 F 公式闭合数：0。F089、实际 C_K0 基线与其对 F090 的供应仍 OPEN。** 本轮没有把恢复的 Python 源码、外部记录或几何重建计作新的 Lean 数值格验收。

基底提交：`f8a20ff37b3668b47cd1b5dd70caf6d77898244b`。分支：`codex/mainline-c-f072-20261201`。日期：2026-12-02。

严格保留校准式：

\[
C_{K_0}=C_{11}+P+\frac14\left[B_{\rm ord}-H_{\rm rem}
 +\sum_{r=3}^{5}\bigl(3I_r(a_s)+I_r(h_s)\bigr)+T_{h_s}\right],
\qquad K_0=6.7619.
\]

## 1. 六项完整积分真正回到原历史

新增 [P5OriginalLowerGainFullLimit.lean](../../ImbalancedChen/P5OriginalLowerGainFullLimit.lean)。三个 full integral 定义使用原 `lowerGainIdealThird/Fourth/Fifth`、原 profiles 与原历史门，在完整正盒上把非有序/不合法部分置零。没有另造可自由选择的行库或 parent cap。

三个公开可积性出口为 `integrableOn_lowerGainIdealThreeKernel`、`integrableOn_lowerGainIdealFourKernel`、`integrableOn_lowerGainIdealFiveKernel`。三个去截断出口为 `tendsto_lowerGainIdealThreeIntegral_cutoff`、`tendsto_lowerGainIdealFourIntegral_cutoff`、`tendsto_lowerGainIdealFiveIntegral_cutoff`；每个均对真实 `CompactStart` 无额外分析假设成立，因而同时供应原 a_s、h_s 两个起点。

证明使用已存在的真实筛函数二次尾界。设

\[
\nu=249/448,\qquad h_s=19/125,\qquad
d=\frac{\nu-3h_s}{3}=\frac{1863}{56000}>0.
\]

原第三历史门、第四 own-cube 历史门及第五层继承关系，给三个旧 profile 的分子保留正余量。第五层保留完整第四 cap，利用 `t_5<t_4` 及第三父层的 cube gate 得到至少 d 的余量。归一化保持原系数 4；奇数层取上筛 parent 减 child，第四层取下筛 child 减 parent。

由实际 gap 尾界与紧处粗界，原非负核被

\[
\frac{36}{d^2}\,mathbf 1_{t_1>\cdots>t_r}
\prod_{i<r}\frac1{t_i}
\]

支配。在有序正域上，倒数前缀又不超过

\[
\prod_{i=1}^{r}t_i^{-(r-1)/r}.
\]

每个一维指数均大于 -1，故支配函数可积。随后直接使用递增可测集合上的积分极限，去掉共同正截断。本轮证明绝对可积性与去截断；**没有认领手稿更尖锐的 O(epsilon·log^(r−1)) 尾误差公式**，该速率也不是本次存在型逼近消费者的前提。

共同截断明确取 `epsilon_n = 1/(100*(n+1))`。完整 cap 和 kernel 对 `CompactStart.epsilon` 的独立性从原定义证明，起点与历史保持原样。

## 2. 最终有限策略接口暴露正确的量词

`exists_originalLowerGain_common_full_limit` 接受任意正的 `rhoMax`，返回共同 `Ta, Th, m, e, rho`，同时给出：

- 两个原起点绑定以及 `Ta.epsilon = Th.epsilon`；
- 两个实数 cutoff 均不超过 1/100；
- `e>0`、`0<rho≤1/2500`、`rho≤rhoMax` 和两条原 mesh 约束；
- 原 3+1 加权有限积分与六个 full integral 的误差小于 eta；
- 这个固定实际策略的原算术 N 极限。

给定 rho 上界是恢复项的真实应用所必需。内部只将既有共同序列的 rho 改为 `min rhoMax e_n`，复用 `tendsto_lowerGain_grouped_compact` 和 `tendsto_actualLowerStageGain_grouped_normalized`。没有增加 uniform-in-rho 分析，也没有重写第三/第四层逼近或六个 N 极限。

选择顺序保持：先指定恢复历史允许的 rho 上界，再以 eta/2 选共同正 cutoff，再以 eta/2 选有限策略，最后对该策略取 N 极限。eta 是整个 3+1 增益单位；进入 F089 后仍乘原外部 1/4，贡献误差 eta/4。

## 3. 原 T_hs 与六项增益使用同一 rho

新增 [P5OriginalLowerGainFullRestore.lean](../../ImbalancedChen/P5OriginalLowerGainFullRestore.lean)。

此前恢复出口另行存在一个 rho，不能与六积分出口存在的 rho 默认相等。本轮的 `tendsto_originalLowerSource_restore_at_rho` 接受调用方的实际 rho 和原 source-bank 历史门，直接复用既有 `tendsto_originalLowerSource_restored_slab`、原有限不交求和与真实恢复策略等式。

真正的共同消费者是 `exists_originalLowerGain_common_full_restore`。它没有新增外部数学假设，依次执行：

1. 从固定原 `sourceBank_common_history` 取得一个正的 rho_H。
2. 以 `rhoMax := rho_H` 调用 full integral 消费者，取得同一个 m/e/rho。
3. 由 `baselineCap rho = nu-rho` 的单调关系，把所有原行历史继承至这个 rho。
4. 用返回的 epsilon≤1/100≤1/25，调用同 rho 的原恢复极限。
5. 将六项实际 `actualLowerStageGain` 的 3+1 总和与同一 Th 策略的 `restoredRaw-oldRaw` 相加，得到联合归一化 N 极限。

恢复前后的策略都使用 `originalLowerSourceTable Th m e rho` 与同一 `baselineCap rho`。恢复只计一次；没有让有限策略随 N 改变。

同一个最终声明还直接消费已有 `sourceRestoreIntegral_bound`，返回

\[
\frac{5900940623085383187303}{2^{80}}
\le\sum_{\mathrm{box}\in\mathrm{sourceBank}}
\int_{\mathrm{m800Region}(\mathrm{box})}
\mathrm{restoreKernel}(\mathrm{restoreCap}(\mathrm{box})).
\]

这就是联合极限右端出现的同一实际恢复积分。该原证书复用既有验收，本轮不重复计算其格覆盖。

## 4. 原 M1600 数值入口已恢复，但数值积分仍须内核验收

冻结论文仓库为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`。完整 2026-11-06 补充包已实际下载，并与该提交的 release SHA256SUMS 核对：225,601,793 字节，SHA256 为 `dcdd96cddfc28400995275385f75692d6ccfe594fc5b601e6df46e7f30fc5f5b`。

已按包内 MANIFEST 核对十个必要成员；八份生成器/记录的原始字节及选定 map 摘录保存在 [原 M1600 输入与审计](20261202-f089-original-m1600/README.md)。实际数值依赖收束到 `generator-0781.py`、`generator-0593.py`、`generator-0580.py`，不展开它们未被本入口调用的其他工作流。

从真实 producer 可确认，两条 core 方法都在旧 argument 超过 32 的部分截掉非负贡献，core 有统一下界

\[
r\ge\frac{\nu-2h_s}{32}=\frac{14101}{1792000}>1/1600.
\]

外框和 ordering strip 也从 1/1600 起，因此冻结第二实现的保留贡献可统一放在 epsilon=1/3200 的严格正紧域。这里报告的是实际源代码支撑；不是原积分 floors 已在 Lean 中认证。

从原 `histories` 的 AST 只提取有理几何规则并复现，得到：

| 起点 | 保留框 | 对角框 | visited | discarded |
| --- | ---: | ---: | ---: | ---: |
| a_s=417/5000 | 8,911 | 133 | 8,911 | 0 |
| h_s=19/125 | 29,652 | 224 | 32,046 | 1,198 |

数量、外框端点、末 partial bin、严格历史门与矩形排序全部与冻结输出吻合。该脚本没有运行 sieve table 或数值求积。

`record-0780` 的 limit=0 总和以精确有理数严格覆盖 `record-0572` 的原 I3 选值；h、a 的余量分别约为 2.93168e−9 与 5.86839e−10。合并仍用原 1/4 与 3/4 权重；本轮不采用新增益。Hybrid 在同片取两种 floor 的 max；diagonal 已含于 main，strip 已含于 total，不再次相加。

包内没有原两份 gzip witness，也没有其原 SHA 对应的 MANIFEST 成员；canonical 0776/0777 还缺原 run 所读的 witness_sha256。因此没有声称旧 witness 行集已逐行重放或原 run 可无修改直接运行。冻结第二实现自身由固定几何与三份源码生成新 floors，下一步可以严格证明其输出覆盖原保存端点，而无需把外部 `full_saved_history_cell_set_matched=true` 当成 Lean 证明。

## 5. 编译、传递依赖与源字节核验

环境固定为 Lean 4.33.0-rc1、Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。两个新模块和一个必需的直接依赖兼容修复均使用 `-j1 -M14000 -DwarningAsError=true -DautoImplicit=false` 严格编译。

直接依赖 `P4AActualSquaredGapDecay` 的缓存有既有 proof syntax 修复，但 C 源仍是旧 `.mul` 写法。本轮同步 `.fun_mul`/`Pi.mul_apply`，并把单目标 `field_simp <;> ring` 改成顺序调用，重新编译与独立重放。所有定义、声明类型、归一化与数值均保持。

十个公开出口做字面类型核对和 `#print axioms` 检查；仅出现 `propext`、`Classical.choice`、`Quot.sound`。实际消费者的类型常量与证明常量分别记录，原 source-bank 证书、共同 full supplier 与同 rho 恢复供应者确实在最终证明值中。

三个改动模块分别进行 `leanchecker` 独立内核重放。详见 [机器回执](20261202-locked-f089-full-limit-receipt.json)、[验收源](20261202-locked-f089-full-limit-audit.lean) 和 [实际日志](20261202-locked-f089-full-limit-verification.log)。文本筛查未发现新增 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe`；该筛查不替代上述传递依赖和内核检查。

## 6. 仅按三个终端检查记账

| F089 终检 / 真正消费者 | 本轮前的缺口 | 本轮已验收 delta | 仍须完成 |
| --- | --- | --- | --- |
| 1：六积分属于同一真实完整历史 | 只有固定正 cutoff 的共同积分逼近；原 M1600 输入未定位到实际 producer | 原三种核绝对可积、共同去截断、原 full 积分到同一策略；恢复原 producer/记录并确定其共同正支撑 | 六项原数值下界的定向算术、实际积分 floor 与完整域/parent cap 绑定；外部几何重建不等于内核认证 |
| 2：原符号、预算与极限次序 | B_ord/H_rem 已验收；恢复出口与六项出口分别存在 rho，无法直接装配 | 同一 m/e/rho 的六 gain 加原恢复项联合 N 极限，直接消费原 T_hs 积分证书；正确暴露 cutoff 上界 | C11、P 及原完整有号计数/分布输入与预算装配；继续复用 B_ord/H_rem，不改变负号或 1/4 |
| 3：严格 C_K0 基线供给 F090 | 原基线 OPEN | 两个必要祖先已接到真实消费者 | 完整 F089 基线仍 OPEN；不能把辅助出口当作 F090 的实际基线输入 |

新唯一 Lean 数值格覆盖数：**0**。本轮有理几何重建的 38,563 框只作为外部源审计统计。新增完整 F 公式闭合数：**0**。

下一处工作应直接接原 I3(a_s) 的定向 interval/log、chord/query 与实际积分 floors，再接其余原六项证书。共同完整历史、去 cutoff、原六 N 极限与同 rho 恢复连接均已有可消费出口，不应再为方便重写同功能第三/第四层逼近。
