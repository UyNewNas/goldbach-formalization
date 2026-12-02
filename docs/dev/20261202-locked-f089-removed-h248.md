# F089 — 原始 H_rem 整段积分上界

本轮新增实际积分供应者状态：**DEPENDENCY_AUDITED**，独立目标内核回放通过。
F089 正式目标：**OPEN**。F090 的实际基线供应：**OPEN**。
新增完整锁定公式闭合数：**0**。

## 校准后的唯一目标

固定 \(K_0=67619/10000=6.7619\)，继续保持

\[
C_{K_0}=C_{11}+P+\frac14\left[
 B_{\rm ord}-H_{\rm rem}
 +\sum_{r=3}^{5}(3I_r(a_s)+I_r(h_s))+T_{h_s}\right].
\]

只保留三个终端检查。本轮完成第二项中的原始 \(H_{\rm rem}\) 上界，
没有新建终端任务，也没有重写已验收的第三、第四层 cap 逼近或六项
固定策略的算术 \(N\) 极限。

| 终端检查 | 当前状态 |
|---|---|
| 六项积分适用于完整原始共同历史、继承 parent cap 和原数值证书 | 已有有限策略积分极限与完整 cap 连接继续复用。原六项选中 cell/strip 数值证书到同一历史实际积分的适用性仍待完成。 |
| 组合保持原符号、预算和极限次序 | 本轮证明完整原始 \(H_{\rm rem}\) 积分不超过原保存上端点，并核验负号和外部四分之一的应用方向。原 \(B_{\rm ord}\) 解析对应和精确预算、各实际供应者的最终组合仍待完成。 |
| 严格建立原始 \(C_{K_0}\) 基线并交给 F090 | OPEN。现有有理重构和本轮单项积分上界均不代表完整基线已成立。 |

## 新增的无前提实际定理

唯一新增模块为
`ImbalancedChen/P5OriginalRemovedH248Bound.lean`，唯一公共定理为

```lean
ImbalancedChen.P5OriginalRemovedH248Bound.original_removedH248_integral_le :
    4 * (∫ t in (25 / 224 : ℝ)..(19 / 125 : ℝ),
      Part5UpperTables.H248 ((1 - t) / (2 * t)) / (t * (1 - t) / 2)) ≤
        P5OriginalCoefficientArithmetic.removedH248
```

右端直接引用现有原始常量

\[
\frac{43198430030913582340978331223541}
     {2596148429267413814265248164610048}.
\]

结论没有外部积分下界、自由表格、未实例化的逐格证书或最终系数假设。
实际函数是原 `Part5UpperTables.H248`，表值是原
`H248Numerators`；节点处相邻最小值的定义保持不变。

## 原证书如何进入实际积分

冻结证书的 60 个分片全部保留，索引为 89 至 148，反向排列后恰好连续
覆盖 \([25/224,19/125]\)。每个分片的左右端点及原 Q80 表分子均在
Lean 中核对。59 次相邻区间拼接证明的是整个原积分，没有遗漏部分区间。

在每个开区间上，原查询 \((1-t)/(2t)\) 严格位于对应 H248 表格单元内，
由现有 `upperFloor_eq_floorValue_on_open_cell` 得到实际表值。
端点仅通过既有零测度端点积分等式处理。整体可积性来自真实有限表查找
及正分母权重。

对原表分子 \(n\) 及分片 \([l,u]\)，复用原仿射 primitive 得到精确项

\[
\frac{n}{2^{80}}\,8\log\!\left(\frac{u(1-l)}{l(1-u)}\right).
\]

随后调用现有 `P2ContinuousSieveRational.log_bounds 6`，
逐项向上舍入到 \(2^{-112}\)。60 项经内核核验的总上界为

\[
Q_H=\frac{86396860061827164681956662445798}{2^{112}},
\qquad
\texttt{removedH248}-Q_H=\frac{1284}{2^{112}}>0.
\]

该余量位于原 \(H_{\rm rem}\) 上端点内部；原上端点及 F089 的整体预算
保持不变。外部因子 \(4\) 已包含在 \(H_{\rm rem}\) 中，F089 再按原式
使用 \(-H_{\rm rem}/4\)。审计文件以精确类型核验

\[
-\texttt{removedH248}/4\le -H_{\rm rem}/4.
\]

## 稿源和代码基底

- 原稿仓库：`UyNewNas/chen-imbalanced-semiprimes`，
  提交 `b09e5791235ea2249ebc100db9d728251b276efa`。
- 原公式：`paper/release-20261106/en/numerical-appendix.tex`，
  `num:removed-defect`，blob
  `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
- 原证书：
  `verification/data/lower-start-convex-corner-transfer-independent-review.json`，
  字段 `removed_H248_pieces` 和
  `independent_removed_H248_interval`，blob
  `5a4807cb2e36d0096ba7b5ed8e60a808b814f2d3`。
- 校准公式锁：`short` 分支固定提交
  `e139be53476233d7e0c41ca452fbce04f9b2045c` 的
  `docs/FORMULA_LOCK_1106.md`，第 89 项。
- 代码基底：`8dbe47ad2734af5a0fa2981e42334850ad285d69`；
  授权分支 `codex/mainline-c-f072-20261201`。

## 实际核验

最终任务：`job_5b4933b4bfa9433c9ec1fa828365638d`，退出码 0。
Lean 版本 `4.33.0-rc1`，Mathlib 提交
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

| 核验 | 实际结果 |
|---|---|
| 完整目标，`warningAsError=true`、`autoImplicit=false` | 退出码 0；60.217 秒 |
| 精确声明、原上端点、负号及四分之一应用、依赖公理审计 | 退出码 0；6.668 秒 |
| `leanchecker ImbalancedChen.P5OriginalRemovedH248Bound` | 退出码 0；20.124 秒 |
| 新定理及四个复用出口的传递公理 | 仅 `propext`、`Classical.choice`、`Quot.sound` |
| 七个直接相关供应者的源码 | 与固定基底的 Git blob 匹配 |

源码 SHA256：

`060eeea093783549eea3ca79223a1981941fca7e3e1529e8d117e14686d6dc4a`

编译对象 SHA256：

`d86b840340d85c258472f2753f2f8441780233dcd508a55fcb114413dc4fcd2f`

源码 Git blob：`f3919b65a3aef21c6ddbe1a31b30b62536215d87`。

本轮验收覆盖新目标及上述精确审计，没有宣称重建整个仓库或重放所有导入。
完整记录见
[回执](20261202-locked-f089-removed-h248-receipt.json)、
[审计源码](20261202-locked-f089-removed-h248-audit.lean)及
[实际输出](20261202-locked-f089-removed-h248-verification.log)。

## 后续仍是原始缺口

下一步仍须将原六积分的选中 cell/strip 证书用于同一完整历史，并支付
原 \(B_{\rm ord}\) 的精确预算，再把实际供应接到既有
`directAtK0`。现有较粗的筛函数查询不能仅靠代数包装代替这个
精度要求。F090 在真实 \(C_{K_0}\) 基线完成后才可使用它。

前轮完整历史 cap 连接的证据保留在
[原始基线与同一历史记录](20261202-locked-f089-original-baseline-history.md)。
