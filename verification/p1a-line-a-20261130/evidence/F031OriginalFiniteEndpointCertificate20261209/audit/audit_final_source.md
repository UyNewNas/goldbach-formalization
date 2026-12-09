# F031 最终 finite-positive 源码差异审阅

状态：**PASS — 最终源码差异与数学接口审查**。

本审查仅读取固定 HEAD `1ecde459cc9010d9805af755cd9dac0f14b52e56`、保存的 attempt01 源及本轮最终 candidate。没有执行 Lean、kernel、归档脚本、远程任务或数值表。本报告不替代本轮实际 strict/kernel/DAG 回执。

## 最终消费者身份

文件：`candidate_sources/ImbalancedChen/P4AOriginalCertificateFiniteEndpoint.lean`

- 字节数：**4575**。
- SHA256：`cfd75eaedc957d7b1a2986a91e15ae878b82a599181f88640d1269c3e34d4b39`。
- 对照 attempt01：`attempts/consumer-01/P4AOriginalCertificateFiniteEndpoint.lean`，SHA256 `d15a7f11fdaffb3cc2ae77901ec483f582c8d6a69e9379a3def48ac1683bc448`。

## 完整差异只有两项

1. 增加 `import ImbalancedChen.CurrentUpperEighteenBudget`，显式提供原四槽符号 `currentUpperEighteenPositive`。这是已存在预算对象的借用；不构造新端点或收益。
2. 私有标量身份 `baseUpper_sum_cast_eq_original_positive_sum` 的类型不变，证明改为先

   ```lean
   rw [P2OriginalCertificateBudget.baseUpper_sum_F031]
   norm_num [currentUpperEighteenPositive, Fin.sum_univ_succ]
   ```

   原 proof 将同一个 exact-sum lemma 放在 `norm_num [...]` 内。这一修复改变化简顺序，不改变标量等式或公开前提。

已逐字节比较：从第一个公开定理前的 `/-- Identify the actual ordinary root ...` 到文件末尾，最终源码与 attempt01 **完全相同**。因此两个公开定理的类型、证明体、注释和 `#print axioms` 都未改变；无新增公理或假设。

## 共同阈值与 reserve

`exists_original_certificate_finite_positive_endpoint` 仅调用一次 `actualExtendedThirdFiniteFunctional_uniform_approx`，取误差 `originalDensityReserve / 4`，得到同一个 `e0, m0`。这组 witness 对全部 `0 ≤ e ≤ e0`、`m0 ≤ m` 有效，`0 < e0` 与 `e0 ≤ 1/384` 仍保留。

它先从绝对误差得到 `finiteThird ≤ idealThird + u/4`，随后同一 `hfinite` 分别供给两个 conjunct：compact + Tnew + u/4，以及普通 root + finiteThird ≤ 原四槽和 + u/4。两个 conjunct 不相加，因此没有支付两份 `u/4`。第二个结论直接使用新 U0 的 `root + idealThird` 界；没有从 `idealThird ≤ compact + Tnew` 反向推出较大的成本界。

完整 tail 已在真实 idealThird 内出现；第一 conjunct 的 `Tnew` 是同一个既有 source 上界，不为第二 conjunct 再加 tail。系数/compiler reserve 未消耗。实际 finite 近似不作为调用者的新前提。

## 四项原证书前提

两个公开定理完整保留：

```lean
(rows : List Row)
(hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
(hGeometry : ∀ row ∈ rows, GeometryOK row)
(hNumeric : ∀ row ∈ rows, NumericOK row)
(hSum : (rows.map Row.upper).sum = originalRemainderUpper)
```

`hSource` 仍是完整 canonical Rect 列表等式；`hSum` 仍是精确整数总和等式，不是放松后的不等式。具体 Lean rows 未实例化，四前提未解除。prefix18、余项11290、F031/F037 OPEN 均保持；本次源修复新增数值覆盖为0。

## 普通 root 定义迁移和兼容 owner

新 `P4AOriginalOrdinaryRootCore.lean` 为515字节，SHA256 `cc9f0f9efaa4e75d8f153673b1086f43a5269afbf9f085bca8202ec197fbb419`。其 `originalOrdinaryRoot` 保持原 namespace `ImbalancedChen.P4ASameRhoCompact`、名称、类型及函数体：原 `2 * exp(-Euler)`、`thirdPrefixRho`、`thirdPrefixTheta` 与 Suzuki upper factor 均未改变。

`P4AOrdinaryRootFirstIntegral.lean` 为5155字节，SHA256 `442c0878b7e797c57ce4e82d9d05915dbb20ad81aef1badab0f94fe3e690213f`。对当前 HEAD 的唯一差异是将第一条 import 从 `P4ACompactBaselineLimit` 改为新 core。所有公开/私有定理及证明体都未改变。

兼容 owner `P4ACompactBaselineLimit.lean` 为6337字节，SHA256 `22ee36d62af168dfc2b48ad33f9d19e7ef64943d4e18ee64cff25d413fa9c587`。对 HEAD 的差异仅为 import 新 core，并删除已迁出的同一 `def originalOrdinaryRoot`；其余定理类型和证明体不变。

**该兼容 owner 仅是源码兼容修改，本轮未编译、未作为接受对象。** 本轮 selected build 只有新 core、普通 root 积分身份、新 finite 消费者和诊断四项。最终 finalizer 还要求实际 imports/DAG 不包含旧 `P4ACompactBaselineLimit`，并要求 `originalOrdinaryRoot` 的 compiled module owner 是新 core；不能用源码修改本身冒充这项 compiled 检查。

## 失败与接受阶段的隔离

最终 finalizer 的显式接受映射为：attempt01 仅 Core/OrdinaryRootFirstIntegral 的 strict/kernel；attempt03 仅 consumer/diagnostic 的 strict/kernel。attempt01/02 的 consumer 失败均保留为 rejected phases。公理审计只汇集显式接受且源/对象哈希匹配、exit0 的 strict 日志，失败尝试中的 `sorryAx` 报告不混入接受根。

源码差异审阅未发现扩大证明范围、改动原积分域/系数、添加数学假设、额外支付 tail/reserve 或将 Python 验算当作 Lean 证明的问题。实际编译与归档结果应由本轮 `VALIDATION.json`、`DAG_SUMMARY.json`、`IMPORT_IDENTITY.json` 和 `CHECKPOINT.json` 登记。
