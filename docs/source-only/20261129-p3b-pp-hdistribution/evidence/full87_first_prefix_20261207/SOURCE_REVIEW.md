# v2 源码复核与验证边界

日期：2026-12-07（Asia/Shanghai）。原 A 上下文两目标验证：**PASS**。
原 B 定义展开检查：**BLOCKED**（Slava `Session terminated`，未执行）。
本记录区分源码审查与已返回的真实编译、kernel replay、依赖审计结果。
本次已验证源码的精确 SHA256、版本及供应者绑定见 `SOURCE_BINDINGS.md`。

## 与 v1 的有限差异

- hfirst 删除 `P3BActualTaggedRankTwo` import，结论写出原
  `historicalFirstTests` 的完整定义体；末尾 simp 不再提该 B 名称。
- htag 结论写出原 `preservesFirst` 的完整定义体，局部 `common_first`
  同样写出原历史测试体。绑定变量改名不改变命题。
- htag 删除 B 私有 `pair_factors` 引用，在原局部 `hperm` 中直接调用其原有
  Mathlib 供应者 `Nat.perm_primeFactorsList_mul`。
- 两个公共声明的命名空间、名称、参数顺序、实际 keep/tag、原 `width r`
  及历史 `d.m` 均保持。没有替换 B 生产定义或新增替代 predicate。

## hfirst 证明链

实际 keep abbreviation 是 `policy ... true false`。
`through_eight` 处理 singleton 后，`splice6_through` 返回原短前缀 policy；
`policy5` 的长度至多四分支给出原 parent/base。
`base_through_two` 与 `HistoricalThirdCoarse.policy_through_two`
随后还原 `initialPolicy` 的两个判断。
它们恰是 B 原 `historicalFirstTests (d.e : ℝ) d.m N p` 的定义体。
所有短前缀长度侧条件仍由 `[p]` 本身支付，没有添加几何、素性或正性前提。
有限 fallback 参数 `m` 没有代替历史 mesh `d.m`。

## htag 证明链

原 membership 提供四个素数的素性，原 strict pair order 提供大小关系。
`Nat.perm_primeFactorsList_mul`、prime singleton 列表和递增排序的唯一性给出
`(p*q).primeFactorsList = [q,p]`。排列排序中的双向 `≤` 通过
`Nat.le_antisymm` 得到元素相等；交换乘积不交换规范列表的递增顺序。

原 `rosserAncestor` 在 rank 1 取得较大素数 `[p]`。
`read_tag` 把实际 tag 相等送入原 `early_agree`；rank、长度及奇偶侧条件
由二素数列表支付。选取其已有 common3 分量后，
`common3_through_two → HistoricalThirdCoarse.policy_through_two`
给出同一历史两测试的真值等价。复用新 hfirst 后，两个 Bool 的真值等价
通过原末段 Bool cases 给出实际 keep 相等。

本证明没有使用带额外第四/第五层几何要求的完整 `policy_read`，也没有改变
actual policy 或 actual tag。局部 factors 论证不是新的公共供应者。

## 源码审查与实际验收结果

已读源码中未发现实际参数、排列排序方向或历史测试接线的具体差异。
随后两目标在原 A 对象上下文中的 strict 编译及独立目标 kernel replay
全部通过，证明已实际 elaboration；两次编译的直接 import 对象均未改变。

| 项目 | 本文件记录的状态 |
|---|---|
| 两个 v2 定义体与 B 原定义逐字对应的源码核对 | 已核对；精确绑定见 `SOURCE_BINDINGS.md` |
| 原 A 五对象 hash 定点匹配 | PASS，精确匹配历史对象；另有本次新目标验收 |
| P1 原 A 上下文中的 hfirst strict 编译 | PASS，25.768 s，exit 0 |
| P1 原 A 上下文中的 htag strict 编译 | PASS，7.197 s，exit 0 |
| hfirst 独立目标 kernel replay | PASS，8.641 s，exit 0 |
| htag 独立目标 kernel replay | PASS，8.279 s，exit 0 |
| 实际依赖与公理审计 | PASS，22.260 s，exit 0；18887 个声明、1184 个项目声明、62 个项目模块 |
| 目标恢复导入检查 | PASS，6.336 s，exit 0；恢复目标为真实文件 |
| 原 B 环境中两个定义展开的 `Iff.rfl` 检查 | BLOCKED：Slava `Session terminated`，未执行 |
| A/B 二进制对象可混用 | 未建立；不由上述检查推出 |
| 新供应者与完整 B 上界 consumer 联合编译 | 未执行；不计入本次成功条件 |

原 A 与旧 B 的 FrozenRosserPolicy/FinitePrimeGeometryCore 定义归属差异
已经确认。新证明选用完整原 A 对象上下文；B 定义展开检查保留在原 B 环境。
已通过的 A 验证与被阻断的 B 检查必须分别记账，不能表述为完整 B consumer
联合验收。本次也没有全项目 fresh build 或全部传递依赖的 kernel replay。

## 实际依赖与回执

以 `ImbalancedChen.P3BOriginalFull87FirstPrefix.tag_preservesFirst` 为根的
依赖闭包包含 hfirst；以下 8 条指定旧证明供应者均实际进入 proof 依赖：

1. `P1Full87ActualFiniteEighth.through_eight`
2. `P1HistoricalFifthFiniteFallbackLaterPreservation.splice6_through`
3. `P1HistoricalFifthFiniteFallbackSignedTree.base_through_two`
4. `HistoricalThirdCoarse.policy_through_two`
5. `P1Full87ActualCompilerReads.read_tag`
6. `P1Full87ActualCompilerReads.early_agree`
7. `P5OriginalCommonRefinedPreservation.common3_through_two`
8. `Nat.perm_primeFactorsList_mul`

实际审计的 `unresolved` 与 `source_helpers_absent_from_proof_expr` 均为空。
公理列表仅有 `propext`、`Classical.choice`、`Quot.sound`。
这 8 条已消费证明供应者与原上界保留的 8 项 `ClassicalInputs` 是不同清单，
本轮没有证明或删改后者。

结果源为 `VALIDATION_RESULTS.json`，实际任务回执为
`P1_TASK_RECEIPT.json`，task ID
`job_1171df5c267f437aa4a69a53661e6bf9`，状态 `succeeded`、exit 0。
新对象 hash 与归档信息见 `SOURCE_BINDINGS.md`，归档完整性与全部 payload
hash 的实际 PASS 回执见 `ARCHIVE_RECEIPT.json`。
