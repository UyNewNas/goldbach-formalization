# 主线 A：原 G16 到 Full87 的精确积分身份

日期：2026-12-02（北京时间）。源码基线：`ffa1886656a1bd9f47dde64fdddccabf60fbe898`。分支：`codex/p1a-line-a-20261130`。

## 已完成的数学结果

本轮验收原 G16 十四个 ascending 区域到 Full87 的两个精确积分恒等式。它们使用原区域、原密度及原 cap，不含自由的数值下界假设，也不依赖 S1 参数特化。

```lean
ImbalancedChen.P2OriginalSaving16Full87Integral.original_cell_integral_eq_full87
ImbalancedChen.P2OriginalSaving16Full87Integral.original_region_integral_eq_full87_sum
```

第一条逐 cell 证明：

```lean
(∫ t in cell (atlasCell i), sourceDensity t) =
  cellIntegral (sourceCell i)
```

第二条证明整个原 G16 区域的积分：

```lean
(∫ t in region, sourceDensity t) =
  ∑ i : Fin 14, cellIntegral (.remaining (.ascending i))
```

原 source ID 完整保留为 `0,1,2,3,4,5,6,8,9,10,11,12,13,14`，不包含 radial seed7。证明复用已验收的区域积分分解、原 source-row 等价和原 cap 身份，再以 `atlasCell` 的双射重排有限和。

`P2OriginalSaving16Full87SourceBinding.original_rows_exact` 的陈述完整保留：十四个 cell 各 96 行、每行 9 个有理坐标，共 1,344 条源行身份和 12,096 个坐标身份。两个积分核仍使用同一八维测度、系数 4、坐标乘积及残差分母。这是实际源行与积分核的对应；它不提供 G16 的数值积分下界。

## 实际验证

固定工具链为 Lean `4.33.0-rc1`，Mathlib commit 为 `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

| 模块 | 普通编译 | 独立内核 | 本轮作用 |
|---|---:|---:|---|
| `P2OriginalSaving16Full87SourceBinding` | 32.820 秒，退出 0 | 50.217 秒，退出 0 | 原 source 身份首次通过本轮验收，只有证明体修复 |
| `P2OriginalSaving16CellOwnership` | 10.173 秒，退出 0 | 25.485 秒，退出 0 | 恢复已验收的区域积分分解 |
| `P2OriginalSaving16Full87Integral` | 8.362 秒，退出 0 | 26.020 秒，退出 0 | 两个新积分身份 |

另十五个原几何／归属模块的已验收源码也通过了本轮普通编译和独立内核检查。恢复的原因是原对象已不在当前缓存中；这十五个模块与 CellOwnership 合计十六个恢复模块，不计为新数学成果。总计十八个列明模块的最终 normal/kernel 回执全部为退出 0；这不是整仓库重建。

完整的实际声明依赖图由已加载的声明类型和证明体生成，两类边分别保存。两个根合计涉及 2,400 个项目声明、26 个模块；逐 cell 根涉及 25 个模块，整个区域根涉及 26 个模块。两条根都没有 G19 命名模块或 G16/G19 数值档案依赖。

七份关键 `#print axioms` 报告仅包含 `Classical.choice`、`Quot.sound`、`propext`；最终接受的证明没有 `sorryAx`、新增公理或 native decision 信任项。审计本身退出 0。

源码对应结果为：14 个当前 main 源码、3 个既有 verification 源码、9 个本轮附带的精确源码；两个根的未对应模块清单均为空。前 17 个既有路径另外从固定 Git commit 回读其 blob，全部匹配，详见 `baseline-source-readback.json`。

全部十八个新编译模块的源字节都已核验，其中十七个需要随本次提交发布到 `verification/p1a-line-a-20261130/sources/`。另外八个恢复模块只属于静态导入链，不出现在这两个根的实际类型／证明依赖图中。`source-binding-summary.json` 是提交前的验收门，其 `PENDING_PUBLICATION` 指这些已核验文件必须与本证据一起提交；该状态不是未解释的源码差异。发布时须对全部新增路径回读确认。

## 证明修复范围

原 `Full87SourceBinding` 只有两处证明体变化：

1. 将完整有理行身份的 `decide` 改为固定 Lean 版本支持的 `decide +kernel`，由 Lean 内核归约原命题。
2. 在原 cap 证明后使用 `Finset.sum_pair`，显式展开 `{0,7}` 的同一个有限和。

所有定义、陈述、前提、行序及原有资源选项保持不变。新积分模块仅将一个 `residual` 引用写成完整名称，解除与拓扑库的名称歧义。最终源码指纹如下：

| 源码 | SHA256 |
|---|---|
| `P2OriginalSaving16Full87SourceBinding.lean` | `d7b92311cc7db8d4aa4c839ba8e7f97853d2eaa9ee57988e9414ac801f6fe714` |
| `P2OriginalSaving16Full87Integral.lean` | `d01d39860e4f5423873d56adab364b4b4d75f909729c2287ccef5e9f63e3ef1b` |

失败尝试及其诊断保存在证据包的 `failed-attempts/`。失败时 elaborator 临时产生的 `sorryAx` 报告不进入验收。最终回执、源码指纹、正常日志和独立内核日志逐项对应。

## 公式进度与剩余义务

| 项目 | 本轮计数或状态 |
|---|---|
| 新积分身份 | 2 条，原 G16 的必要接口 |
| 原 source-row 对应 | 1,344 行／12,096 坐标，完整命题通过 |
| 新原冻结 F 公式闭合 | 0 |
| 新 S1 公式闭合 | 0 |
| 新数值积分证书行 | 0 |
| G16 数值下界、F032-S1、F034-S1、F037-S1、实际 hUpper | OPEN |
| S1 `b=3/4` 的严格正计数终端 | OPEN |

此前 F036-S1 的纯标量严格比较继续复用；F103-S1 使用同一结果，不能重复计数。本轮接口接通了原 G16 区域到 Full87 实际积分项的对应，尚未补齐四个实际 base 上界、合法节省量的数值支付、两份独立误差及最终同一 rho 的密度上界。

## 后续策略与最小数值工作

`ACTUAL_POLICY_AUDIT.md` 记录了必须保留的实际策略区别：此前特化 consumer 的历史第五层 `sourceData` 不包含原 G3 新第五层动作。原 G3 供应者属于 `P4AOriginalNewFifthUnion.data`。后续应复用对任意 `OriginalData` 成立的 Full87 增益、有限化误差及 compiler-rate 接口，在真实 enlarged-fifth 数据上补齐几何／eligibility 与 ordered/finite 策略身份，不应把 G3 直接填入旧数据的数值上界。

精确有理算术进一步给出两个成本筛选结果，均不等于实际端点证明：

- 其余首十六槽和两份 reserve 固定时，只取消 G3 后，对 `K1=6.761766` 的余量约为 `-0.001357390254108`，不足以支付。
- 若四项实际 base、合法的 G1–G14 及两份 reserve 都已付到同一实际策略，可完全不计 G15，仅要求 G16 的真实下界 `x > 0.000009980752478042098…`。该阈值约为原 G16 可读下界的 64.657%。候选 `x=12/10^6` 会留下约 `0.000002019247521957902` 的标量余量。

因此，下轮可先评估足够的、严格认证的 G16 部分下界所需成本，不预设必须同时补完 G15 和 G16 全部原数值证书。这个候选的所有实际前提仍然 OPEN；增益集合和常数也未锁定。F031 的实际基础成本仍须单独解决。

## 证据和后续复用

`validation-full.json.gz` 保存十八个最终回执、完整日志及实际对象指纹；`declaration-dag.json.gz` 保存声明图；source-binding 文件保存每个模块的源码对应。`evidence-transfer.tar.gz` 还包含实际源文件、全部旧验收副本、donor pins、失败尝试、执行脚本及本轮日志，是源码与验收证据包，不包含整个依赖缓存。

P1 本轮目录为 `/workspace/p1a-g16-integral-20261202`，源码在 `src/`，已验收对象在 `lib/`，固定导入上下文在 `CONTEXT.json`。后续无输入变化时直接复用这些对象及回执，不重复恢复整条导入链。导入上下文中的其他已接受对象本轮按需复用并指纹登记，没有全部重建。

G19 保持之前的归档与未完成边界；本轮没有核验新的 G19 数值行。S1 继续遵循校准后的原 F 关系、同一实际策略／rho 及两份独立 reserve 的要求。
