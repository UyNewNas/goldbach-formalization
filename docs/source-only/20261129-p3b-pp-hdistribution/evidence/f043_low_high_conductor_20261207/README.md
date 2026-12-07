# F043：实际小导子统一支付、精确分解与原消费者接通

日期：2026-12-07。分支：`codex/line-b-m001-actual-s1-20261201`。
起点：`93bb4de0deb42ec730a75f990085ab16db944d81`。
默认目标保持 S1 `b=3/4`，本轮继续原稿共享解析路径。

**本轮完成一个必要稿内应用步骤：真实小导子剩余项的统一支付，并将它接回同一 F043 smooth PP 消费者。新增完整 F 公式闭合数 0；新增 S1 根闭合数 0；数值证书新覆盖 0。F043、hUpper 和主定理仍 OPEN。**

## 1. 锁定来源与范围

冻结稿为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，`paper/release-20261106/en/coefficient-appendix.tex` 的 `coef:small-aux-SW`、小导子支付段与 `coef:prime-product-insertion`。公式锁沿用 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458`。外部输入合同沿用 [B_EXTERNAL_INPUTS.md](../../B_EXTERNAL_INPUTS.md) 及其 JSON；八个经典谱输入字段及全部类型保持不变。

实际旧消费者是
`ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_one_or_wide_two_brun_remainder`。
它保留真实 `Q/rho`、`smoothPhysicalPairOuterRamp`、原历史/策略许可、`q ≤ N^(3/5)` 和同一 `ClassicalInputs`，对非 `wideBrunEligible ∨ oneBrunEligible` 的实际 Row 消费 `modeRemainder`。

本轮不重证辅助 SW、字符正交、大筛、PNT 或经典谱定理本体；不创建 S1 替代系数或数值路线。实际 `ownerBank`、`signedSmall`、`highCells \ physicalEligibleCells`、`N^(21/100)` 和 `unitSlotLegal` 两道门均保留。

## 2. 实际得到的声明

以下均位于 namespace `ImbalancedChen.P3BActualTaggedSmoothRemainder`。

| 模块 | 声明与实际内容 |
|---|---|
| `P3BActualTaggedLowConductorUniform` | `eventually_modeLowRemainder_logAccuracy`：对每个先固定的自然数 `P,B`，存在统一正数 `D`，最终对所有实际 Row 和原物理支撑参数成立 `‖modeLowRemainder floor(log(N)^B) ...‖ ≤ D*N/log(N)^P`。完整原几何前提与支撑上界保留。 |
| `P3BActualTaggedConductorSplit` | `discrepancy_eq_low_add_high`：在正模数、同一目标互素及 `d.residue = N` 下，原 exact primitive mean discrepancy 精确分成 `conductor ≤ R` 与 `R < conductor` 两个实际字符和。 |
| 同上 | `modeRemainder_eq_low_add_high`：原实际 owner bank 上 `modeRemainder = modeLowRemainder + modeHighRemainder`。模数正性、互素和 residue 同一性由原支持与 owner 定义内部证明，没有新增调用假设。 |
| `P3BActualTaggedHighConductorRemainder` | `eventually_tagged_smooth_error_le_high_conductor_remainder`：原 F043 消费者现在仅需真实 `modeHighRemainder` 的统一界，小导子及完整外层损耗已吸收。 |

`highDiscrepancy` 是 `R < chi.conductor` 的显式非主字符和，保留 `chi(N)` 和两个原共轭幅度；没有用“原误差减 low”的定义代替真实字符分解。

最终消费者结论仍为

\[
 |\mathrm{PP}(V;Q,\rho)|
 \le D\frac{N}{(\log N)^P}+C(\log N)^{14}R,
\]

但对每个原范围内实际 Row 的剩余前提现为
`‖modeHighRemainder floor(log(N)^B) ...‖ ≤ R`。
这是真实消费前提的缩减；没有证明该高导子界，也没有把它登记为外部输入。

## 3. 常数量词与误差预算

局部 SW 精度保持 `A = 3*B + 2047 + 4 + (P+2)`。

| 损耗来源 | 支付 |
|---|---:|
| 截断导子 `R^3` | `log(N)^(3B)` |
| 原互补系数固定阶除数质量 | `log(N)^2047` |
| 物理模数 pool 的调和除数和 | `log(N)^4` |
| 原 `modeScalar` | `36*log(N)^2` |
| owner 数量 | 至多 13，无额外 tag 重数 |
| 原 smooth PP 外层 | `log(N)^14`，以局部 `P+14` 精度支付 |

所以最终调用采用 `A = 3*B + P + 2067`。原源供应者给 `N ≤ x^(1+κ)` 和 `x ≤ T*N`，其中 `T = 2048*exp(width)`；统一阈值 `N ≥ x₀^(1+κ)` 保证每个 owner 的 `x ≥ x₀`。`log N ≤ (1+κ)log x` 将同一辅助 SW 精度转到目标 `N`。

取 `H = 2 + |log(2*T)|`，单 owner 常数为
`C₁ = 32*C*(1+κ)^A*H^2047*T`，最后 `D = 36*13*C₁`。
这些常数全部先于 `N`、Row、owner、cap、标签和策略参数选择；完整辅助删除参数 `k` 的 `tau(k)` 成本保留。

## 4. 复用与成本准入

直接复用已验收 `P3BActualTaggedLowConductor.lean`（blob `695ecd4b9008367b92c0eddf4ab639cd62f60a4c`）的 `lowDiscrepancy_pool_le`、private `betaMass_le`、private `lowOwner_le_active_pool`；通过 `open private` 调用，没有复制有限证明。实际 family 复用 `P3BActualMediumFamily.exists_actual_medium_family_nonmodulus_licences`，精确字符展开复用 `P3BM001BDHCharacters` 的既有 `bdh_orthogonal`，原 smooth PP 根直接调用原消费者。

选择为 `REUSE_ORIGINAL + ESSENTIAL_SOURCE_INSTANTIATION`。原路线已具有限估计，只补原实际尺度/统一阈值/对数支付、精确字符分解和必要消费连接；另建较弱 S1 链没有类型收益。新数学与应用证明不重复计为经典输入证明或数值覆盖。其他未闭合解析任务的剩余时间未知，不报估计收益。

初始隔离目录缺少 namespace 导入覆盖链接，已用原对象只读链接修正；随后一次候选到 150 秒时被终止。分段诊断和关闭 `Elab.async` 后可完成证明，最终严格编译还修正了 namespace、文档/选项排列和 tactic linter。没有做单变量实验确定旧超时根因，不把它确定归因于 2047 次幂。诊断文件不作为验收证明模块提交。

## 5. 实际验收证据

工具链：Lean `v4.33.0-rc1`，Lean commit `62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；自定义 goldbach dependency `09b97db5764ade1246bfb77206baa1b124760958`。

| 新模块 | 严格编译 | 独立目标 kernel |
|---|---:|---:|
| `P3BActualTaggedLowConductorUniform` | 9.12 秒，exit 0 | 6.96 秒，exit 0 |
| `P3BActualTaggedConductorSplit` | 11.31 秒，exit 0 | 8.01 秒，exit 0 |
| `P3BActualTaggedHighConductorRemainder` | 7.73 秒，exit 0 | 6.69 秒，exit 0 |

所有目标采用 `-DwarningAsError=true`；统一估计与最终消费者采用 `-DElab.async=false`。未改变 toolchain、lockfile 或验收逻辑。命名公理检查的四个公开定理均只使用 `propext`, `Classical.choice`, `Quot.sound`。

`AuditConductor.lean` 对**最终消费者的完整 type/value 引用闭包**做独立遍历，69.10 秒 exit 0：96,021 个不同声明，17,262 个不同 type references，95,185 个不同 value references，6,002 个项目声明，540 个项目模块，`unresolved = []`。显式检查所有新公开供应者及原 finite/family/smooth PP 消费者均进入该闭包。完整经典结构参数及高导子剩余前提仍在根的类型中；基础公理报告不解除这些参数。

这是固定已接受 imports 上的三目标编译、三目标 kernel 与声明闭包审计，**不是**整个项目的 fresh build 或全部传递模块 fresh kernel replay。

日志见 [logs](logs)，精确任务状态见 [RUN_RECEIPTS.json](RUN_RECEIPTS.json)，源码、Git blob、对象及归档 payload 的 SHA-256 见 [source-object-manifest.json](source-object-manifest.json)。任务 `ef32a42069f24499ab6746a79d662b78` 中 Uniform 阶段 exit 0，随后旧 consumer 候选缺 namespace，导致整任务 exit 1；最终 consumer 由独立任务 `871178d8983a41f0a48e8cde862624ba` 验收，不把前一个任务整体误报为成功。

## 6. 实际对象归档与边界

增量包位于 Slava 工作区：

```text
/workspace/b-f043-conductor-20261207-lvio2ikp/f043-low-high-conductor-20261207.zip
```

大小 2,040,765 bytes；SHA-256 `84088adce3094a607e7f1501b5260e2688a2d4894714f815186a19c531d6c246`。24 个 payload，包含 3 个模块的 6 个实际 `.olean`/`.ilean` 对象、对应源码、日志及压缩项目声明边。zip 完整性、全部 payload 哈希、隔离解包后对最终消费者的真实 import 均通过；恢复 import 7.73 秒、exit 0。

这是增量包，依赖原固定 accepted imports；父增量 `f043-low-conductor-finite-20261207.zip` 的 SHA-256 为 `37baae32f7a05e349a7a7aefcf0cd1547248c9095d259f415ea87bf4871e47dd`。没有宣称独立冷机全依赖恢复。**GitHub Release 对象上传尚未完成**：当前 GitHub 连接器未提供 Release-asset 写入接口，Slava 沙箱网络隔离。实际对象与恢复副本保留，不把仅提交哈希/日志算成 Release 归档成功。详见 [archive-summary.json](archive-summary.json)。

## 7. Terminal delta 与下一必要义务

| 项目 | 本轮之前 | 本轮之后 |
|---|---|---|
| 同一实际低导子统一估计 | OPEN，只有有限 pool 界 | 已编译、kernel、真实消费接通 |
| 原 primitive mean 的精确低/高分解 | OPEN | 同一实际 owner 上证明并验收 |
| 外层 `log^14` 支付与消费连接 | OPEN | `P+14` 实例化后完整支付 |
| 同一非 Brun 实际高导子统一估计 | OPEN | **仍 OPEN** |
| 原 ClassicalInputs 的稿内适用性、实际 density、最终 hUpper | 原有未闭合义务 | 保持原状态与边界 |

下一必要动作是对本轮**显式** `modeHighRemainder floor(log(N)^B)` 证明原范围内统一估计，选择固定 `B` 并支付真实模数、系数、频率和物理尺度；不得再次重复低导子代数、制造新的谱族或把高导子界外置为“经典定理”。机器可读记录见 [TERMINAL_DELTA.json](TERMINAL_DELTA.json)。
