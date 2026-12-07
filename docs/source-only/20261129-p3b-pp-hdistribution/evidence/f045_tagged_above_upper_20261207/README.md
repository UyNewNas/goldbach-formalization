# 原 tagged 上界终端接入当前高导子 Above 余项

**结论：已验收一个必要的条件接线；原 F043 与无条件 hUpper 仍 OPEN。**

工作基线 `7a507ae95d531f59ec942b92a6642f4fc73dfe99`，原 B 分支 `codex/line-b-m001-actual-s1-20261201`。活动目标仍是 S1 b=3/4；原 1106 公式、S2、经典输入八字段及外部证明本体边界不变。

唯一新增 Lean 文件为 [P3BTaggedHighConductorUpperTerminal.lean](../../ImbalancedChen/P3BTaggedHighConductorUpperTerminal.lean)。唯一公开根：

```lean
ImbalancedChen.P3BWallPaidTerminal.
  eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above
```

源码 Git blob `ef0ad20eba2f4692f6fb284e31c8e33adbd9b17a`，SHA256 `13871028a89d73995adb5e303a3a3c757fd3a93cbeb660371daf0919a16e2a2e`，9840 bytes。没有改动任何旧 Lean 文件。

## 实际减少了什么前提

原 `eventually_RealB_le_densityConstant_log_of_same_rho_smooth_logCube` 仍索取独立的 `hSmooth`：对每个正精度和正宽度上限，存在同一个正 width，使 exact coprime correction 至多 `delta*H_N`，完整 signed PP 至多 `C*N/log^3 N`。

新终端在证明内部构造该前提，直接调用三条已验收声明：

| 角色 | 原声明 | 原源 blob |
|---|---|---|
| 原最终消费者 | `P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_same_rho_smooth_logCube` | `0098bf59da82c7d93304dd7beef8ae2c233a7983` |
| 同系数精确修正 | `P3BWallPaidTerminal.tagged_smooth_outer_coprime_sum_eq_zero` | `a53b1e5420b7c1bd419c57d45fe202229d377b2a` |
| 当前 Above PP 供应者 | `P3BActualTaggedSmoothRemainder.eventually_tagged_smooth_error_le_high_conductor_above_remainder` | `5e2021768a40f701547d5377f3465e3aa661b2df` |

三个声明都出现在新根的 **direct proof value**，不仅是模块导入。见 [ROOT_CONSUMPTION.json](ROOT_CONSUMPTION.json)、[完整闭包摘要](upper-closure.json) 与归档中的完整项目声明边。

新结论保持原式：对每个 `tolerance>0`，最终所有偶数 N 满足

```lean
(RealB b N : ℝ) ≤
  (densityConstant * Real.log (1 / b) + tolerance) * singularNormalization N
```

原全 b 形式直接复用，不另造 S1 变体。它仍是相对显式原输入的结论，没有提供实际 densityConstant 数值证明。

## 同数据、同宽度与精度账

每个精度 delta 使用原 `P4AUpperTaggedBetaAttachment.support/rho N N`，原 keep/tag；`ω,ell,tau,e,m,keep,tag` 均可依 delta，在 N 增长前固定。没有换成 compact policy，没有截断原 rho 或改 owner/sign/cut。

对于原消费者给出的 `widthMax>0`，新证明只调用一次 `hAbove`，传入：

```lean
min widthMax
  (min ((κ / (4*(1+κ)) - trim) / 2)
       ((baseline b trim - 19/96) / 2))
```

由此取得的同一个 width 同时满足原墙预算、解析 reserve、roughness gap、精确修正与实际 PP。保留 `∀delta>0, ∀widthMax>0, ∃one width>0` 的选择式量词，没有加强为任意 width 的统一估计。几何 trim 与解析 κ 分开传递。原条件 `ω delta≤19/96` 和最终 `N≥2` 供应 zero-correction 所需的 w≤z。

P=3 时当前供应者给出：

```text
|PP| ≤ D*N/log^3 N + C*log^14 N*R
R = C_A*N/log^17 N
  ⇒ |PP| ≤ (D+C*C_A)*N/log^3 N.
```

直接复用原 private `conductor_log_budget` 的 R=0、P=3 实例；D>0、C≥0、C_A≥0 给出严格正的新常数。物理模数切口保持 `floor(N^(191/384))`；导子切口保持 `floor(log(N)^(subhalfConductorExponent 19))`，指数为 2097178。

## 明确保留的未决输入

- 同一实际非 Brun 行的 `modeHighRemainderAbove≤C_A*N/log^17 N`，按上述原 width/精度量词成立。
- 同 Q/rho 的点态上筛主控 `hMajor` 和密度 `hDensity`。
- 原 active support cap、历史 first tests/preservesFirst 及参数范围；均在新定理类型中可见。
- 原 `ClassicalInputs` 及其实际适用性，八个解析字段未改变。

新证明没有共同实例化 literal P1 Full87 wrapper 与 A 的密度配置。已有 Full87 大模数障碍、F044/F049/HB3 和经典应用供应者不重做，稿外经典定理本体未进入新任务。

新增必要条件接线 **1**；新解析估计 **0**；新增完整冻结 F 公式、S1 根与数值覆盖均 **0**。原 `hUpper`、F043/F045/F050/F051 父节点仍 OPEN。精确前后差异见 [TERMINAL_DELTA.json](TERMINAL_DELTA.json)。

## 真实验证

生产环境为隔离目录 `/workspace/b-f045-above-upper-20261207-ql99p1pf`；原已验收对象只读复用。

| 检查 | 结果 | 实际用时 | 最大 RSS |
|---|---|---:|---:|
| 新目标 strict 编译，首次 | PASS | 56.20 s | 7754516 KB |
| 新目标独立 leanchecker | PASS | 34.79 s | 7018116 KB |
| 最终根完整 type/value 递归闭包 | PASS | 61.41 s | 8087808 KB |
| 真实归档提取后的严格导入 | PASS | 5.26 s | 7635572 KB |

编译核心命令在该目录的 `src` 下执行，使用保存的有序 LEAN_PATH：

```text
/opt/lean/bin/lean -DElab.async=false -DwarningAsError=true
  -o ../lib/ImbalancedChen/P3BTaggedHighConductorUpperTerminal.olean
  -i ../lib/ImbalancedChen/P3BTaggedHighConductorUpperTerminal.ilean
  ImbalancedChen/P3BTaggedHighConductorUpperTerminal.lean

/opt/lean/bin/leanchecker ImbalancedChen.P3BTaggedHighConductorUpperTerminal
```

Lean `4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`；Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`；native goldbach `09b97db5764ade1246bfb77206baa1b124760958`。没有升级工具链。

递归闭包访问 **97332** 个声明，包含 **6448** 个项目声明、**600** 个项目模块；未解析引用 **0**。公理只有 `propext`、`Classical.choice`、`Quot.sound`。`#print axioms` 不解除定理类型中的显式 ClassicalInputs。

这些是对一个新目标及其完整声明引用闭包的增量验证；不是从空缓存重建全项目，也不是对 600 个模块重新逐一 kernel replay。已有 subhalf/zero 供应者按原验收复用；额外借用的旧 same-rho 对象中，25 个进入证明闭包的对象逐字节匹配原历史记录，另 4 个只属于导入图、未进入新根的 type/value 闭包。旧根源字节另与当前源 blob 匹配。详见 [SCOPE_AUDIT.md](SCOPE_AUDIT.md)、[REUSE_RECORD.json](REUSE_RECORD.json)、[borrowed-object-match.json](borrowed-object-match.json)。

## 真实对象归档

归档保存 **1 个新源码、2 个真实 .olean/.ilean 对象**，连同 audit、完整项目声明边、source/object manifest、旧验收绑定与日志，共 **26** 个文件：

```text
/workspace/b-f045-above-upper-20261207-ql99p1pf/f045-tagged-above-upper-20261207.zip
1848786 bytes
SHA256 f0433ae678135c68248706eda287ce1d539ef5be786d65e9b28175b0dd2991fe
```

ZIP 完整性、所有 payload hash、独立目录提取后的严格导入均 PASS。两个新增对象均为真实编译/提取文件，不是 symlink 或占位文件。恢复仍复用原已验收导入环境；完整依赖镜像不冒充本增量归档。

**GitHub Release 上传仍未完成**：当前连接未暴露 Release asset 上传操作。实际归档和恢复已经完成，上传状态独立记录为 false。见 [archive-summary.json](archive-summary.json) 与 [source-object-manifest.json](source-object-manifest.json)。RUN_RECEIPTS 保存归档前验证任务；归档自身的实际完成凭据另见 [archive-task-receipt.json](archive-task-receipt.json)。

## 复用与剩余成本

本轮准入分类为 INTEGRATE_OR_REUSE：三个原证明已可用，只缺它们在原 tagged 上界消费者中的共同应用。选择一个模块接线，复用原 F049、四壁、端点和已经支付的低导子/物理子范围，避免新弱化终端和旧解析本体重建。新增运行仅针对必要组合与验收；没有新的 PaperLib 移植或稿外输入。

下一不可替代步骤仍是同一实际 Above 的对数节省及匹配原 majorant/density/适用性输入。该上界终端已经准备好直接消费这些输入，后续无需再把完整 signed PP 和 coprime correction 作为两项独立假设重新提交。
