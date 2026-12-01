# 主线 C：实际 sourceBank 恢复策略的物理密度、舍入误差与计数入口

日期：2026-12-01。冻结手稿：`chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`。
源码基底：`cc69990722e0bd0c227f5a7983d62ddf7b6026da`，目标分支 `mainline-c-20261130`。

## 已验收的实际结论

本轮补齐 F075 中实际 sourceBank 恢复策略的 rounding-density loss、同一物理系数的直接密度下界，并接入原 `3U1+U2` 计数入口。
新增完整锁定公式关闭数为 **0**：完整原始旧策略的许可与基底密度实例、F043 同一实际系数的 signed PP 小量仍独立开放。
本次完成的是可被这些后续消费者直接复用的实际误差支付与计数供应者。F073 全量证书、整数目标及实际恢复积分下界保持已验收，本轮未重跑其数值 DAG。

`exists_sourceBank_restored_roundingLoss_lt` 对固定真实 `S / CandidateBank / buffer / rho` 与 `0 < alpha < 19/125`，
先选择 `tau0 > 0` 和 `N0 ≥ 2`，再对所有 `N ≥ N0`、所有 enumeration cap、所有 `0 < tau ≤ tau0` 给出实际 `roundingLoss < eta`。
`exists_sourceBank_restored_roundingLoss_paid` 进一步在偶数 N 及覆盖 presieve 的 cap 上证明：

```lean
actualSmallEulerProduct N cap ((N : ℝ)^alpha) *
  roundingLoss (sourceBankRestoredPolicy S bank buffer rho N)
    N cap ((N : ℝ)^alpha) (cutoffH N) tau
≤ delta * singularSeries N / Real.log (N : ℝ)
```

这里无自由的 policy-stability、mixed-fibre localization、raw-support bound 假设。三个前提都由同一实际 sourceBank policy 的已验收供应者消去。

`exists_sourceBank_restored_starts_count_and_level_paid_rounding` 将第一起点 compact policy 与第二起点实际恢复 policy 组合，
得到原计数下界，同时保留 `3 * sharpError ... ra + sharpError ... rh`，并对这两个误差中的同一 rounded beta-attached physical rho 证明
非零项的完整模数严格小于 `N^(299/500)`。主项支付 `8 * delta * singularSeries N / log N`：原 beta 支付为权重 `3+1` 的四份，
本次 rounding 支付再加四份。中心素数损失仍单独为 `eta * singularNormalization N`。

## F075 的直接物理系数消费者

`P5OriginalSourceBankPhysicalDensity.lean` 中的
`ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_sourceBank_restored_physical_density_minorant`对任意正 `delta` 及任意正 epsilon 上限，
先选 epsilon，再对固定 coarse policy 选 tau，最后给出统一的大偶数 N 阈值。对同一个 literal
`P2LowerFiniteCellBetaCompiler.rho (sourceBankRestoredPolicy ...)` 同时证明：

1. 对每个整数 n，实际除数和不大于原 rough indicator。
2. 每个物理系数的绝对值至多 1。
3. 直接密度下界
   `rawFullStart N (cutoffH N) policy - delta * singularSeries N / log N ≤ physicalDensitySum carrier physicalRho`。
4. 所有非零物理系数满足 `q < N^(299/500)`。

密度推导直接调用 `exists_actual_compiled_raw_density_reserve_paid_beta`，与本次实际 restored paid rounding 合并。
内部 beta 储备取 `(delta/2)*ordinaryNu`；由 `rootLevel N = N^ordinaryNu` 消去对数尺度，支付 delta/2。
rounding 再支付 delta/2，总误差正好为声明中的 delta。点态和系数界直接复用 `rho_minorant` 与 `rho_abs_le_one`。
没有从计数下界反推密度，没有替换成 unrounded `actualLowerSmallRoughRho`。

该直接密度存在式独立选择 epsilon；其四项结论内部共享同一系数。没有把它的 epsilon 与独立 grouped-count 存在式的见证宣称相等。
两条消费者都直接使用相同定义的实际 sourceBank policy，并分别保持自身参数与系数的一致性。

## 原公式绑定与证明路径

冻结筛法附录 `sv:lower-cubes`、`sv:restore-gates`、`sv:restoration-density` 与 `sv:physical-lower` 固定本轮对象。
使用实际 `sourceBank`、`m800Region`、`qA0/qA1`、`winningCode`、`qCap` 和原 `13977600⁻¹` buffer，未引入替代行库。
F073 的 `RestoreCache`、`sourceRestoreTotal_sound` 等证书结果保持复用，本轮没有新增或抽样验证恢复盒。

1. 扩展既有 `P5OriginalStartsRoundingWalls` 的可见接口，在同一模块复用 private tuple、乘积、单射、reciprocal-totient 质量及 trace 供应者。
   `compact_prefix_acceptance_stable` 把已有完整 trace 稳定性限制到每个 chronological prefix，没有重写 trace 归纳。
2. `P5OriginalRestorePickWalls` 将实际 m800 的八个坐标面与两个斜面提升到同一历史的第四祖先；坐标扰动至多 tau 时，所有选盒门的变化至多 `6*tau`。
   实际 region disjointness 给出的唯一选盒 level 仍为其真实 `N^(qCap box (winningCode box))`。
3. `P5OriginalRestoredTraceStability` 保留完整 ordinary Rosser predicate：每个非空 chronological prefix 的 product 门，以及全部 inherited even cube 门。
   墙族也收入 odd cube 面，仅扩大例外集合，不改变策略。真实 odd bypass、rank 小于四的旧路径、所有后代的同一第四祖先都分别证明。
4. `P5OriginalSourceBankRoundingLoss` 将旧 compact 墙、实际选盒墙和所有真实冻结 cap 的 product/cube 墙合并。
   mixed-fibre witness 在这些墙之外给出矛盾，从而把每个 actual changed coefficient 定位到有限墙条。`(r+6)*tau` 同时覆盖所有变化。
5. 直接调用既有 `exists_actualPrimeAffineWallStrip_mass_lt`，按实际 raw modulus 的 `topCap` 上界限制 rank；用原 tuple 质量字典求和。
   Euler 因子支付沿用既有证明，最后以 arbitrary-policy beta-paid 计数入口接入真实 restored policy。

## 量词与系数一致性

计数出口先选公共 epsilon，再接受固定 coarse policies 和恢复参数，再选正 tau，最后给出统一大 N 阈值。
网格不依赖目标 N；小量定理的阈值和网格统一于 enumeration cap。
`rawFullStart` 的第二起点与已验收 `tendsto_sourceBank_restore` 的实际 policy 相同，所以原 F073 恢复积分仍作用于同一对象。
这不把 rawFullStart 密度差极限改称为固定网格下 rounded-rho 的精确极限。

独立源码审阅交叉核对完整产品/cube、低 rank、odd bypass、drop/take 顺序、第四祖先冻结、真实 level range，以及原 `3+1` 权重与 `8δ` 预算。
count 中 `sharpError` 展开到 `compiledSharpError / totalPiError` 后的 rho，与对应支持界逐参数一致。源码审阅不替代内核验收。

## 内核验收

最终核心任务：`job_9901c1786f1e49a996af1771f331e2ea`，状态 `succeeded`，退出码 0，84.339 秒；记录的进程树峰值 RSS 为 6,940,143,616 字节。
固定 Lean 4.33.0-rc1；Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
所有目标均使用 `-j1 -M10000 -DwarningAsError=true -DautoImplicit=false`，并逐个运行独立 `leanchecker`。

| 模块 | 严格编译（秒） | 独立重放（秒） | 退出码 |
|---|---:|---:|---|
| `P5OriginalStartsRoundingWalls` | 14.133 | 7.768 | 0 / 0 |
| `P5OriginalRestorePickWalls` | 6.104 | 6.718 | 0 / 0 |
| `P5OriginalRestoredTraceStability` | 8.753 | 8.047 | 0 / 0 |
| `P5OriginalSourceBankRoundingLoss` | 6.773 | 6.490 | 0 / 0 |
| `P5OriginalSourceBankRestoredCount` | 7.413 | 6.966 | 0 / 0 |
| `P5OriginalSourceBankPhysicalDensity` | 7.252 | 6.971 | 0 / 0 |

核心五模块审计 40 条公开定理，直接密度消费者再审计 1 条，共 41 条不同声明；传递公理均为 `propext / Classical.choice / Quot.sound` 的子集。其中四条 canonical tuple/label 出口只是既有定理的可见性复用，不计新增数学结果。

直接密度验收任务：`job_73627828e3d04917a50121537aff1986`，状态 `succeeded`，退出码 0，19.790 秒；峰值 RSS 为 6,849,208,320 字节。
该次先核对五个已接受 source/olean 全部哈希，再只编译、独立重放新增消费者并审计其出口。两个任务合计验收六个模块，未把重复执行计成数学进展。

本次源码未使用 `axiom`、`sorry`、`admit`、`native_decide` 或 `unsafe`。Python 只生成源码、调度命令和核对哈希，不计作 Lean 证明。
新输出库隔离于先前接受缓存；既有 provider 只读复用。核心回执绑定五个源码/olean、40 条审计和七个直接 provider；补充回执绑定物理密度模块、它的公理审计及直接 provider，其中四个新墙/质量模块的对象哈希与核心回执逐一一致。
没有声称重新构建全部既有传递依赖或运行完整仓库 CI。

回执 SHA-256：`fc37a832af198d29b5690e9ce702dc6ec59b087ff5c4221a5a53e1b1fac3b6d7`。

补充物理密度回执 SHA-256：`3de066ee5765a06c1912e64aa42934bef829ac0a1ce7e2d833db2059282a3c0c`。

## 未关闭的独立义务

| 义务 | 状态 |
|---|---|
| F073 全 98,668 盒、整数目标及实际 sourceBank 积分 | 保持已验收；本轮不重复数值认证。 |
| F075 实际恢复后 raw/rounded/physical 模数支持 | 复用上一轮已验收结果。 |
| F075 实际 restored rounding-density loss | 本轮补齐；没有残留自由稳定性假设。 |
| F075 实际 sourceBank policy 的 pointwise / unit / 直接密度 / level 联合消费者 | 本轮验收；旧基底密度仍使用实际 rawFullStart，不替换为未证明的原始数值。 |
| 恢复后的 `3U1+U2` 计数入口及同系数支持 | 本轮接通；两项 signed sharpError 保留。 |
| F072 W 分支许可、完整原始旧策略实例及其基底密度 | OPEN。 |
| F043 同一实际 rounded rho 的 signed PP 小量 | OPEN；支持界不能代替分布估计。 |
| 完整 F075 / hstarts / hLower / 主线 C | 未宣布关闭。 |

下一原始数学义务是把许可后的完整旧策略基底密度和同一实际 rho 的 signed PP 估计接到当前计数式；本轮已消去其中的恢复 rounding loss。

## 复验

```bash
export PATH="/workspace/toolchains/lean-4.33.0-rc1-linux/bin:$PATH"
export LEAN_PATH="$LEAN_PATH:/workspace/mainline-c-f075-rounding-20261201/lib"
python3 /workspace/mainline-c-f075-rounding-20261201/verify_restored_rounding.py \
  --source-root /workspace/mainline-c-f075-rounding-20261201/src \
  --output-lib /workspace/mainline-c-f075-rounding-20261201/lib \
  --audit /workspace/mainline-c-f075-rounding-20261201/AuditRestoredRounding.lean \
  --out /workspace/mainline-c-f075-rounding-20261201/verified-final
```

直接物理密度消费者在上述核心对象已验收后单独复验：

```bash
python3 /workspace/mainline-c-f075-rounding-20261201/verify_restored_rounding.py \
  --source-root /workspace/mainline-c-f075-rounding-20261201/src \
  --output-lib /workspace/mainline-c-f075-rounding-20261201/lib \
  --audit /workspace/mainline-c-f075-rounding-20261201/AuditSourceBankPhysicalDensity.lean \
  --out /workspace/mainline-c-f075-rounding-20261201/verified-physical-density \
  --physical-density-only
```

## 已授权发布的前序成果

F073 原两个本地提交已按顺序发布为 `788adf38a12df60637b2bff72f22aedc18241c42`、
`d6624404e9da76037988da03233e063ede3ac75a`，完整 tree 与各自原提交一致。
上一轮 F075 物理模数成果也已发布为 `cc69990722e0bd0c227f5a7983d62ddf7b6026da`，
完整 tree 为 `a2e95cb3c07534ffe9bffce09bf2f26e02a28fef`，与原本地 `e0c924770f865fae62b4ff3fcff59f6a2f8c4dbb` 一致。
原报告中等待授权的文字记录的是此前发布状态；当前目标分支已经包含上述成果。
本轮继续在该父提交上追加验证后的 C 线成果，不强推或重写远端历史。
