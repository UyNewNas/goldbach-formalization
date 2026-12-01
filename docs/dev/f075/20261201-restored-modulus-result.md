# 主线 C：F075 实际恢复策略的物理模数界

日期：2026-12-01。冻结手稿：`chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`。
源码基底：原本地提交 `dab0c0be1434b72d070be821ea0f35840a479bd3`，与已发布提交
`d6624404e9da76037988da03233e063ede3ac75a` 的完整文件树相同。

## 本轮结论

已补齐 **F075 的恢复后实际 rounded physical coefficient 非零模数界**。
四个新增模块、15 条公开定理全部通过固定 P1 环境的严格编译、公理审计及独立
`leanchecker` 重放。另同步并复验了一个既有 canonical-history 供应者的编译兼容
修正，其四条原定理不计作新增数学成果。最终共验收五个模块、19 条审计声明。
结论直接作用于实际 `sourceBank` 恢复策略，没有把 raw
modulus ceiling 或恢复历史 admissibility 留作最终消费者的自由假设。

核心结论为：在既有共同 presieve/beta 参数范围内，

```lean
P2LowerFiniteCellBetaCompiler.rho
  (sourceBankRestoredPolicy S bank buffer rho N)
  N (commonCap N) (commonPresieve epsilon N) (cutoffH N) tau
  (commonBetaLevel epsilon N) q ≠ 0
→ (q : ℝ) < (N : ℝ) ^ (299 / 500 : ℝ)
```

这里的 `rho : ℝ` 是原恢复供应者选出的固定正 buffer；
`P2LowerFiniteCellBetaCompiler.rho` 是实际物理系数函数，两者含义不同。
这是非零系数的活跃支持界，不是较大的完整 `compiler.support` carrier 上每个元素的界。

`exists_sourceBank_restore_limit_and_physical_level` 进一步保证：**同一个**在
`N`、fine `epsilon`、`tau` 之前选定的恢复 buffer，同时供应已有的实际恢复密度差极限
和本次新增的 rounded physical level bound。极限 integrand 与 F073 已验收的实际
source-bank 恢复积分相同。

## 与原公式、实际数据的绑定

新定义 `sourceBankRestoredPolicy` 只是为既有 `tendsto_sourceBank_restore` 内的完整
policy 表达式命名。它仍使用原来的：

- `boxedPlan S (select S bank buffer) buffer rho` 和 `retainEven`；
- 完整 `sourceBank`，以及由 `m800Region box (qA0 box) (qA1 box)` 定义的 `slabPick`；
- `winningCode box`、原三分支 `qCap`、原 `13977600⁻¹` buffer；
- `restoreFamilyPick`、`restoreFamilyLevel` 和 `restoredStartRetain`；
- 同一个 finite-cell rounded coefficient 及其实际 small Rosser 正负附着规则。

最终联合定理直接 `exact hlimit` 消费原 `tendsto_sourceBank_restore` 的密度极限，
未更换旧 policy、mask、level、积分核或极限参数顺序。

冻结筛法附录中的原始来源是 `sv:lower-endpoint`、`sv:restore-gates` 和
`sv:physical-lower`；数值附录 `num:restoration-integral` 固定恢复增益及其组合系数。
原稿的完整物理密度下界还依赖独立误差支付，本轮只关闭其模数支持端口。

## 证明路径与新增模块

### 1. 原 source cap 与有限族 level

`ImbalancedChen/P5OriginalRestoreLevelCeiling.lean` 提供五条公开定理。
对实际 mask 端点和 `L ≤ H`，设原三分支最小值为 `M`。第一、第三分支给出

\[
4M\le 3\frac{1+L}{2}+\left(\frac{57}{64}-\frac{3H}{2}\right)
\le\frac{153}{64}.
\]

因此，内核证明了保持原 buffer 的精确有理上界

\[
\operatorname{qCap}(box,m)\le\frac{153}{256}-\frac1{13977600}.
\]

随后用实际 `m800Region_disjoint` 证明同一 history 至多选中一个 source box，
将 `restoreFamilyLevel` 的有限和精确化为该项；没有选中项时证明其为零。
由此得到全局 `sourceBank_restoreFamilyLevel_le_topCap`，而非把逐项上界
错误地当成有限和上界。这些结论直接覆盖公式定义的全部盒，无需重做数值枚举。

### 2. 实际 retained history，包括 odd bypass

`ImbalancedChen/P5OriginalRestoredRetainedSupport.lean` 提供三条公开定理。
从实际 `rawSupport` 中取同一 carrier 上的有效选择，并证明历史二分：

1. 它仍是原旧 policy 的 retained path；或
2. 第四祖先的真实恢复 flag 生效，且整个当前 history 满足在该祖先固定 level
   下的完整 `ordinaryRosserPrefixAdmissible true`。

rank 4 的实际 admission 直接给出完整 predicate。后继保持同一
`rosserAncestor 4`，通过既有 `ordinaryParityRosserPolicy_eq_full_on_valid_prefix`
覆盖奇数层 bypass。所需新素数 level 条件从实际素数严格顺序及前缀积上界推出。
最后用 `actual_chosen_eq_canonical` 和实际 squarefree support 的乘积恒等式得到：

```lean
d ∈ rawSupport old N cap w z ∨
  (d : ℝ) < Q (rosserAncestor 4 d.primeFactorsList)
```

这里没有新增几何许可、完整 admissibility 或 modulus bound 的假设。

### 3. 同一个 rounded rho 的模数提升

`ImbalancedChen/P5OriginalPolicyRoundedSupport.lean` 提供四条公开定理，复用
既有 `rounded_nonzero_has_retained_witness`。实际非零 rounded 项取得同完整
label 的 retained witness，包含负系数 ANY cell 的扩张情形。

公开的半开 bin 界直接推出对数坐标和的估计

\[
\sum\operatorname{coord}(xs)
\le\left(1+\frac\tau\alpha\right)\sum\operatorname{coord}(ys),
\qquad \alpha>0,\ \tau>0.
\]

于是同 policy 的实际 raw 界 `d ≤ N^κ` 提升为 rounded rough 界
`d ≤ N^(κ + κ τ/α)`。再通过实际 `rho_at_product` 和
`actualSmallRosserMinus_active` / `actualSmallRosserPlus_active` 支付 active small
factor 的严格 level，得到 `q < N^(κ + κ τ/α + beta)`。

共同参数仍为既有范围：`2 ≤ N`、`0 < epsilon < 1/10000`、
`0 < tau ≤ ordinaryNu * epsilon^2 / 10000`。原有精确常数预算给出严格
`299/500` 指数。没有用 raw attachment 等式替换 rounded rho。

### 4. 实际 sourceBank 消费者

`ImbalancedChen/P5OriginalSourceBankRestoredSupport.lean` 提供三个公开定理：

| 定理 | 作用 |
|---|---|
| `sourceBank_restored_raw_modulus_le_topCap` | 将旧 compact/boxed 支持界和新恢复 level 界接到实际 restored raw support。 |
| `sourceBank_restored_physical_modulus_lt_theta` | 对上述同一实际 restored policy 得到非零 rounded physical coefficient 的严格 `299/500` 模数界；无自由 `hraw`。 |
| `exists_sourceBank_restore_limit_and_physical_level` | 同一个固定 source buffer 同时交付原实际恢复密度差极限和本次物理支持界。 |

旧策略仍保留原供应者的 `S / CandidateBank / buffer` 参数；本轮没有把任意旧
`CandidateBank` 等同于完整原稿最佳行库。

## 验证证据

最终任务：`job_af063484ac4c45ae9c8fc74b5940dc95`，状态 `succeeded`，退出码 `0`。
总耗时 `65.746` 秒，记录的进程树峰值 RSS 为 `6,848,311,296` 字节。

固定 Lean：`4.33.0-rc1`，提交 `62eed1db4d67327ec8120be05f1a1b0847d74561`。
严格参数：`-j1 -M10000 -DwarningAsError=true -DautoImplicit=false`。

| 验收模块 | 严格编译秒数 | 独立 leanchecker 秒数 | 两项退出码 |
|---|---:|---:|---|
| `P2LowerCanonicalRetainedTrace`（既有供应者同步） | 4.131 | 4.983 | `0 / 0` |
| `P5OriginalRestoreLevelCeiling` | 6.109 | 6.359 | `0 / 0` |
| `P5OriginalRestoredRetainedSupport` | 5.638 | 6.666 | `0 / 0` |
| `P5OriginalPolicyRoundedSupport` | 6.842 | 6.985 | `0 / 0` |
| `P5OriginalSourceBankRestoredSupport` | 6.042 | 6.814 | `0 / 0` |

15 条新增公开定理及供应者原有的四条定理逐一 `#print axioms`，19 条声明的依赖公理均恰为：

```text
[propext, Classical.choice, Quot.sound]
```

没有新增公理；五个验收源码不含 `sorry`、`admit`、`native_decide`、`unsafe`。
Python 只负责运行命令、检查回执和绑定哈希，不计作 Lean 证明。
独立重放是实际执行 `leanchecker ImbalancedChen.<module>`；这里不声称重建或
重新重放所有既有导入的完整传递闭包。

记录文件：

- `20261201-restored-support-receipt.json`：五个 source/olean 哈希、每项编译与重放退出码、19 条公理输出对应声明及直接外部 provider olean 绑定。
- `20261201-restored-support-axioms.log`：完整公理审计输出。
- `20261201-restored-support-job.json`：实际 P1 任务状态和已存在 provider source 的读回记录。
- `AuditRestoredSupport.lean` 与 `verify_restored_support.py`：可复用的精确验收入口。

完整回执 SHA-256：
`e1c68b7e843ac1511b6569903579b94ab6573871bc1b1ce62dd2c0a2ec4d96e6`。

归档时核对到既有 `P2LowerCanonicalRetainedTrace.lean` 的仓库源码尚未同步已接受
缓存里的兼容修正。此次只同步 `List` 记号作用域、`«universe»` 标识符转义、两处
显式 proof simplification，并更新文件头说明。独立源码审阅逐条比较了其四个
theorem 声明头，规范化转义和空白后完全一致。同步后的源码已在本轮独立输出库
重新编译、审计、重放，旧缓存未覆盖；四个新增模块也在该同一环境重新验收。

两名独立审阅者检查了非本人编写的供应者及最终整合，未发现对象替换或量词漂移问题。
他们特别核对了 rank 4 / odd 继承、真实有限和单项化、同一完整 rounded label、
以及在 `N / epsilon / tau` 之前选择同一 buffer 的顺序。源码审阅不替代上述内核证据。

## 当前主线 C 的边界和下一端口

| 义务 | 当前状态 |
|---|---|
| F073 全 98,668 盒、整数目标及实际恢复积分下界 | 保持已验收；本轮未重跑数值流水线。 |
| F075 恢复后实际 raw / rounded / physical 非零模数界 | 本轮完成严格编译、公理审计和独立重放。 |
| F075 恢复策略的实际 rounding-density loss | OPEN；需将同-label 混合纤维定位到旧策略墙、m800 pick 边界和 frozen residual cube 边界，再消费既有 wall-strip 小量。 |
| F072 W 分支许可及完整旧策略基底密度 | OPEN；既有 boxed tent selector 的范围未扩展。 |
| F043 同一实际 rounded rho 的 signed PP 小量 | OPEN；本次支持界不代替分布估计。 |
| 完整 F075、`hstarts`、`hLower`、主线 C | 未宣布关闭。 |

特别地，本次联合定理的极限仍是 `rawFullStart` 的恢复前后密度差；它不是
rounded-rho 密度极限，也没有自动支付 rounding loss。

## 已授权的 F073 发布

用户授权的两个旧提交已通过 GitHub 认证接口按原顺序发布：

| 原本地提交 | 已发布提交 | 完整 tree SHA |
|---|---|---|
| `83aedbbca6a770edc228f1043fa11c68bd730b7e` | `788adf38a12df60637b2bff72f22aedc18241c42` | `3284b95703e22cda2cec2c903cce91305c656242` |
| `dab0c0be1434b72d070be821ea0f35840a479bd3` | `d6624404e9da76037988da03233e063ede3ac75a` | `26207c8347a90df680bd0a25b4f77c4f1dfc890e` |

终端未配置 GitHub 登录，接口重建了提交元数据，所以 commit SHA 改变；两个完整
tree、消息和父链顺序逐一核对一致。目标分支使用 `force=false` 和预期旧 head
`4aee0d25c4350102779fb6bf208fd78670a9db89` 更新，回读 head 为 `d6624404…`。
F075 本轮新增文件没有混入该发布。原两个本地 commit 对象仍保存在
`archive/f073-original-20261201`。精确发布记录见 `20261201-f073-publication.json`。

## 复验方式

在固定 P1 工具链及原接受 provider cache 可用的环境中，新模块安装在独立
`/workspace/mainline-c-f075-20261201/src/ImbalancedChen`，输出库
`/workspace/mainline-c-f075-20261201/lib/ImbalancedChen` 通过只读链接合并既有 provider。
原接受缓存没有被覆盖；canonical-history 同步版本只在新输出库中重建。
保持已有 Mathlib 路径在该合并库之前：

```bash
export LEAN_PATH="$LEAN_PATH:/workspace/mainline-c-f075-20261201/lib"
python3 /workspace/mainline-c-f075-20261201/verify_restored_support.py \
  --source-root /workspace/mainline-c-f075-20261201/src \
  --output-lib /workspace/mainline-c-f075-20261201/lib \
  --audit /workspace/mainline-c-f075-20261201/AuditRestoredSupport.lean \
  --out /workspace/mainline-c-f075-20261201/verified-final
```
