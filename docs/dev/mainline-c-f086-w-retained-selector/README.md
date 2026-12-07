# 主线 C：F086 原 retained-rough selector

## 本轮实际推进

**一个新模块、四个公开定理已通过严格编译、公理审计和独立内核；实际对象已完成独立目录恢复验证。新增完整原式 F 闭合数为 0，S1 终端闭合数为 0。**

沿用分支 `codex/mainline-c-f072-20261201`，基线 `c2f71fc3cebf77014016b73ad8e971ed928f2d4e`。
冻结公式、原稿和稿外输入边界保持原样。

本轮只新增任务专用定义 `retainedRoughTest`：复用旧 `canonicalSlots`，从完整模数提取原 rough 部分，
检查其乘积是否属于同一个 `fixedRoughSupport (ordinaryRetainOdd L) N cap w Z`，通过时取 H(q)，否则取零。
它不单独刻画完整 physical support；完整模数的 Squarefree 测试仍由原消费者保留。

| 定理 | 已证明的精确结果 |
| --- | --- |
| `retainedRoughTest_actual_physical_product` | 同一原 t/e/d 支撑上，新测试等于原 H；不需要 beta 非零。 |
| `canonicalSlots_whole_atom_product` | 原 W Cartesian box 的每个完整平方自由模数恢复原 rough-tail 产品；不预先假设 tail 已被保留。 |
| `actual_outerSigma_mul_retainedRoughTest` | 对所有 q、任意 H，原 outerSigma 乘新测试等于原 outerSigma 乘 H；直接消费原实际 fibre identity。 |
| `W_whole_atom_retained_smooth_beta_regroup` | 原 rough-tail 过滤后的固定 W 和式，用同一完整模数测试完成旧 smooth beta regroup，并保持三个系数的一界。 |

四条声明位于 `ImbalancedChen.P5Z.OriginalWRetainedRoughSelector`。
前一条为支撑桥，后三条为本轮主要恢复与消费者接口。
`direct-dependency-graph.json` 分开记录实际 checked type 与 proof-value 的直接常量依赖，
并已检查实际 outerSigma 消费旧 fibre theorem、W 消费旧 smooth regroup 的证明边。

## 条件与系数保持

恢复需要强 cutoff `Z <= N ^ aP i`；旧 generic W 的 `w <= N ^ aP i` 单独不足。
新固定 W theorem 明确接收 `w <= Z` 和强 cutoff；实际 outerSigma theorem
从不变的原行 exponent-level cutoff 推出强条件，没有新增 hdis 或任何非零条件。

原 N/cap/w/Z/L、ordinary retention policy、半开 rough universe、原 computed groups、
`(-1)^r / M_res`、三个 within-label factorial、同一 beta 的奇偶选择及第三组单次附着、
同一个 G，以及完整模数 Squarefree 均保留。r=0、beta=0、smooth 因子为零与重复 rough labels 未被额外假设排除。
恢复先于 retention 判定，因此原筛选的保留与拒绝分支都已证明；没有从 outerCells 的 padded 几何删掉原 rough gate。

## 验收与复用证据

- 最终源通过 `lean -DwarningAsError=true`；精确源 SHA256、Git blob、olean 和 ilean 已绑定。
- 新模块通过独立 `leanchecker --verbose`；四个公开定理的传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 实际 resolver 测量一个新对象及四个命名旧对象。两个为新文件的直接 imports，另两个为实际消费的旧模块。
- `canonicalSlots` 的旧 source/object 绑定来自已提交 all16 checkpoint；源码与本轮基线 Git blob 相同，当前解析对象 hash 与历史验收相同。
- 旧依赖没有重新编译；此前十二个 smoothing 依赖的验收记录继续继承，没有把它们记为本轮重审。
- 第一轮遇到一个不存在的 list 简便引理和保留字局部变量名；修正 API 与解析问题后，核心加 W 消费者通过，加入实际 outerSigma 后完整文件通过。全部编译轮次保存在 `compile-attempts.json`。

Lean 为 `4.33.0-rc1` / `62eed1db4d67327ec8120be05f1a1b0847d74561`，
mathlib 为 `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
源码沿用既有隔离 source-only 路径；验收以本轮真实 receipts 为准，未宣称 production 根或全传递依赖重新构建。

## 真实对象包与恢复

复用现成 cache 工具 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`，未改工具。
增量包包含真实新 `.olean/.ilean`、精确源码与审计证据，仍需要旧 C/B 对象及锁定工具链。
backup / inspect / restore / byte verify 通过；随后在独立恢复目录执行 resolver、完整声明/公理审计和目标 kernel replay，全部通过。
恢复后的审计日志与构建审计逐字一致。selected-files 工具自身的 `lean_verified: false` 保持原值；额外 Lean 验收由独立命令 receipts 记录。

归档：`f086-w-retained-selector-20261207.zip`，244257 字节。
SHA256：`afdc57a1ca87faff5b30bde945c9f3fc23a9dce346ee20eff55f43cddb507099`。
Manifest SHA256：`ff90284561f30d4ccbea74146c7d585c1567668e248b4a2f0bc2f77d74aca210`。
实际对象包已有持久副本，最后可用编译副本保留。GitHub Release 尚未发布，当前会话没有可调用的 Release create/upload 能力。

## 当前仍缺的原证明义务

原完整模数 selector 及其两个实际消费者已经完成；**整个实际 outerSigma 到固定 rank/label W 原子族的分解仍未完成**。
下一步仍是原 t/e/d fibres 到原 rank/label atom 家族的对应和计数运输，包含物理 divisor rank 与固定 r 的显式对齐。
固定 atom 保留原 sign 不等于已证明全族的物理 rank 对齐。

crossing/order/rough-wall 全族覆盖与预算，以及同一实际系数上的 SW、signed PP、density/fallback 仍开放。
终端 `ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers`
的 `h₁₀₁₁` 和随后 `eventual_D12_of_joint_suppliers` 本轮均未实例化。
本轮不扩大到新的 selector、排序、筛权、解析命题或 S2 范围。
