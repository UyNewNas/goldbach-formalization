# F031：Q80 全表与冻结常数求和验收

本次沿用分支 `codex/p1a-line-a-20261130`，基线为 `d4adfb7a1a5348b786d7430cb951583efbb06f40`。锁定目标仍是冻结稿的
`U0 = 4/Theta + I1 + I3,c + I3,t`。新增关闭完整 F 公式 **0 项**。

## 已完成的证书工程

原 Q80 递推的全部 **163,840** 个非常数节点（索引 32769–196608）已覆盖，640 个 256 节点块全部具备验收证据。常数前缀 0–32768 由既有 `completedNode_initial` 供应，因此原表共有 196,609 个节点。

后半表 320–639 的 20 个 grouped 模块已在 P1 留有普通编译和独立内核重放成功记录。本次逐一核对源码、对象和原日志的 SHA256 及 Git blob 身份，复用这些精确匹配的结果。先前 0–319 的源码和 receipts 保持不变。本次没有重复计算已验收的节点。

新模块 `P2OriginalCompactQ80NumericTableGuards` 直接读取认证后的原 `sourceTable`，证明剩余五个整数锚点及正性，并闭合原定义的 `tableAssertions = true`：十个整数正性检查和四个 point/log 包含关系，合计 **14/14**。它没有参数或代替原数据的假设。

## 冻结数值总和

在原 `P2OriginalCertificateBudgetAssembly` 中仅新增两个标量定理，原常数和所有原声明保持不变：

- `baseUpper_sum_F031`：四项精确有理上界之和等于
  `5285728388805867881866768249097336653 / 776248380350956730465309201218404352`。
- `baseUpper_readable_bound_F031`：该和严格小于
  `680932614173843 / 10^14`。

第四项使用冻结的 `Tnew = 319683857488126290909150567 / 2^111`，仅计入一次。这两个声明证明精确标量求和，不声称未认证的实际紧区积分已达到该端点。

## 验证

| 对象 | 严格编译 | 独立 leanchecker | 公理审计 |
|---|---|---|---|
| 完整初始化模块 | exit 0，4.506 s | exit 0，15.831 s | 本次411项计算声明，exit 0 |
| 冻结标量求和及原预算模块 | exit 0，6.941 s | exit 0，17.495 s | 两项新增声明及原 endpoint_sum、upper_slack_F036，exit 0 |

工具链为 Lean 4.33.0-rc1，Mathlib 为 `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。审计公理并集仅为 `propext`、`Classical.choice`、`Quot.sound`。没有新增 axiom、sorry、admit、native_decide 或 unsafe。完整源码身份和范围已另行只读复核。验收范围为兼容缓存环境中的指定模块，未做全新完整分支构建。

[统一收据](receipt_full_table.json) · [原构建日志](full_table_build_logs.json) · [声明审计源码](AuditFullNumericTable.lean) · [声明审计日志](AuditFullNumericTable.log.gz) · [标量验证与日志](scalar_validation.json)

## F031 剩余的同一主任务

需要验收完整实际紧区森林的上界：

`actualCompactThird <= 144590669409566793572719 / 2^80`。

现成分析供应者是 `P2OriginalCompactQ80CompleteSoundnessSourceOnly.forest_integral_enclosure`；最终实际四项接口是 `P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`。后者已经接通真实首积分及无参数的完整 Tnew 尾积分证明。

原历史计算含 2,000,021 个终端叶，而活动堆仅有 1,852,040 项。其余 147,981 个零误差叶也属于完整分区，其中可能有非零精确贡献。证书必须保留它们，不能只保存活动堆。

下一步在这同一任务中验收具体完整分区和全部叶的严格总和，再调用既有分析供应者及本次精确标量求和。无需把旧 fixedUpper、旧整体有理数、队列优先级或原停止判定作为最终 F031 常数证明的额外目标。F031、All22/F032 和实际物理密度 F037 仍为 OPEN。
