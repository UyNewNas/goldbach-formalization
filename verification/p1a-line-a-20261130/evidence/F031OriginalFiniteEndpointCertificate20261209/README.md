# F031 原有限正成本接口：原证书条件消费者

日期：2026-12-09（Asia/Shanghai）。范围：仅主线 A、原稿 F031。源码基线：`1ecde459cc9010d9805af755cd9dac0f14b52e56`。

本检查点将上轮已接受的原四项实际成本界 `U0` 接到 **实际有限第三积分**，构造原联合密度 schedule 所需的有限正成本接口。原 ordinary-root 的精确积分身份、原统一有限近似及完整尾项供应者均被实际复用。新增接口已通过 strict 编译、独立 `leanchecker`、实际声明依赖审计、对象归档和新目录恢复导入。

**四项原证书前提继续显式保留；本轮没有完成 parent-six 净成本、整个联合 schedule 或 F037。** 原积分域、常数、符号、完整尾项及两个独立 reserves 均保持。

## 1. 已接受的实际结论

令 `R = P4ASameRhoCompact.originalOrdinaryRoot`，`F(e,m) = actualExtendedThirdFiniteFunctional e m`，`u = originalDensityReserve`。在原四项证书前提下，存在同一组阈值

\[
0<e_0\leq 1/384,\qquad m_0\in\mathbb N,
\]

使得对所有 `0 ≤ e ≤ e0` 和 `m0 ≤ m`，**同时**成立：

\[
F(e,m)\leq I_{3,\mathrm{compact}}+
\frac{319683857488126290909150567}{2^{111}}+\frac u4,
\]

\[
R+F(e,m)\leq
\sum_{i:\mathrm{Fin}\,4}\operatorname{currentUpperEighteenPositive}(i)+\frac u4.
\]

原四槽之和仍为

\[
\frac{5285728388805867881866768249097336653}
{776248380350956730465309201218404352}
<6.80932614173843.
\]

源码：[P4AOriginalCertificateFiniteEndpoint.lean](lean/ImbalancedChen/P4AOriginalCertificateFiniteEndpoint.lean)。两个公开定理：

- `original_root_add_ideal_le_original_positive_sum`
- `exists_original_certificate_finite_positive_endpoint`

这不是有限点样本：量词覆盖同一阈值后的全部 `e,m`。证明仅调用一次已有 `actualExtendedThirdFiniteFunctional_uniform_approx`，以同一个 `finite ≤ ideal + u/4` 推出两个结论；两个 conjunct 不相加，不产生两份 reserve 支出。

`u/4` 属于原 density reserve；compiler/coefficient reserve 未消耗。完整尾项在 actual ideal functional 内只出现一次。调用者没有新增有限近似、第一积分或尾项假设。实际 DAG 到达原 ordinary-root 精确身份、原第一积分、完整尾项、通用 `batch_sound/box_sound`、prefix18 和原固定分区；见 [DAG_SUMMARY.json](DAG_SUMMARY.json)。

## 2. 条件边界保持明确

两个公开定理均保留：

```lean
(rows : List Row)
(hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
(hGeometry : ∀ row ∈ rows, GeometryOK row)
(hNumeric : ∀ row ∈ rows, NumericOK row)
(hSum : (rows.map Row.upper).sum = originalRemainderUpper)
```

**具体 Lean `rows` 未实例化，四个前提均未解除。** 验收类别为 `LEAN_CONDITIONAL_CERTIFICATE`，同时保留 `LEAN_CONDITIONAL_NUMERIC` 政策分类及全部具名前提；新增解析接口以 `LEAN_ACTUAL_FINITE_ANALYTIC_INTERFACE` 标识。不能把四个前提缩写成只有 `hNumeric`，也不能把 Python 验算描述为 Lean 对大表的无条件证明。

原证书仍覆盖剩余 **11290 行、91161 个原 z 分段**。本轮重验冻结载荷与原回执哈希，Python 导出、box 计算及新增无条件数值覆盖均为 **0**。实际无条件 prefix 仍为 **18**，剩余原余积分仍为 **11290**；F031/F037 保持 **OPEN/OPEN**，新增冻结 F 闭合及 S1 主根闭合为 **0/0**。完整 Lean 大表按用户指示留待 S2。见 [PYTHON_CERTIFICATE_REUSE.json](PYTHON_CERTIFICATE_REUSE.json)、[STATUS.json](STATUS.json)、[TERMINAL_DELTA.json](TERMINAL_DELTA.json)。

## 3. 为何选择这条必要适配

原联合密度 schedule 的 `hthird` 需要上述两个 conjunct 以及同一组 buffer/mesh 阈值。本轮给出的结论和量词与旧 `P4AActualFinitePositiveEndpoint.exists_original_finite_positive_endpoint` 的正成本接口一致，沿原接口传递四项证书前提。

为复用现有 ordinary-root 积分身份，将 `P4ASameRhoCompact.originalOrdinaryRoot` 的唯一原定义移到轻量 `P4AOriginalOrdinaryRootCore`，名称、类型和函数体完全不变。`P4AOrdinaryRootFirstIntegral` 只改第一条 import，全部定理类型及证明体不变，并重新通过 strict/kernel。旧 `P4ACompactBaselineLimit` 添加新 core import 并删除迁出的重复定义，其余源码不变。

**`P4ACompactBaselineLimit` 的兼容改动仅作源码核对，本轮未编译该旧模块。** 它不在实际接受图内；实际 `originalOrdinaryRoot` 的 module owner 已核对为新 core。旧 owner 环境的 `.olean` 不应与新 core 混用。见 [CANONICAL_SOURCE_MIGRATION.json](CANONICAL_SOURCE_MIGRATION.json) 和 [兼容源码](source-compatibility/ImbalancedChen/P4ACompactBaselineLimit.lean)。

对 old3 原解析根的直接导入恢复曾作有界静态扫描，超过扫描阈值后停止；该阈值不是优化后最小闭包的下界。该路线本轮无编译任务，scratch 候选未纳入接受源码。选定有限接口只需轻量定义模块、旧精确身份的 import 适配、新消费者和诊断；不重建旧依赖，不重跑余积分表。见 [PRECHECK.md](PRECHECK.md)、[FINITE_ROUTE_DEPENDENCY_DIFFERENCE.json](FINITE_ROUTE_DEPENDENCY_DIFFERENCE.json)。

## 4. 实际验收与失败隔离

| 模块职责 | strict | 独立 kernel |
|---|---:|---:|
| 原 ordinary-root 定义抽取 | 16.241 秒 | 13.814 秒 |
| 旧 exact identity 换 import 后重验 | 2.964 秒 | 12.373 秒 |
| 新实际有限消费者 | 20.247 秒 | 16.787 秒 |
| 实际根诊断 | 5.348 秒 | 13.048 秒 |

8 个接受阶段共 **100.822 秒**，全部 exit 0；其中新消费者和诊断为 **55.430 秒**。实际项目导入 **154 = 上轮 150 个哈希锁定对象 + 1 个额外借用预算对象 + 3 个本轮项目模块**，诊断对象另列。151 个借用对象均重验哈希，旧依赖对象重编数为 **0**；旧 identity 的本轮 import 适配重验已在表中独立计列。

实际项目声明 DAG 为 **2188 个节点、5 个验收根、0 项目公理、0 禁用入口**。基础公理只有 `propext`、`Classical.choice`、`Quot.sound`。新有限根确实到达全部必需供应者，未导入旧数值 endpoint、整个 joint schedule、old3 或 Local256。见 [VALIDATION.json](VALIDATION.json)、[AXIOMS.json](AXIOMS.json)、[IMPORT_IDENTITY.json](IMPORT_IDENTITY.json)。

消费者第一次失败是四槽定义的显式 import 缺失；第二次失败是私有标量证明的化简顺序。最终版本补入已缓存预算模块，并先改写已接受的精确四槽和，再 `norm_num`。两个公开定理的类型和证明体从 attempt01 起完全不变。两次失败共 **33.134 秒**，单列保留，不计入接受阶段；失败日志中的临时 `sorryAx` 不属于接受根。见 [SOURCE_REPAIR.json](SOURCE_REPAIR.json)、[FAILED_ATTEMPTS.json](FAILED_ATTEMPTS.json)、[ATTEMPT_ACCOUNTING.json](ATTEMPT_ACCOUNTING.json)。

`SELECTED_BUILD_SOURCES.json`、`SOURCE_CONSUMER_REVIEW.json` 和早期审阅为编译前快照，最终源/对象身份以 `NEW_OBJECT_IDENTITIES.json` 和实际回执为准。最终源码差异审阅见 [audit_final_source.md](audit/audit_final_source.md)，它不替代编译证据。

## 5. 可恢复对象

保存了 **4 个普通 `.olean` 文件实体**及对应源码、原始日志和配置。增量包含 **55 个文件、1245479 字节未压缩数据**，单个归档分片 **655777 字节**。manifest SHA256：

```text
5c0f0fc2e93857fd614eb1496b8bbda3f77822a8a1384c0665003bb8710f591e
```

Lean 为 `4.33.0-rc1`（`62eed1db4d67327ec8120be05f1a1b0847d74561`），Mathlib 为 `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，goldbach 依赖为 `09b97db5764ade1246bfb77206baa1b124760958`。

实际新目录恢复后，4 个新对象与 151 个借用对象的哈希通过，有限接口的实际导入与类型打印通过，共 **4.401 秒**。恢复过程是哈希核对加实际导入，没有再次独立 kernel replay；独立内核证据来自上表 4 个接受模块。此包依赖锁定旧缓存和相同工具链，是增量包，不是完整独立环境或 GitHub Release。见 [CHECKPOINT.json](CHECKPOINT.json)、[ARCHIVE.json](ARCHIVE.json)。

本地传输的 **58 个成员**全部核对哈希，并用原有缓存工具完成归档检查：

```bash
python3 tools/lean_cache.py inspect \
  --bundle cache-bundle \
  --manifest-sha256 5c0f0fc2e93857fd614eb1496b8bbda3f77822a8a1384c0665003bb8710f591e
```

见 [TRANSPORT.json](TRANSPORT.json)、[LOCAL_ARCHIVE_INSPECT.json](LOCAL_ARCHIVE_INSPECT.json)、[LOCAL_PACKAGING.json](LOCAL_PACKAGING.json)、[FILE_MANIFEST.json](FILE_MANIFEST.json)。跨环境恢复须按哈希补齐旧缓存并调整缓存配置的旧环境路径，不默认启动整项目构建。

## 6. 下一轮入口

读 [NEXT_ACTION.md](NEXT_ACTION.md) 和上级 [F031_RESUME.md](../../F031_RESUME.md)。下一处关键义务是对齐同一 `rho`、同一源政策下的 parent-six 与 G3 第五层 union 收益，再接 retained gains 与误差供应者。原 `sourceData` 不含 G3 union，不能直接套用完整 G1–G14 数值预算。四项证书前提继续传递，大表仍留待 S2。
