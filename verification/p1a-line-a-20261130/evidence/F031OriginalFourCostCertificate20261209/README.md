# F031 原四项实际成本：原证书条件消费者

日期：2026-12-09（Asia/Shanghai）。范围：仅主线 A、原稿 F031。源码基线：`aeb159bad4f4db2824344c70b56a11de919b8362`。

本检查点把上一轮 **Python ORIGINAL 冻结证书 → 通用 Lean 验收 → 原实际 compact 积分** 的结果，继续接到原 F031 的四项实际成本。新增 1 个数学模块、1 个诊断模块；strict 编译与独立 `leanchecker`、实际声明依赖图、对象归档及新目录恢复导入均通过。具体证书的四项有限前提继续显式保留；这不是 F031 或 S1 主根的无条件闭合。

## 1. 已接受的实际结论

令原稿四项成本为

\[
U_0=4/\Theta+I_1+I_{3,\mathrm{compact}}+T_{\mathrm{full}},\qquad\Theta=299/500.
\]

实际 Lean 左端为：

```lean
4 / thirdPrefixTheta
  + P2FirstIntegralSeriesSourceOnly.originalFirstIntegral
  + actualExtendedThirdIdealFunctional
```

在下节的原四项有限前提下，接受的两个定理给出：

\[
U_0\leq\sum_{i:\mathrm{Fin}\,4}\operatorname{baseUpper}(i)
=\frac{5285728388805867881866768249097336653}{776248380350956730465309201218404352}
<\frac{680932614173843}{10^{14}}=6.80932614173843.
\]

源码：[P4AOriginalCertificateBaseCost.lean](lean/ImbalancedChen/P4AOriginalCertificateBaseCost.lean)。定理：

- `ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum`
- `ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_lt_readable_bound`

冻结的四个有理端点依次为：

| 实际量 | 原有理预算 |
|---|---|
| `4 / thirdPrefixTheta` | `2000 / 299` |
| 原第一积分 | `7179974843999672947 / 2^73` |
| 原 compact 第三积分 | `144590669409566793572719 / 2^80` |
| 原完整尾项 | `319683857488126290909150567 / 2^111` |

第一积分使用现有的 `originalFirstIntegral_le_budget_base_one`，完整尾项使用现有的 `idealFunctional_le_compact_add_Tnew`；实际根确实到达 `original_manuscript_tail_integral_le_Tnew`。尾项只计一次。没有新增第一积分或尾项假设，也没有把两个后续独立 reserves 塞进 `U0`。

compact 桥使用上一轮较强的混合 Q80 上界 `144431295236735014372135 / 2^80`，与原 compact 槽的分子差为 `159374172831779200584`。这个小规模标量比较经内核验证；没有重算余积分大表。证据：[VALIDATION.json](VALIDATION.json)、[DAG_SUMMARY.json](DAG_SUMMARY.json)。

## 2. 必须保留的条件边界

两个定理都带有完全相同的参数：

```lean
(rows : List Row)
(hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
(hGeometry : ∀ row ∈ rows, GeometryOK row)
(hNumeric : ∀ row ∈ rows, NumericOK row)
(hSum : (rows.map Row.upper).sum = originalRemainderUpper)
```

**具体 Lean `rows` 尚未实例化，`hSource / hGeometry / hNumeric / hSum` 四项均未在 Lean 解除。** 本次验收为 `LEAN_CONDITIONAL_CERTIFICATE`；同时保留政策分类 `LEAN_CONDITIONAL_NUMERIC`，并逐项列明全部四个前提，不能将它们缩写成只有数值前提。

沿用的 Python 原证书覆盖剩余 **11290 行、91161 个原 z 分段**；本轮对冻结载荷作哈希核对，Python 导出、box 计算及新增数值覆盖均为 **0**。原证书与先前重放回执保留在上一检查点，不复制为新的数值证明：[PYTHON_CERTIFICATE_REUSE.json](PYTHON_CERTIFICATE_REUSE.json)、[上一轮原证书](../F031OriginalPythonCertificateAcceptance20261209/README.md)。

实际无条件 prefix 仍为 **18**，尚未取得无条件 Lean 数值证明的原余积分仍为 **11290**。F031/F037 保持 **OPEN/OPEN**；新增冻结 F 闭合和 S1 主根闭合都是 **0**。完整 Lean 大表证明按用户要求留待 S2。当前结果为原稿字面 `U0`，本轮未宣称重新接通 All22 的别名链或 F037 的 same-rho 物理密度链。

## 3. 复用路线与实际验收

先审查现成供应者，发现恢复 All22 包装导入需要补 58 个历史对象；直接证明同一个原稿字面 `U0` 只需恢复 7 个。因此本轮选择后者，没有新建成本模型、改变积分域、核系数、尾项或 reserves。

| 本轮工作 | 数量 / 接受耗时 |
|---|---:|
| 历史证明对象恢复（实际重新编译） | 7 个，strict + kernel 共 212.816 秒 |
| 新数学模块 | 1 个，strict 5.667 秒 + kernel 13.267 秒 |
| 新诊断模块 | 1 个，strict 5.797 秒 + kernel 12.562 秒 |
| 新消费者及诊断合计 | 37.293 秒 |
| 全部接受阶段 | 18 阶段，250.109 秒，全部 exit 0 |
| 实际项目导入 | 150 = 原 compact 98 + 额外借用 44 + 恢复 7 + 新数学模块 1 |
| 借用旧对象 | 142 个逐个核对哈希；原 compact 98 个重编数为 0 |
| 实际项目声明依赖图 | 5 个验收根、2102 个节点、0 项目公理、0 禁用入口 |

诊断对象另计，未混入上述 150 个实际导入；为解决 Lean 命名空间查找而建立的 1672 个只读链接也不是实际导入数量。基础公理只有 `propext`、`Classical.choice`、`Quot.sound`。见 [IMPORT_IDENTITY.json](IMPORT_IDENTITY.json)、[AXIOMS.json](AXIOMS.json)、[NEW_OBJECT_IDENTITIES.json](NEW_OBJECT_IDENTITIES.json)。

历史模块 `P2FirstIntegralPolynomialEnclosure` 的三处战术顺序被现版本 strict lint 拒绝，只将冗余 `<;>` 改为顺序组合，定理类型不变、未关闭 linter。仓库 canonical 源码与本包接受源码一致，SHA256 为 `64d1a1f299f8709632a7d84ee98ce751f5ab6617e4fa1ceb0d91f7d62a21e35b`。原版本、失败日志和全部三次失败阶段单列保留，不混入接受统计：[SOURCE_REPAIR.json](SOURCE_REPAIR.json)、[FAILED_ATTEMPTS.json](FAILED_ATTEMPTS.json)、[attempts](attempts)。

源码审阅记录只作源码审阅，编译和内核证据以实际回执为准：[SOURCE_REVIEW_FINAL.json](SOURCE_REVIEW_FINAL.json)、[TASK_LEDGER.json](TASK_LEDGER.json)。

## 4. 可恢复对象与环境边界

本包保存 **9 个普通 `.olean` 文件实体**（7 个恢复、1 个数学、1 个诊断），随相应源码、原始日志和配置压入 `cache-bundle`。归档含 85 个文件，未压缩 6171509 字节；3 个分片共 2422563 字节。manifest SHA256：

```text
08978ca3b5b768bb9f523a84f3b1d415ee782e28dd71178ca26c7610298eeb11
```

编译环境：Lean `4.33.0-rc1`（`62eed1db4d67327ec8120be05f1a1b0847d74561`），Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，goldbach 依赖 `09b97db5764ade1246bfb77206baa1b124760958`。

这是**增量归档**：9 个新对象有实体，142 个实际借用对象按路径和哈希锁定，依赖相容的旧缓存和上列依赖环境。它不是完整独立环境，也不是 GitHub Release。实际新目录恢复后，9 个新对象和 142 个借用对象的哈希通过，原四项成本定理导入并打印正确，耗时 5.240 秒。恢复步骤本身没有再次独立 kernel replay；独立内核验收来自恢复前的 9 个模块接受阶段。见 [CHECKPOINT.json](CHECKPOINT.json)、[ARCHIVE.json](ARCHIVE.json)。

从本目录校验归档（无需运行 Lean）：

```bash
python3 tools/lean_cache.py inspect \
  --bundle cache-bundle \
  --manifest-sha256 08978ca3b5b768bb9f523a84f3b1d415ee782e28dd71178ca26c7610298eeb11
```

本地下载已核对完整传输哈希与所有成员，再用既有 `lean_cache.py inspect` 验证归档。证据：[TRANSPORT.json](TRANSPORT.json)、[LOCAL_ARCHIVE_INSPECT.json](LOCAL_ARCHIVE_INSPECT.json)、[LOCAL_PACKAGING.json](LOCAL_PACKAGING.json)、[FILE_MANIFEST.json](FILE_MANIFEST.json)。具体恢复流程与有界验收脚本见 `finalize_checkpoint.py`；跨环境恢复时须按身份恢复旧缓存并调整 `cache-profile.json` 中的旧环境路径，不应盲目照抄绝对路径或整项目重建。

## 5. 下一轮入口

读 [NEXT_ACTION.md](NEXT_ACTION.md) 和上级 [F031_RESUME.md](../../F031_RESUME.md)。下一步优先复用实际 same-rho 收益、parent-six 净成本、保留积分及误差供应者，把本 `U0` 端点接到原 S1 消费者；四项证书前提继续传递。大表的 Lean 实例化留待 S2，不把尚未支付的解析或密度义务伪装成数值输入。只推进主线 A。
