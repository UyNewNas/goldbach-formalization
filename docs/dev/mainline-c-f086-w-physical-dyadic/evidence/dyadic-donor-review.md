# C13：两个 dyadic 直接旧 import 的有限来源审阅

日期：2026-12-08。只读范围：既有本地历史 receipt / manifest / checkpoint、两个已有源码副本；没有编译、远端任务、Git 写入或全 DAG 来源扫描。主执行提供的本轮实际解析对象 hash 单独注明；本子任务没有独立再次测量远端对象。

**结论：`P5ZU1011OriginalFifteenMediumNumericGates` 找到精确历史源码—对象绑定；`Part3DistributionTargets` 在本次有界本地检查中未找到与实际对象对应的编译输入来源，保留 runtime-only 来源限制。** 后者不应因当前同名源码存在而被提升为历史源码绑定，也不要求为此重建整条生产依赖图。

## 1. P5ZU1011OriginalFifteenMediumNumericGates：精确历史绑定

历史 receipt：

```text
work8/c7/downloaded/objects/round/evidence/binding-receipts/presieved-medium.json
```

该 receipt 大小 **8,205 bytes**，SHA-256 为 `0d54822164163393d5f5be9460c790bca9b8b4c604ac55fcd17e435dfb866eb7`。

该 receipt 的 `modules[0]` 直接记录：

| 字段 | 值 |
| --- | --- |
| 原历史基线 | `844048ed95e74adb42019f09bded421572c8630d` |
| 模块 | `P5ZU1011OriginalFifteenMediumNumericGates` |
| 原远端 blob，编译前 | `f190ceb39f3a2ab2d1100812fbd1da7c7f06b9ac` |
| **实际 compiled source blob** | `2f1d3adac0361c0fbebaa57605ade4ee341e414a` |
| **实际 source SHA-256** | `9a085fc0a248957dff974e3c5db284506cb922bbceca0b36a3858f53ed5898ae` |
| **olean SHA-256** | `c355191d28eab1797aafb8871620c8624a636be4e206fb971fb480bc7f388fff` |
| ilean SHA-256 | `9a3f133fb3d6767f1478d04f38190a1b54d144f0894414d71e9e5b76e270663c` |
| 该模块 strict / kernel | `PASS` / `PASS` |
| 该模块 theorem count | `2` |

已对本地 `work11/geometry-sources/P5ZU1011OriginalFifteenMediumNumericGates.lean` 实际 bytes 计算 SHA-256 和 Git blob SHA-1：大小 **14,182 bytes**，二者均与上表的 compiled source 身份精确一致。不能使用原编译前 blob `f190...` 代替已修复并编译的 `2f1d...`。

主执行本轮实际解析的对象位于：

```text
/workspace/c-f086-presieved-medium-gates-restore-20261207.9iTzIC/lib/ImbalancedChen/P5ZU1011OriginalFifteenMediumNumericGates.olean
```

主执行测得的对象 SHA 为上表 `c355...`，与历史 receipt 相符。历史 receipt 中另一消费者 `P5OriginalPresievedMediumNumericGates.direct_import_objects` 还记录了同一 `c355...` 对象的使用，路径为 `/workspace/c-f086-medium-gates-20261207.sqgTPl/lib/ImbalancedChen/...`。

该五模块历史批次记录三个 compile task：

```text
1be54ebcc26d4f9b8dbabe380bdbaddf
f6c5a31d9dc147f09a05200fdc203794 (first three modules PASS)
3a20439956b04f189ac690f9e3afa960
```

这些是批次级 task 列表；当前 receipt 没有把每个 task 唯一对应到当前模块，因此本报告不伪造单模块 task/耗时。该批次另记录 19 项公理审计、`standard foundational only`、两个 compatibility proof 修复，以及 `ISOLATED_LOCAL_OVERLAY_KERNEL_PASS_NOT_PRODUCTION_ROOT_ACCEPTED`。复用此记录不等于本轮 fresh 编译，也不表示生产根已验收。

该模块在 receipt 中列出的两个直接 import 对象为：

| import | 历史对象 SHA-256 |
| --- | --- |
| `P5ZU1011OriginalFifteenDeltaMonomials` | `d788d323bab036195dd76b0d030e37be0251ca7bfe484059f62236e981e22ae4` |
| `P5ZU1011SameRhoCompleteScaleSupport` | `c2723621ae25ddfc63229d325c7396ba479d7e195eafd49f3b68967c2d65e6c7` |

这两项只作为历史编译记录的内容引用；本审阅没有延伸查证它们的全传递编译来源。

## 2. Part3DistributionTargets：保持 runtime-only 来源限制

主执行本轮实际解析并测量的对象：

```text
/workspace/c-f086-physical-smooth-row-20261207/donor/lib/ImbalancedChen/Part3DistributionTargets.olean
```

实际对象 SHA-256：

```text
55af2133b4f6910088f909d5642f354c367a6cc6d9e5d7814a547550b41ab907
```

当前本地已有源码 `work11/reuse-sources/Part3DistributionTargets.lean` 实测：

| 字段 | 值 |
| --- | --- |
| bytes | `8889` |
| 当前源码 SHA-256 | `a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc` |
| 当前源码 Git blob | `178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6` |

这份源码可供理解 `factorCarrier` / `MediumAdmissible`，但没有找到把它绑定到实际 `55af...` 对象的历史 compile-input receipt。已有 C6/C7 与后续 checkpoint、cache config 引用上述 physical-smooth-row donor 路径，只能说明该目录被用作依赖路径，不能单独认证其中每一个对象的编译源码。

因此本轮若明确命名这个新直接依赖，应记录实际对象 hash、路径与 `HISTORICAL_COMPILE_SOURCE_UNBOUND`，而不把当前源码的 SHA 当作已认证 compile input。当前 Lean audit / kernel 检查可以检验实际解析的对象及新声明，但不能自动补齐历史源码归属。

## 3. 有界搜索与停止点

检查了本地 `work8`、`work11`、`work12`、`recovery7` 的有关历史 binding/receipt/checkpoint，并对工作区内文件名限定为 receipt、manifest、checkpoint、binding 的 JSON 做最后一次有界查询。该文件集合为 **146 个文件名**，排除了 Git 批量上传文件、upload 文件、cache-bundle 和 lake manifest；匹配结果没有提供 `Part3DistributionTargets` 的新编译输入绑定。

本结论限于实际检查的本地证据，不宣称远端或所有历史档案中不存在该记录。按主执行的范围约束，到此停止，不扩展为全 DAG 来源工程，不为来源缺口重编译旧模块。

## 4. 建议主执行的本轮记录方式

- 直接复用 NumericGates 的精确 source bytes、对应历史 receipt 和当前实际对象 hash，计为有限 named source/object binding。
- `Part3DistributionTargets` 计为明确命名的 runtime-only 对象；原 C11/C12 的 `ActualSmallRosser`、`SmallRoughAttachment` 来源限制继续保留。
- 对两个新 dyadic 模块的 strict / declaration audit / kernel 结果分别使用本轮真实回执；不要把 donor 复用计为本轮新证明或旧模块 fresh replay。
- 此来源审阅新增数学闭合、原公式闭合、数值覆盖均为 **0**。
