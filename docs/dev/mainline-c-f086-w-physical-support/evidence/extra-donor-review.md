# C11 新增 named donor 的历史证据与有限验收边界

日期：2026-12-08，Asia/Shanghai。基点：`UyNewNas/goldbach-formalization@b7044b14ba9b7fbe6bfa2d576e5142aa10b3bb4a`。

## 结论

本轮证据应准确记为：**21 个 named donor 已有 source/object 绑定，另 2 个为继承 C10 的实际运行对象，具有固定对象哈希和历史使用凭据，但尚未找到其编译源码到对象的独立历史绑定。** 不能写成“23 个源码均已绑定”，也不能据此声称完整 transitive DAG 的源码全部重新认证。

这个明确限定的证据边界支持对新模块 `ImbalancedChen.P5OriginalWPhysicalSupport` 作局部验收：它在 C10 原实际对象环境上通过自己的 strict compile、指定声明的 axiom/edge 审计和独立 kernel 检查。本轮没有换掉那两个继承对象，也没有借其 provenance 缺口增加数学假设。旧源码溯源的有限缺口须保留在 checkpoint；它不要求重编不变的整条 DAG，更不允许伪造旧 source/object 对应。

此结论按 `lean-proof-audit` 区分编译、依赖审计、独立 kernel、源码身份、归档恢复和原稿闭合。`DEPENDENCY_AUDITED` 若使用，须限定为本轮实际执行的声明 axiom/edge 审计，不能代指所有传递依赖的完整源码认证。

## 本轮 6 个新增 named donor

下表只列 C11 新增明确登记的 6 个依赖。它们多数早已位于 C10 的传递 import 环境中，“新增 named”不表示本轮新编译或新增数学供应者。

| Module | 现有证据 | 本轮记录等级 |
|---|---|---|
| `P5OriginalWWholeAtomMediumGates` | 已提交的 medium checkpoint；root 另核对原 archive `4c06e7724d526fd8b58efe8580ae66f06d41f6a0a37e7c0c1fadf1419c6f23bc` 内的实际 source/object。source `56c911019070e936c4ad0056143485c11988250305d075096b7d3351be4c45b2`；olean `0ea6b3a7eb0b264c9290b8afa739e24d83cef057a7bfbfc5a099514308cb3add`。 | source/object 绑定 |
| `P5SelectedRealWholeAtomGroups` | root 核对原 archive（哈希前缀 `15b4`）及其中 receipt，记录实际源/对象配对。完整 archive 与 module hashes 以 root 保存的原 receipt 为准，本报告不补造未提供的哈希尾部。 | source/object 绑定 |
| `P5PresievedFineLabelPrimeBoxes` | root 核对已恢复的 receipt：source `66127301ab77828a1c766d1273b7144db53610101aca5d063cba1a656eb18f32`，olean `d14accdee11e361651edc49fb13a652f9c3980e6c38100fbb92979bd4c083632`，历史 strict/kernel PASS。 | source/object 绑定 |
| `ActualFrozenSlotCoefficientRegrouping` | root 在原 line-B ZIP 内找到 `recovered_modules` 的精确 source/object 和 compile/audit/kernel 记录，详见下节。 | source/object 绑定 |
| `ActualSmallRosser` | C10 继承实际 olean `8b9d315af1bb29a66a9f2cde7d9fc348a150719752d65d35c26e44eb469ebaec`；已提交 C regroup checkpoint 与原 native-completion checkpoint 记录使用该对象。缺其独立 compile-source 绑定。 | inherited runtime object identity；source provenance 有限未绑定 |
| `SmallRoughAttachment` | C10 继承实际 olean `67ff4aaadecdf9daa6d68985549a075b91b81f615a502c9a2491662f3954bfb9`；root 核对原 presieved-joint ZIP checkpoint 中的 direct-import 使用记录。缺其独立 compile-source 绑定。 | inherited runtime object identity；source provenance 有限未绑定 |

前 3 个历史 archive/restore 的本轮读取由 root 统一进行；本 agent 没有启动任何远端 compile/probe 任务。第 4 个加强证据同样来自 root 在本会话中对真实 archive 的读取。下述本地/Git 记录由本 agent 独立读取。

## ActualFrozenSlotCoefficientRegrouping：已有强绑定

root 在真实归档中确认：

```text
/workspace/line-b-w627-20261206/b-w627-label-native-recovery-20261206.zip
  logs/round-next-b/checkpoint-manifest.json
  recovered_modules[ImbalancedChen.ActualFrozenSlotCoefficientRegrouping]
```

对应值：

- source SHA256：`8f609edc91cfc6afb1b1129474277c8972518303aed5f5be511b23a78465c42a`。
- olean SHA256：`da23b186060e0a906a8574b79eae5da2f342a7ae7b0cef2b9fe727a5477385a5`。
- 原 compile、audit、kernel exits 均为 0，并有对应日志哈希。
- ZIP 含实际 source、olean、ilean；不是只有哈希或只记录 module 名字。

本地已读取的 `work11/reuse-sources/ActualFrozenSlotCoefficientRegrouping.lean` 具有相同 source SHA256，Git blob 为 `d353f59d377d98d9f6ba2ffe35bb4d3878aee94a`。在发现原 ZIP receipt 前，这份本地源码只能当作源码比较候选；现在通过独立历史 receipt 才得到上述 source/object 绑定。

另外，固定 C HEAD 已提交的

`docs/source-only/20261207-f086-w16-whole-atom-coefficient-regroup/checkpoint.json`

Git blob 为 `adb5adfd720ddecf9722f79923f6058778120589`。其 `direct_import_objects` 同时记录：

```text
ActualFrozenSlotCoefficientRegrouping  da23b186060e0a906a8574b79eae5da2f342a7ae7b0cef2b9fe727a5477385a5
ActualSmallRosser                      8b9d315af1bb29a66a9f2cde7d9fc348a150719752d65d35c26e44eb469ebaec
P5PresievedFineLabelPrimeBoxes         d14accdee11e361651edc49fb13a652f9c3980e6c38100fbb92979bd4c083632
```

该文件已保存到 `work11/reuse-sources/20261207-f086-w16-whole-atom-coefficient-regroup-checkpoint.json`。其新 regroup 模块的 compile task `0e7c95dcab6c4a569485521d0f7148aa` 记录 strict/kernel PASS；restore task `b2cf6df63f4b4f6f9a4cbdff154b2cca` kernel exit 0。这是额外的历史使用佐证，但**单凭** direct-import hash 不应推导 donor 的 source/object 绑定。

## 剩余 2 个对象的证据边界

### ActualSmallRosser

可确认的对象：

`8b9d315af1bb29a66a9f2cde7d9fc348a150719752d65d35c26e44eb469ebaec`

历史使用有两处：本 agent 读取的上述 C regroup checkpoint；root 读取的原 native-completion ZIP 的 `logs/round-w16-completion/checkpoint-manifest.json`，其中 `P5ZU1011OriginalW16SmallBetaMonomials` 的 direct imports 使用同一对象。

本地当前 Git 源码候选 `work11/reuse-sources/ActualSmallRosser.lean` 的 source SHA256 为 `0dbcd4e45ededb9edfb601d8249cc554b3e53291985c09557ed2a9f5d4fb2cdf`，Git blob 为 `7694cfab8b78a5df4a927ed14878935d2b4855f1`。**不将这两个源码标识填写为上述 olean 的已认证编译来源。** 该源码不在 root 已检查的 line-B `src` 中，origins JSON 也没有对应行。

### SmallRoughAttachment

可确认的对象：

`67ff4aaadecdf9daa6d68985549a075b91b81f615a502c9a2491662f3954bfb9`

root 已读取原 presieved-joint ZIP 中 `checkpoint-manifest.json` 的 `modules[].direct_imports`，确认使用同一对象。

本地当前 Git 源码候选 `work11/reuse-sources/SmallRoughAttachment.lean` 的 source SHA256 为 `8f69bb4f62110e54aeb69c371d4767253d8520d9d904e3dc97e578beaedfccba`，Git blob 为 `8eadffec1c24e742bd12906d02be91d2bb5209c4`。**同样只作当前源码比较标识，不冒充历史编译来源。** 该源码不在 root 已检查的 line-B `src` 中，origins JSON 也没有对应行。

### 合法的有限表述

```text
named_donors = 23
source_object_bound_named_donors = 21
inherited_runtime_object_only_named_donors = 2
inherited_runtime_object_only_modules =
  [ImbalancedChen.ActualSmallRosser, ImbalancedChen.SmallRoughAttachment]
all_named_donor_compile_sources_bound = false
full_transitive_dag_source_certified_this_round = false
unchanged_donor_modules_recompiled = 0
```

这两个缺口是明确的历史 provenance 限定。它们不等于发现了错误、伪公理或失败编译；也不等于已经证明当前 Git 源就是该对象的编译源。后续有确切历史 receipt 时再提高证据等级即可。

## 新模块验收与数学范围

root 本会话报告的实际验收为：strict compile 28.58 秒 PASS，指定声明 audit 5.345 秒 PASS，独立 kernel 28.333 秒 PASS；3 个声明仅依赖 `propext`、`Classical.choice`、`Quot.sound`，记录 512 条直接 type/value edges。最终 checkpoint 应引用 root 实际保存的 receipts 和对象哈希；本报告没有另行执行这些任务，也不代替原始日志。

可验收的新增结论只涉及原 W atom 的实际加权 `gamma1`、`gamma2`、beta-attached `rho3` 非零支撑与旧 `betaEndpointFactors` 的对应。它消去本地 helper 的支持前提，不给 caller 新增 `hmesh`、`hdis`、`htrace` 或解析假设。

| 必填审计项 | 本轮状态 |
|---|---|
| Goal ID | F086 / 主线 C / S1 |
| 真正消费者 | 原 W actual coefficient 的 medium factor 支撑适用；下游最终为 `P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 h1011 |
| 精确 cut before | C10 原系数与标量范数已有；同一实际三组系数的有效支撑尚未接到旧 betaEndpointFactors |
| 精确 cut after | 新模块对该有限支持连接通过 root 指定验收；旧两个模块 compile-source provenance 仍有限未绑定 |
| 新验收必要供应者 | 新公开支撑定理 1 个，其 private helper 2 个；不是 6 个新数学 donor |
| 新唯一数值 coverage | 0 |
| 实际验证 | root 报告 strict/指定声明 audit/kernel PASS；历史 donor 证据分为 21 source/object + 2 inherited object identity |
| 未解义务 | 同系数 SW、signed PP、density，原 retained selector / wall / collision 预算，h1011；以及本报告明确列出的 2 个历史源码溯源限定 |
| 原公式/阶段/terminal 新闭合 | 0；F086、S1、h1011 root 仍 OPEN |

Archive、restore、Release 是否成功由 root 的实际归档流程另行记录。新模块编译与 kernel PASS 不能替代可恢复对象归档，也不构成原稿解析结论的闭合。

## 已执行的只读查证范围

本 agent 查阅了本地 work/stage 历史 receipts、固定 C HEAD 的 old W regroup/normalized/beta checkpoint，以及原 B commit `d6a97e03ca4ffafe3348880ada48ae406c4f2bcf` 的 docs/verification 索引和少量相关 source/object manifests。默认 GitHub code search 未命中两个长对象哈希；该检索并非所有分支内容的完备否定证据。root 找到原 ZIP receipt 后已按指示停止进一步检索。

此审查没有修改 proof、调用远端编译或 probe、推送、发布或清理缓存。只保存了读取到的 checkpoint 副本与本报告。
