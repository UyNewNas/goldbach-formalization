# Full87 → B 联合上下文：已执行八对象预检

## 2026-12-08 最新跟进：B 字面接口已验收，A 候选身份已排除

本轮基线：`447e60bfdf89087645d6ebd736a6a8e6faab6ccb`。
原有 `ContractDefinitionalCheck.lean` 已在现有 B 环境严格运行成功：
`historicalFirstTests` 和 `preservesFirst` 的两个匿名 `Iff.rfl` 例子均通过。
源码仍是原 938 字节，未增加生产声明或编译对象。首次 80 秒超时后，45 秒纯导入诊断
显示依赖读取仍在进行；一次有界重试返回 exit 0，观测用时 15.005 秒，日志为 import 12 秒、
elaboration 6.03 毫秒。完整过程见
[B 原接口验收回执](../full87_first_prefix_20261207/CONTRACT_CHECK.json)。

原 A pin `ffa1886656a1bd9f47dde64fdddccabf60fbe898` 中的历史 source-binding
收据现已为 `P4AUpperTaggedBetaAttachment` 绑定预期对象身份：166512 字节、SHA256
`8abc4a3da7bd3aa4a9ac4e920c4a5b96b9389784830d445e22bd90273383d358`。
三个现存候选实测分别是 166544、166544、166416 字节，全部哈希不匹配。
因此上一轮“10 个名字未找到 + 1 个身份未绑定”已更新为
**10 个名字未找到 + 1 个模块的三个候选均不匹配**。旧 62 项清单的 28/34 计数没有改变。

只读取七个已有 A 相关归档的成员清单，未找到这些缺项的匹配对象；F035 归档仅含
上述 166416 字节候选。代表性 `P1SavedSixthFirstKeyBlock0` 的原源码第一层就导入
`P4AOriginalSavedSixthArchive`，并消费其九个私有 literal。因此没有把小对象尺寸当作
轻量补编依据，也没有排队重建大 payload。确切来源、对象核验与停止条件见
[DIRECT_IMPORT_IDENTITY_RESULT.json](DIRECT_IMPORT_IDENTITY_RESULT.json)。

B 字面定义检查通过与 A/B 联合验证分开计账。原 A 上下文仍不完整，原样八对象联合门槛、
Full87 实际上界应用、独立 kernel replay 均未在本轮完成；新数学供应者、完整冻结公式、
S1 根、数值覆盖和依赖重编均为 0。没有更改原八项外部输入或 S1/S2 证明范围。
缺失原缓存的恢复在有新可用归档或原 worker 恢复后继续；不重复无新增信息的全目录搜索。

以下保留上一轮的恢复观察；其中“候选身份未绑定”已由本节的新核验结果更新。

## 2026-12-08 后续：七对象已恢复，真实直接导入缺口已测出

本次基线：`847e180c7281ec897fd44ace888ea0c306392933`。
状态：**PARTIAL_CACHE_RECOVERED_JOINT_IMPORT_CONTEXT_BLOCKED**。
完整任务、原样回执、工具身份与本轮 terminal delta 见
[CACHE_RECOVERY_RESULT.json](CACHE_RECOVERY_RESULT.json)。

三件原先仅尺寸相符的对象已用现有 `lean_cache_inventory.py` 完成 SHA-256 核验：
`OriginalAscendingThirteenExportOwnershipJoin`、`OriginalAscendingThirteenLiteralAffineRows`、
`OriginalDescendingFifteenLiteralAffineRows`，总计读取 95,967,992 字节。
原 62 项声明清单现在是 **21 件现存对象身份匹配 + 7 件存档对象身份匹配 + 34 件无匹配对象**，
仅尺寸相符项为 0。七件落地不再次增加不同对象总数。初次 2 MB 小对象哈希限额仍只属于旧盘点；
本次补验只覆盖上述三件，不提高全局扫描上限。

原 `full87-firstprefix-20261207.zip`（834343 字节，SHA-256
`dc197ef6006146ab58ab3aeee282eac5cafc34fa0ac1a6f6cf6e6c425906dae9`）
已恢复至 `/workspace/b-full87-incremental-restore-20261208-xkggltm7`。
ZIP 的 29 个成员通过 CRC 检查，原 manifest 的 28 项 payload 全部匹配；七件 `.olean`
提取后再次匹配原哈希，总计 2,185,976 字节。归档保持 `standalone_dependency_bundle=false`。

现有 `lean_cache_imports.lean` 在 pinned Lean 4.33.0-rc1 下成功读取这七件对象的真实
`ModuleData.imports`。包外直接项目依赖为：

| 导入者 | 包外直接项目依赖 | 本轮实际观察 |
|---|---|---|
| `P1SavedSixthFirstKeyBinding` | `P1SavedSixthFirstKeyBlock0` 至 `Block5`；`P1HistoricalFifthFiniteFallbackLaterPreservation` | 七个文件名均未找到 |
| `P4ACommonPolicyTaggedCompiler` | `P4AUpperTaggedBetaAttachment`；`P5OriginalCommonRefinedConstructor`；`P4AHistoricalPhysicalSavingsReserve` | 首项找到三个旧路径，但未绑定所需 A 验收哈希；另两项未找到 |
| `P4AOriginalFull87FiniteEighthCap` | `P4AOriginalFull87StrictActionTrim` | 未找到 |

上述所有模块均带 `ImbalancedChen.` 前缀。检查仅包括现有 B/C 包视图和一次
`/workspace` 精确文件名搜索（11 个名字，exit 0，用时 5.33 秒）；未哈希候选替代对象，
未递归构建 import 图。11 项中只有 LaterPreservation、CommonRefinedConstructor 和
StrictActionTrim 三项在旧 62 项清单，其余八项不在。这证明旧声明清单不能充当完整导入清单；
**34、11 或二者去重所得数量均不表示必须重编的对象数**。

本轮完成的是对象身份、隔离恢复和直接导入头读取。目标联合导入、实际应用 elaboration、
kernel replay 与新声明闭包均未运行；现有八对象门槛和 171 行匿名应用源码保持原字节。
没有新增 Lean 生产声明、数学供应者、完整 frozen 公式、S1 根或数值覆盖，依赖重编为 0。

当前下一步是恢复这组真实导入缺口所需的原 A 对象及匹配上下文，之后才运行原样联合检查。
P1 仍返回 `Session terminated`；Slava 可用。共同原 A witness、相同 actual rho 的 density / Above、
原八项 `ClassicalInputs` 的适用性仍开放。S1 `b=3/4` 与原稿/S2 边界保持。
本轮未发布 Release：可用连接没有 Release 上传操作，Slava 上没有 `gh`；已验收原包已在 Slava 就位。

## 上一轮预检记录（以下保留当时观察）

日期：2026-12-08（Asia/Shanghai）。执行基线：`cc7664acf781a43bb62d51fb34cf490a675c0c6f`。
状态：**VERIFICATION_BLOCKED_CACHE_FRONTIER_MEASURED**。

Slava 编译连接本轮已恢复，实测 Lean 为 4.33.0-rc1、commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`。上一轮原样八对象预检已执行，
在对象身份门槛返回 exit 2；**尚未启动 Lean 导入、候选 elaboration 或 kernel 检查**。
这次是实际缓存边界测量，不是新数学证明验收。

## 实测门槛

任务：`421b349fe5214780b1cc145743d6f72b`。
既有包：`/workspace/b-f045-above-upper-20261207-ql99p1pf/lib`。

| 预检项 | 实测结果 |
|---|---|
| `FrozenRosserPolicy` | 368448 字节，与 A 验收的 352608 字节不符；按原门槛未哈希 |
| `FinitePrimeGeometryCore` | 358352 字节，与 A 验收的 509912 字节不符；按原门槛未哈希 |
| `P1Full87ActualCompilerReads` | 缺失 |
| `P1Full87ActualFiniteEighth` | 缺失 |
| `P4ACommonPolicyTaggedCompiler` | 缺失 |
| 两条 `P3BOriginalFull87FirstPrefix` 模块 | 均缺失 |
| `P3BTaggedHighConductorUpperTerminal` | 404936 字节，SHA256 与原验收完全匹配 |

完整原样收据见 [PREFLIGHT_RESULT.json](PREFLIGHT_RESULT.json)。
预检脚本、两个匿名接口例子和 171 行实际应用候选均保持原字节。
原收据的 `base_b_commit=11dc833...` 是既有脚本绑定的历史 proof pin；
本次执行时的 B 分支基线是上方 `cc7664a...`，两者含义不同。

## 有界恢复核对

原 P1 A 路径在 Slava 中不存在；P1 连接仍返回 `Session terminated`。
已有 C 上下文的两个基础对象与 A 验收 SHA256 相同，因此存在可复用基础，
但不能把该上下文视为完整原 Full87 A 缓存。

只对原前缀验收的 62 个声明闭包对象做定点比较。每个远端对象先检查大小，
仅在大小匹配且不超过 2 MB 时读取哈希。另恢复既有
`full87-firstprefix-20261207.zip`，确认 ZIP 整体身份和其中七个 `.olean` 的身份。

| 这一固定清单的比较结果 | 数量 |
|---|---:|
| 现有 B/C 包视图中 SHA256 匹配 | 18 |
| 已保存增量归档中 SHA256 匹配，且与上一行不重复 | 7 |
| 仅大小相符，尚未哈希 | 3 |
| 在所检查包视图中没有匹配对象，且归档未覆盖 | 34 |

**62 是旧声明闭包清单，既不是完整传递 import 清单，也不是待重编数量。**
三件仅大小相符对象不能计为已恢复。原七对象增量归档也不是完整依赖包。
对应原始行、候选路径、对象哈希和限制见 [OBJECT_COMPARISON.json](OBJECT_COMPARISON.json)。

对三个具体文件名的 `/workspace` 有界只读搜索完成，均未找到真实文件：

- `P4AOriginalSavedSixthArchive.olean`，原验收对象 591578344 字节；
- `OriginalDescendingFifteenExportOwnershipJoin.olean`，原验收对象 86792784 字节；
- `P1Full87ActualCompilerReads.olean`，可从上述已保存增量归档恢复。

这项搜索没有哈希或重建大 payload。所有现有缓存、G19 与 A/C 生产文件保持原样。

## 路线决定与下一步

直接给旧 B 包补两条 prefix 的路线不满足实测门槛。仅替换两个基础对象也不足：
已有源审查指出 A Core 与 B 的六个原 owner 存在声明归属/进口布局差异。
本轮没有修改预检期望哈希来接受旧布局，没有组装未经证实的混合环境。

优先经已有缓存工具恢复完整、匹配的原 A import 上下文；再在隔离的完整包视图中
保留 A 的共享模块，只补必要缺失的 B 对象。随后执行原样八对象预检；通过后，
同一 LEAN_PATH 严格检查既有 `Full87UpperApplicationCheck.lean`。
恢复与受影响重验的总成本目前未知；不据历史缓存规模启动整条 B 或 A payload 重建。

即使联合检查通过，同一原 A witness、数值 density、实际 Above 与原八字段
`ClassicalInputs` 的适用性仍须分别接通。参数必须先于 `widthMax` 和 N 固定。
本轮没有增加解析结论、外部假设、S1 包装或替代 rho。

## 计账

新已验证数学供应者 **0**；新完整 frozen 公式 **0**；新 S1 根 **0**；
新数值覆盖 **0**；新生产声明 **0**；依赖重编 **0**。
已恢复可用编译连接，并查明旧 B 基础对象不符合目标 A 验收身份；
旧 B 两对象的完整 SHA256 未计算，不能据大小检查声称已核定其全部身份。
当前阻塞已收敛为匹配 A 上下文的恢复。

[VALIDATION_RESULTS.json](VALIDATION_RESULTS.json) 记录实际任务、命令、工具链与未执行的验收层级；
[TERMINAL_DELTA.json](TERMINAL_DELTA.json) 记录前后阻塞集和成本决策。
本轮未生成新的编译对象归档，也未发布新的 GitHub Release。
