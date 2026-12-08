# Full87 → B 联合上下文：已执行八对象预检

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
