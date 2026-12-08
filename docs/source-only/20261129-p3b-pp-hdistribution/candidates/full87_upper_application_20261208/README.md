# 原 Full87 供应者接入 B 上界：联合应用检查

> 最新验收（2026-12-08）：原 B-only `ContractDefinitionalCheck.lean` 的两个匿名
> `Iff.rfl` 例子已严格通过，确认现有 B 谓词的字面定义。Full87 联合检查仍未编译。
> 原七对象包已恢复；包外直接项目依赖仍有 10 个名字未找到，另 1 个模块的三个候选
> 现已全部核定不符合原 A 对象哈希。没有重编大 payload，原应用源码保持原字节。
> 回执与具体阻塞见 [恢复及预检记录](../../evidence/full87_joint_context_preflight_20261208/README.md)。

## 原候选记录（后续状态以上方实测为准）

日期：2026-12-08（Asia/Shanghai）。**状态：SOURCE_ONLY / UNCOMPILED。**
本目录是一个范围固定的联合验收候选；本轮没有启动 Lean 任务，没有新增已验收
供应者、完整 frozen 公式、S1 根或数值覆盖。

## 已完成的源码接入

[Full87UpperApplicationCheck.lean](Full87UpperApplicationCheck.lean) 含一个匿名
`example`，直接应用已有的
`P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above`。
它不增加生产 theorem、替代 predicate 或新的外部输入合同。

| 原 B 消费者前提 | 检查文件中的来源 |
|---|---|
| `htag` | 已验收 `P3BOriginalFull87FirstPrefix.tag_preservesFirst` |
| `hfirst` | 已验收 `keep_singleton_iff_historicalFirstTests` |
| `hMajor` | 原 A selector 的整数 rough-majorant 输出，复用 `actualSmallRoughIndicator_eq_sieveProduct_natAbs` |
| `hCap` | 原 A selector 的严格 `q < N^(599/1000)` 输出，复用指数单调性得到 `q ≤ N^(3/5)` |

`hRoughMajor` 和 `hStrictSupport` 在检查中仍是原 A 输出的投影输入；本文件
没有构造整个精度族的共同 witness；`d delta` 仍是参数化的 `OriginalData`，
原第四档案的实际选择尚未在本文件实例化。这里只检查这些已存在输出在正确上下文中
如何交给原消费者，不能据此登记完整实际实例已经闭合。

实际族固定为 `CompilerReads.keep/tag (width (r delta)) (n delta) (d delta)
(fallback delta) N`，使用原指数 `nu * beta(delta)^2` 和 `nu * beta(delta)`。
历史 mesh 始终是 `(d delta).m`，独立 fallback 保持 `fallback delta`。
所有精度选择先于 N；`hAbove` 的原宽度选择顺序、实际系数、物理截点、导子预算
及 `log^17` 要求保持。原八项 `ClassicalInputs` 和全部数值 density 条件保留。

原 A selector 的当前 source SHA256 与历史验收一致。其 density 结论仍是
`raw(parent6) - sum cellIntegral + eta`，不是已证的 `densityConstant + delta`。
详见 [ACTUAL_INPUTS_REUSE.md](ACTUAL_INPUTS_REUSE.md) 和
[SOURCE_BINDINGS.json](SOURCE_BINDINGS.json)。

## 本轮检查与修正

源码审查发现：`filter_upwards` 保留的连续 `let` 会被后续 `intro` 消耗；直接
`intro hEven k` 会有变量错位风险。majorant 和 support 两段均已显式先清理
`let`，再引入自然数参数。这是静态修正，尚无 Lean 编译反馈。

最终候选 SHA256：`fdbff737abe09c2107c0aa04da656df3210398e0a957680f1cff5b164992e8c5`。
源码记录见 [JOINT_CHECK_SOURCE_RECORD.json](JOINT_CHECK_SOURCE_RECORD.json)，
静态核对见 [STATIC_CHECKS.json](STATIC_CHECKS.json)，独立审查见
[JOINT_CHECK_REVIEW.md](JOINT_CHECK_REVIEW.md)。

## 编译阻塞与最小下一步

本轮 P1、Slava 均返回 `Session terminated`；原 P3 Workspace 返回 HTTP 429，
一次有界重试仍返回 429。没有向这些环境提交编译任务或修改连接设置。
本地也没有发现 Lean 工具链。详见 [COMPILER_AVAILABILITY.json](COMPILER_AVAILABILITY.json)。

已有 B/A 源码基础布局不同，但当前 B 缓存的对应对象身份尚未核定。**不能仅凭
源码差异就推断整条 B 链需要重编。** 先使用
[preflight_existing_context.py](preflight_existing_context.py) 读取八个指定旧对象，
总哈希量上限 2,554,456 字节；全部匹配后才执行
[JointFirstPrefixPreflight.lean](JointFirstPrefixPreflight.lean) 的联合导入与两个
匿名接口例子。脚本没有恢复缓存、复制对象、链接缓存或编译依赖的操作。

在已经通过既有缓存流程恢复的一致上下文中，指定其实际路径后运行：

```bash
python3 preflight_existing_context.py \
  --project-lib /workspace/EXISTING_COMPLETE_CONTEXT/lib \
  --lean-path-file /workspace/EXISTING_COMPLETE_CONTEXT/lean-path.txt \
  --lean /workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean \
  --source JointFirstPrefixPreflight.lean \
  --output /tmp/b-joint-firstprefix-preflight-20261208.json
```

这些是占位路径；本轮没有声称该联合目录已存在。原 P1 的临时目录不跨任务保留，
须在同一任务结束前取回打印的 receipt。若预检失败，只处理其具体缺失／不兼容
边界；本轮没有批准或启动 1087 个 B 对象、完整 A prefix 数据或第四 payload 重建。

预检通过后，在同一个实际 LEAN_PATH 下以 `Elab.async=false`、
`warningAsError=true` 检查上述最终应用文件。它是匿名接口检查，成功也不计新
生产声明或公式闭合；任何后续生产接入仍须匹配的 kernel 与实际依赖审计。
详见 [CONTEXT_REVIEW.md](CONTEXT_REVIEW.md)。

## 范围与计账

复用原 full-b 消费者服务于 S1 `b=3/4`，不重建 S1 专属解析链。原冻结 1106 稿、
S2 范围、八项外部输入、原 actual rho/tag/owner/sign 与既有验收保持。
同一实际 Above、匹配的数值 density、共同参数选择及原输入适用性继续开放。

| 本轮项目 | 计账 |
|---|---:|
| 新生产声明 | 0 |
| 新 Lean 编译／kernel 验收 | 0 |
| 新已验证必要供应者 | 0 |
| 新完整 frozen 公式／S1 根 | 0 / 0 |
| 新数值覆盖 | 0 |
| 联合应用候选 | 1，未编译 |

[TERMINAL_DELTA.json](TERMINAL_DELTA.json) 明确区分源码进展、未运行验收和保留的
数学义务；[REUSE_ADMISSION.json](REUSE_ADMISSION.json) 记录成本与路线选择。
本轮无新编译对象归档；之前的验收归档与 Release 待发布状态保持独立。
