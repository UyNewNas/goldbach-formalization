# 主线 B：原 Full87 两条首前缀接口的 v2 范围

日期：2026-12-07（Asia/Shanghai）。原 A 上下文两目标验收：**PASS**。
原 B 定义展开检查：**BLOCKED**（Slava `Session terminated`，未执行）。

## 本轮目标

仅处理同一原 Full87 actual family 的两条必要有限接口：

1. singleton keep 的真值等于原历史两测试，即现有 B `historicalFirstTests`。
2. 相同实际 tag 保留二素数 word 中较大素数的 keep 决策，即现有 B `preservesFirst`。

两个结论采用原 B predicate 的完整文字展开，没有新定义、额外前提或 policy
替换。实际 keep/tag 都是原 `CompilerReads` 的
`(P4AOriginalFull87HistoryCore.width r) n d m N` family；历史参数仍为
`(d.e : ℝ), d.m`。两声明对 cap/w/z 的原量词保持，在 B 实际 cap=N 用法中
不改变 Q、rho、support、densityConstant 或 fullb。

它们面向现有实际消费者
`P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above`
的 hfirst/htag 接口；本包不新增上界终端或薄 wrapper。

## 本次实际验证方式与结果

根代理已在 P1 原已验收 A 对象上下文中，以单任务验证两条 v2；新产物只在该
任务的隔离 `/tmp/b-firstprefix-v2-20261207-22jb8fyk` 目录内顺序使用。
任务间不复用临时产物，没有使用 `/usr/bin/time`。
这复用完整原 A import 环境及已核的历史对象，不迁移整个 B Medium 链，不重算
saved-sixth certificate，不恢复或构建 density 核、第四层 payload。

原 B 环境的两个原定义文字展开 `Iff.rfl` 检查因 Slava 返回
`Session terminated` 未执行，状态为 **BLOCKED**。
已通过的新证明 A 上下文与该 B 检查上下文分别记录；不声称 A/B binary
已可混用，不声称完整 B consumer 与新供应者完成联合编译。

主结果 `VALIDATION_RESULTS.json` 记录：hfirst strict 25.768 s、
kernel 8.641 s；htag strict 7.197 s、kernel 8.279 s，均 PASS、exit 0。
闭包审计 22.260 s、恢复导入检查 6.336 s，也均 PASS、exit 0。
闭包访问 18887 个声明，其中 1184 个项目声明、62 个项目模块，8 条指定旧
证明供应者均实际消费；仅含 `propext`、`Classical.choice`、`Quot.sound`
三项标准公理，未解析依赖和未进入 proof 的指定 helper 清单均为空。
本次没有全项目 fresh build 或全部传递依赖的 kernel replay。

## 保持的证明边界

- 主线仍为原 S1，`b = 3/4`；原 Full87 rho、历史 policy 和 actual family 保持。
- F043 的 sameAbove 仍 open；本轮不尝试全部 Medium cover，不产生新的分布估计。
- 原 high-conductor Above/log 预算、已付 low/subhalf 和 exact-zero 接线不重审、不改写。
- 数值 density 未因两条有限接口得到证明；不进入整 A density 核或第四层 payload。
- 原 8 项 `ClassicalInputs` 仍保留原来的稿外输入边界；两声明不证明、删减、替换
  或加强这些输入。
- hMajor、hDensity、hCap 及原终端其余应用条件保持；本轮不把源码可投影性记作
  完整上界应用已经闭合。
- F049 已有完整严格原 mass 供应者不重复；不另作 PNT/Mertens 或通用 F048。

## 当前可计入的增量

| 项目 | 当前值或状态 |
|---|---|
| v2 已验证模块 | 2 |
| v2 已验证公共声明 | 2 |
| 新 predicate / 新通用框架 / 新外部输入合同 | 0 / 0 / 0 |
| 新目标 strict 编译验收 | PASS：两目标均 exit 0 |
| 新目标 kernel replay 与依赖审计 | PASS：两目标 replay 与实际闭包审计均 exit 0 |
| 新目标恢复导入 | PASS：恢复后的目标为真实文件 |
| 原 B predicate 定义展开检查 | BLOCKED：Slava `Session terminated`，未执行 |
| 新数值覆盖 | 0 |
| sameAbove、数值 density 或完整 hUpper 闭合 | 0 |
| 完整 frozen formula / S1 root 闭合 | 0 / 0 |
| 完整 B consumer 联合编译 | 未执行，不作完成声明 |

五个原 A 对象的匹配证明历史供应者的对象身份；本轮新目标的真实编译、kernel
和依赖证据已返回。后续实际 B 消费者集成仍需自身的联合环境验收，不能将本次
有限接口验收记为完整 hUpper 或 S1 根闭合。

## 已回取归档

任务 `job_1171df5c267f437aa4a69a53661e6bf9` 的实际回执为
`P1_TASK_RECEIPT.json`，状态 `succeeded`、exit 0。
归档回执为 `ARCHIVE_RECEIPT.json`：
`full87-firstprefix-20261207.zip`，834343 字节，SHA256
`dc197ef6006146ab58ab3aeee282eac5cafc34fa0ac1a6f6cf6e6c425906dae9`。
ZIP 完整性、全部 payload hash 及本地回取核验均 PASS。
归档是本轮有限增量，不是完整依赖包；归档回取与校验也不等于完整 B consumer
联合编译或 Release 上传完成。
