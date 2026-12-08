# C13 最终交付范围审核

日期：2026-12-08。结果：**`PASS_FINAL_DELIVERY_SCOPE`**。未发现阻断项。

本审核只读 `stage13`、本轮实际源码及已下载的验收/归档材料，只新写本报告。未修改 stage、proof、archive，未编译、执行远端任务或操作 Git。本报告写成时 stage 为 73 个文件，全部位于获准的两个新增 docs 目录；主执行若随后复制本报告，应成为第 74 个文件。

## 身份与精确范围

- 当前续跑基线是 `2cf074f26dafbb756cf4fdfc6c3110afc9ccaf01`，授权分支 `codex/mainline-c-f072-20261201`。尚未发生的 push/最终提交不由本报告预填。
- 主 proof `P5OriginalWPhysicalDyadic.lean` SHA-256 为 `29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19`；与已审候选、真实接受源码及下载归档逐字相同。
- 修复供应者 `P5UniqueHalfOpenDyadicFactors.lean` SHA-256 为 `d28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312`；同样逐字匹配接受对象对应源码。两 proof 与四个 Audit/Resolve 驱动共六个交付源文件，都与实际归档相同。
- 原 15 个 coefficient lets、signed scalar、group factorial、beta parity、smooth multiplier、`Squarefree/retainedRoughTest` 与 product 顺序保持。应用 C10 时仍取 beta 指数 `ell := nu * epsilon`，未重新选择 mesh、改变参数顺序或添加 caller proof 假设。
- 公开成果只有原 Wsum 到实际三个 `Part3.factorCarrier` 的精确 dyadic 有限重组。README/checkpoint 均未把它说成已构造完整 `MediumAtom`、已建立 Fret 与 discrepancy 的解析同一性，或已证明 signed Medium/PP。

## 旧源码标头与修复分类

供应者仍保留原 `SOURCE ONLY / UNCOMPILED / ZERO FORMAL CREDIT` 注释。**该标头是原源码的历史文字，不代表本轮已经取得的对象验收状态。** 当前状态由精确 source/olean/ilean、两次源码尝试记录和本轮 strict/audit/kernel/restore receipts 确定。为保持已接受源码和归档身份，本审核没有要求再改该注释。

旧失败输入完整保留。再次比较公开声明头，**16 个 public headers（3 defs + 13 theorems）原封不动**；原三个定义内容保持。变动仍限于 `piece_one`、`piece_support`、`active_length_le`、`length_one_le` 四个 proof bodies 的 elaboration 修复。

交付正确记录为 `MINIMAL_EXISTING_PROOF_REPAIR_AND_VERIFICATION`，未把 16 个旧声明或四处修复计为新数学。主候选首次通过、旧供应者两次源码尝试、两套 harness corrections 均为 0；已验收旧模块重编译 0。

## 实际验收与来源边界

- 新主模块 task `7651e092922d43bb892773fc918a0ad1`：strict/audit/kernel PASS；审计 4 个声明，含 1 个自动生成 proof；550 条直接边，分为 142 type / 408 value。
- 必要旧供应者 task `b9d9001cfa3f45fc985f74fed529a14c`：strict/audit/kernel PASS；16 个声明，893 条直接边，分为 177 type / 716 value。
- 两模块仅使用既有 `propext`、`Classical.choice`、`Quot.sound` 或其子集。公理、声明数与直接边计数分别与实际 result/edge 文件一致；没有把这些直接边数量称为完整 production DAG。
- 25 个源码—对象绑定与 3 个 runtime-only 对象分层明确，合计 28 个 named objects。三个限制仍为 `ActualSmallRosser`、`SmallRoughAttachment`、`Part3DistributionTargets` 的历史编译输入来源未闭合；没有把同名当前源码反向认证为历史 compile input。
- 新增历史 NumericGates 绑定使用精确已编译源码/receipt；其旧证明未重做，未虚报成新的四 gates 数学成果。
- 原生产 root build 保持 `NOT_RUN`，生产模块及 workflow 不在本次 stage 中；stage 只包含两个新增 docs 目录，没有 `.olean/.ilean` 二进制被混入 Git 文本 staging。

## 归档与计数

实际增量包为 **435,572 bytes**，清单 **63 个条目**；SHA-256 为 `8add1aa698914dcc721c41803e979bc5659745c679086b699740cb1b4a4e1174`，manifest SHA-256 为 `cd1e1612e1b0af71571f3e39ce26be1cff5aaba062e60d30a111210946fa3613`。本地归档字节身份与 checkpoint/download 记录相同。

恢复 task `07481eb8ded04867884ac4aaa49e82a8` 已通过；两模块的恢复 audit 和 kernel 日志均与首次通过日志 byte-identical。归档包含两组实际对象、精确源、驱动和证据，仍依赖 prior donors；README/checkpoint 没有将其称为独立完整生产依赖包。保存成功信息仅记录 status/name/size/receipt SHA，未复制私有保存 receipt 或文件 ID。

数学增量明确为 **1 个必要实际重组祖先、0 个原冻结公式闭合、0 个 h1011/S1 根闭合、0 个新增有限数值覆盖**。完整同 mesh geometry/gates、Medium admissibility、Fret 的真实解析实例、logarithmic chart cost、uniform SW/PP、wall/selector/collision 及原根仍 OPEN。

Release 仍未发布；本轮 probe/upload 均为 false，历史能力检查由 C12 原样继承，没有冒充本轮新检查。

## 被审交付文档身份

- `checkpoint.json`：`dc8fa4c71763e70c1cc18d3ea2ee8d35650d1e8380203fd72b79c5bfefa34c47`。
- 主 `README.md`：`b1293403c779b67859c768e5c472e781a4274d47789bec53e0df281342fd613e`。

以上文档与实际 source、source repair、验收回执、有限来源边界和归档状态一致，可以由主执行在原授权范围内完成提交。
