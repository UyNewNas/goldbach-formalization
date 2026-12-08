# F086：同一选中 W 行的全 rank 有限汇总

日期：2026-12-08。状态：**ISOLATED_STRICT_AUDIT_KERNEL_BINDING_RESTORE_PASS**。

本轮只完成一个必要局部声明：把已验收 C7 的逐 rank 恒等式，精确汇总成同一 selected W 行的全部 retained rough support 恒等式。**新增必要局部主声明 1；新增原 F086 公式闭合 0；新增 S1 终端闭合 0；新增有限数值覆盖 0。**

原分支为 `codex/mainline-c-f072-20261201`，基底提交为 `93160e383ea16a4a8cfe5bfdf74c8d9a1e71fe29`。没有改动旧 Lean 源码、生产 root import、依赖版本或工作流。完整机器可读记录见 [checkpoint.json](checkpoint.json)。

## 精确推进与原稿依据

新增声明：

```lean
ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W
```

实际源码位于 [P5OriginalWAllRankMesh.lean](../../source-only/20261208-f086-w-all-rank-mesh/src/ImbalancedChen/P5OriginalWAllRankMesh.lean)。它直接消费：

```lean
ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_actual_outerSigma_uniform_rank_mesh_W
```

沿用同一选中 W 行、原 `R = rankBound nu epsilon` 与在所有 N 之前选择的同一 mesh。对每个实际 `d ∈ rough`，C7 已证明 `d.primeFactors.card ≤ R`。用 pinned Mathlib 的 `Finset.sum_fiberwise_of_maps_to` 按 `d.primeFactors.card` 分纤维，再做两次 `Finset.sum_comm`，得到完整的 `r ∈ range (R+1)` 求和；逐 fiber 调用 C7 原恒等式。左侧不再带 rank filter。

保留原 `(-1)^r`、beta 奇偶选择、实际 smooth 权、residual-label 分母阶乘、三个 group-block 阶乘，以及 `Squarefree` 与 `retainedRoughTest`。`range (R+1)` 包括 rank 0、d=1 和最大 rank；rho=zeta 情形也未排除。逐 atom 的 gamma1/gamma2/rho3 one-bound 一并保留；它不表示外部 scalar 或总 scalar norm ≤1。没有新增调用者 hRank、tuple membership、Dwell 或解析估计假设。

冻结稿来源是 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的 `paper/release-20261106/en/coefficient-appendix.tex`：255–257 行规定 rank/mesh/N 的先后次序，279–281 行要求有限 atoms 和固定总 scalar norm。本轮只消除其中同一 W 行的全 rank 有限汇总缺口。新声明的所有原条件与实际系数比较见 [独立范围审查](evidence/scope-review-final.md)；准入与复用比较见 [准入票](evidence/scope-review-initial.md) 和 [复用审查](evidence/reuse-review.md)。

## 实际验收

唯一新模块首次目标编译即通过。工具链保持 Lean `v4.33.0-rc1` / `62eed1db4d67327ec8120be05f1a1b0847d74561`，Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，goldbach 依赖 `09b97db5764ade1246bfb77206baa1b124760958`。

| 验收项 | 实际结果 |
| --- | --- |
| 严格编译 | PASS，exit 0，23.4271 秒，日志为空 |
| `#print axioms` | PASS，exit 0，4.8886 秒；仅 `propext`、`Classical.choice`、`Quot.sound` |
| 新声明实际 type/value edges | 303 条：type 138、value 165；完整边集已保存 |
| 独立 `leanchecker` | PASS，exit 0，23.5785 秒 |
| 11 项 named source/object 绑定 | PASS：新增 1 项，复用原 C7 10 项；旧源码与实际解析对象哈希逐项相符 |
| archive backup / inspect / restore / verify | 全部 exit 0 |
| 恢复后的 audit | PASS，21.2620 秒；输出与初次 audit 字节一致 |
| 恢复后的独立 kernel | PASS，24.2504 秒 |
| 下载后二次内容核对 | archive SHA、manifest SHA、33 个文件条目的 SHA/size 全部匹配 |
| 旧模块重编译 | 0 |

严格编译/audit/kernel 任务为 `4b5709d10b0e4c7a9bd10dbc421b3649`；绑定和归档恢复任务为 `120d9964283342c4b2f8f294d0ef14e5`。实际命令、退出码与日志哈希见 [replay-receipts.json](evidence/replay-receipts.json)、[cache-gates.json](evidence/cache-gates.json) 和 [restore-acceptance.json](evidence/restore-acceptance.json)。

目标命令是：

```text
/opt/lean/bin/lean -DwarningAsError=true -o /workspace/c-f086-w-all-rank-mesh-20261208/lib/ImbalancedChen/P5OriginalWAllRankMesh.olean -i /workspace/c-f086-w-all-rank-mesh-20261208/lib/ImbalancedChen/P5OriginalWAllRankMesh.ilean ImbalancedChen/P5OriginalWAllRankMesh.lean
/opt/lean/bin/lean -DwarningAsError=true AuditWAllRankMesh.lean
/opt/lean/bin/leanchecker --verbose ImbalancedChen.P5OriginalWAllRankMesh
```

这些命令在隔离目录的 `src` 中、使用回执中的实际 `LEAN_PATH` 运行。回放脚本拒绝覆盖既有输出目录，只软链接复用旧 namespace 对象，并只编译本模块。[完整直接依赖边](evidence/direct-dependency-edges.json) 确认 C7、`Finset.sum_fiberwise_of_maps_to` 和 `Finset.sum_comm` 均出现在实际 proof value 中。205395 字节的完整 `#print`/axiom/type/value 原始输出保存在真实 archive 的 `round/logs/audit.log`，哈希为 `b9b5443a1b0648a93dce1d5ea5ff5d200559f9674240df5426b132de20f68143`。

这 11 项绑定是明确列举的供应者子集，不是完整生产传递依赖闭包。历史 BoxCertificates 对象继续绑定其实际 `d9015557…` 源码，没有把不同的工作分支 `c2ababe…` 字节追认给旧对象。详见 [source/object manifest](evidence/resolved-source-object-manifest.json) 与 [binding report](evidence/binding-report.json)。旧验收只作复用，不冒充本轮 fresh replay。

## 实际对象归档与恢复

增量包 `f086-w-all-rank-mesh-20261208.zip` 共 187376 字节，包含实际新 `.olean`（233536 字节）、`.ilean`（28113 字节）、对应源码和审计证据。使用既有、未修改的 `lean_cache.py`，没有新建通用缓存工具。

| 身份 | SHA256 |
| --- | --- |
| 新 Lean 源码 | `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328` |
| 新 `.olean` | `85949530dbe1a6a0f726481a43987ded156a1e1352e5dbaa124bc902e43ce2d8` |
| 新 `.ilean` | `082c514d9e0a4f323cc40e9d22af830ee9e40d3bec03381fb247e0260ce971f6` |
| archive | `9e9c374b1b899125fe6356340c8818f286f7d018bd53af7b3e1cc9ddf785876e` |
| manifest | `77471b194f3b59b3dfbde59008bdd047c8c9e340f22cab9407fd10e869a11fdc` |

已在独立目录 `/workspace/c-f086-w-all-rank-mesh-restore-20261208.2f4cmqd9` 恢复，并核对恢复对象、imports、audit 和 kernel；文件已下载、逐条核对并持久保存。它是**增量包**：需要原 C7/C6/C/B donor 对象和锁定环境，并非完整可独立重建的生产 DAG。33 条归档项包括证据；旧 namespace 的 2123 个软链接条目不计为已打包对象。

GitHub Release 尚未发布。当前回合只读探测仍报告编译环境 GitHub DNS 解析失败、`gh` 不存在，当前连接器没有 Release/asset 写入工具；没有读取凭据或重试登录。证据见 [本轮发布通道检查](evidence/release-channel-check-20261208.json)。实际对象及已验收恢复副本均保留。

## 终端增量与下一必要前提

真实下游仍是 `ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁`：对每个 δ>0，充分大偶数 N 上有原 `U10(N)+U11(N,E N)` 的联合上界。该消费者的实际源码 Git blob 为 `d5639f38d8c3c55b4fce6138ce5a2a1671e10571`，与本轮核对的分支一致。

| 项目 | 本轮前 → 本轮后 |
| --- | --- |
| 同一 W 行的全 rank、全部 retained support 精确汇总 | OPEN → 已严格编译、审计和独立内核验收 |
| 同一族、N 增长前固定的 total absolute scalar norm | OPEN → OPEN |
| 全 prefix/policy 覆盖与 crossing/order/rough-wall 预算 | OPEN → OPEN |
| 实际 SW/PP/density 与 h₁₀₁₁ | OPEN → OPEN |
| 原 F086 / S1 终端 | OPEN → OPEN；新增闭合均为 0 |

下一项应先核对当前 `groups/groupBlocks/occurrenceLabel` 外部 scalar 的已有供应者，以同一已验收 all-rank family 证明原稿要求的 N-uniform 总绝对 scalar norm。旧 rounded-Dwell scalar 定理的对象不同，不能通过新增 Dwell 假设直接套用。没有据此启动新 policy、前缀全覆盖、解析根工程或 S2 精度任务。

成本选择：直接复用 C7 和 pinned Mathlib 只需一个精确汇总模块；没有重新支付 rank/mesh、物理系数或旧依赖证明成本。此处无需改常数、减精度或另建 S1 弱式。完整 F086 原解析根的剩余成本仍未知。生产 root 构建未运行；该提交沿用 `[skip ci]`，目标严格编译与恢复验收已经实际完成，不把本地验收说成全项目 CI 或完整数学闭合。
