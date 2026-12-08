# F086：同一选中 W 行在 N 前固定的总绝对 scalar norm

日期：2026-12-08。状态：**ISOLATED_STRICT_AUDIT_KERNEL_BINDING_RESTORE_PASS**。

本轮只补上已验收 C8 同一 selected W 行、同一全 rank atom 族的固定总绝对外部 scalar norm。**新增必要公开主声明 1；新增手写私有 helper 5；Lean 自动生成 proof auxiliary 1；实际审计声明共 7。新增原 F086 公式闭合 0；新增 S1 终端闭合 0；新增有限数值覆盖 0。**

分支为 `codex/mainline-c-f072-20261201`，基底提交为 `360396d9dbad94a75fc324829b38d41ef1ca410f`。严格编译、全 7 声明审计、独立 kernel、16 项 named source/object 绑定及独立目录恢复后回放均已通过。实际对象包已下载，55 项内容二次核对、持久保存及保存后的哈希复核均通过。完整机器可读记录与最终 Git 回执见 [checkpoint.json](checkpoint.json)。

## 精确推进与原稿依据

新增公开声明：

```lean
ImbalancedChen.P5Z.OriginalWScalarNorm.exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm
```

源码为 [P5OriginalWScalarNorm.lean](../../source-only/20261208-f086-w-scalar-norm/src/ImbalancedChen/P5OriginalWScalarNorm.lean)。它直接消费已验收 C8：

```lean
ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W
```

原稿依据为冻结 `coefficient-appendix.tex`：193–216 行保留 marked convolution 的 residual 阶乘与三个 group 阶乘；255–257 行要求先固定 rank/mesh，再令 N 增长；279–281 行要求有限 atoms 有固定总绝对 scalar norm。冻结稿版本为 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，路径 `paper/release-20261106/en/coefficient-appendix.tex`。本轮只处理同一已选 W 行的该有限组合义务。

令

\[
R=\operatorname{rankBound}(\nu,\epsilon),\qquad
\mathcal A_r=\operatorname{outerCells}(r,\rho,\zeta,\ell,\mathrm{mesh}).
\]

每个 atom 的外部 scalar 保持原式

\[
s_{r,J}=\frac{(-1)^r}{M_{\mathrm{res}}(r,J)}
M_1(r,J)M_2(r,J)M_3(r,J),
\]

其中 residual 分母仍是 `List.ofFn (labels r J)` 的标签计数阶乘积，三个分子仍是实际 `groups/groupBlocks/occurrenceLabel` 所定义的 `actualPrimeLabelBlocksFactorial`。新增结论为

\[
\sum_{r\in\operatorname{range}(R+1)}
\sum_{J\in\mathcal A_r}|s_{r,J}|\le C,
\qquad
C:=\sum_{r\in\operatorname{range}(R+1)}
\sum_{J\in\mathcal A_r}(((r+4)!)^3:\mathbb R).
\]

主声明的量词顺序为 `∃ mesh : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N ...`。C 只依赖原固定行的参数、R 和同一 mesh；它不依赖 N、A、prefix endpoints、smooth 参数或 H。两个存在量词均位于这些变量之前。

C8 的全部旧参数、旧条件，以及从 `∀ N` 到原 `Wsum r J` 的完整结论逐字保留。新声明直接返回 C8 的原 one-bounds 与全 rank retained-support 恒等式，再附加上述总 norm 界。Wsum 与 norm 中的 scalar 表达式逐字相同（仅空白不同）；实际 `(-1)^r`、beta 奇偶、smooth 权、residual/group 阶乘、`Squarefree` 和 `retainedRoughTest` 均保持。`range (R+1)` 继续包括 rank 0 和最大 rank，空 group、空 residual 积及原退化端点情形没有被排除。

原 gamma/rho3 的 one-bound 没有被解释为整个 scalar ≤1。证明中只使用 `|(-1)^r/Mres|≤1`，再乘三个原实际阶乘的界。所有旧条件保留，没有新增 caller hRank、Dwell、Trace、hmesh、tuple membership 或解析估计假设。

## 必要证明链与复用

实际 allocator 作用在 `Fin 4 ⊕ Fin r` 的 occurrences 上。原 initial 中有 2 个 occurrences，原 input 长度为 r+2；每个成功分配步骤追加恰好一个原 occurrence。overflow 分支将当前 slot 放入 middle，随后 finish 消费全部未读 suffix。两个私有长度归纳得到最终三组长度总和 r+4，因而每组长度至多 r+4。

| 手写私有声明 | 本轮必要作用 |
| --- | --- |
| `W_finish_occurrence_length` | 真实 finish 的三组总长度保持 |
| `W_complete_occurrence_length` | 对真实 complete/run 直接归纳，包括 overflow；不新增 Outcome-size API |
| `actual_W_group_lengths_le` | 原 initial/input 实例化，得到三组各自长度≤r+4 |
| `groupBlocks_factorial_le` | 原 within-label 阶乘积≤原 word 长度阶乘 |
| `actual_W_scalar_abs_le` | 原 residual 阶乘积≥1，合成实际 scalar 绝对值≤`((r+4)!)^3` |

`groupBlocks_factorial_le` 复用 pinned Mathlib 的 `List.prod_toFinset`、`Finset.sort_nodup`、`Finset.sort_toFinset`、`Nat.prod_factorial_dvd_factorial_sum` 和 `List.sum_toFinset_count_eq_length`。之后仅以两层 `Finset.sum_le_sum` 得到同一 atom 族的总 norm。

这条长度保持链不依赖 capacity、Trace 或 mesh 预算，直接适用于 C8 已提供的同一 mesh。C8 的存在结论未导出 hmesh；本轮没有重构 C8、重做 all-rank 汇总或把缺失的 hmesh 变成调用者假设。也没有证明新的 atom 数量界、开发更紧的 scalar≤1 理论或另建有限族框架。

独立范围审查见 [candidate-scope-review.md](evidence/candidate-scope-review.md)，初始准入见 [scope-admission.md](evidence/scope-admission.md)，供应者复用核对见 [reuse-scalar.md](evidence/reuse-scalar.md)。这些范围记录与编译、kernel、归档验收状态分开保存。

## 本轮实际验收

目标源码共两次编译尝试：第一次暴露命名空间与局部 `simp` 展开问题；修正后的第二版严格编译通过，此后证明源码未变。audit harness 另有两次修正，分别处理 private 名字的实际 `Name` 遍历和发现自动 proof auxiliary 后的实际声明计数；完整记录见 [attempt-history.json](evidence/attempt-history.json)。最终审计与独立 kernel 均通过。第 7 项是 Lean 自动生成的辅助证明声明：

```text
_private.ImbalancedChen.P5OriginalWScalarNorm.0.ImbalancedChen.P5Z.OriginalWScalarNorm.actual_W_group_lengths_le._proof_1_1
```

该项纳入实际审计，不计作额外手写 helper 或新增原稿公式。工具链与 C8 相同：Lean `v4.33.0-rc1` / `62eed1db4d67327ec8120be05f1a1b0847d74561`，Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，goldbach 依赖 `09b97db5764ade1246bfb77206baa1b124760958`。

| 验收项 | 实际结果 |
| --- | --- |
| 新模块严格编译 | PASS，exit 0，6.44028163 秒，日志为空 |
| 全 7 声明 audit / `#print axioms` | PASS，exit 0，6.55288792 秒；仅 `propext`、`Classical.choice`、`Quot.sound` |
| 实际 type/value 依赖边 | 953 条：type 275、value 678；完整边集已保存 |
| 实际 `groups` 常量身份 | PASS，已断言存在 `OriginalWWholeAtomGroups.groups` 的实际 type edge |
| 独立 `leanchecker` | PASS，exit 0，29.060832 秒 |
| named source/object 绑定 | PASS，16 项：新增 1 项、复用 15 项 |
| archive backup / inspect / restore / verify | 全部 exit 0 |
| 恢复后的 audit | PASS，exit 0，5.90519977 秒；输出与初次 audit 字节一致 |
| 恢复后的独立 kernel | PASS，exit 0，20.31639862 秒；日志 SHA 与初次 kernel 相同 |
| 旧模块重编译 | 0 |
| 下载后的 55 项内容二次核对 | PASS；zip、manifest、全部 entry 的 SHA/size 匹配，源码及全部 drivers 与 archive 字节一致 |
| 实际包与证据的持久保存 | PASS；保存后再次核对哈希 |

严格编译任务为 `22cf3347d2874c3badd504a540f646c7`；audit、import resolution 与 kernel 任务为 `4a8510e8388b438f9372d75546cfe65f`；绑定及归档恢复任务为 `e58c9af4ff1545ed82b417ff053ae766`。实际命令、退出码与日志哈希见 [replay-receipts.json](evidence/replay-receipts.json)、[cache-gates.json](evidence/cache-gates.json) 和 [restore-acceptance.json](evidence/restore-acceptance.json)。

目标命令是：

```text
/opt/lean/bin/lean -DwarningAsError=true -o /workspace/c-f086-w-scalar-norm-20261208-v2/lib/ImbalancedChen/P5OriginalWScalarNorm.olean -i /workspace/c-f086-w-scalar-norm-20261208-v2/lib/ImbalancedChen/P5OriginalWScalarNorm.ilean ImbalancedChen/P5OriginalWScalarNorm.lean
/opt/lean/bin/lean -DwarningAsError=true AuditWScalarNorm.lean
/opt/lean/bin/lean --deps ResolveWScalarNormImports.lean
/opt/lean/bin/leanchecker --verbose ImbalancedChen.P5OriginalWScalarNorm
```

这些命令使用回执中的实际 `LEAN_PATH`，在隔离目录的 `src` 运行。原 audit 日志为 828625 字节，SHA256 为 `202d4b991a53b2d893147c71d1f0184dcbbdaa3f94116d718ba1f12e62f4bd47`，保存在实际 archive 的 `round/logs/audit.log`；Git 保存完整边集与回执，不重复提交这份大日志。kernel 日志 SHA256 为 `c9a4b81816cb12aba8ebb66408f79b31f0851b300faf3a441274756da92c49ca`。恢复回放得到相同日志身份。完整实际依赖边见 [direct-dependency-edges.json](evidence/direct-dependency-edges.json)。

16 项绑定是明确列举的供应者子集，不是完整生产传递依赖闭包；详见 [resolved-source-object-manifest.json](evidence/resolved-source-object-manifest.json) 与 [binding-report.json](evidence/binding-report.json)。旧验收仅作有效复用，不记为本轮 fresh replay；本轮局部验收不等于完整生产 root 构建或数学根闭合。

## 源码与实际历史 donor 边界

| 身份 | 哈希或 Git 标识 |
| --- | --- |
| 新 Lean 源码 | `8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434` |
| 新源码 Git blob | `23f9ce269d91f84639cbe6dc3bcf419fe5ea697b`（Git blob ID） |
| 原 C8 源码 | `161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328` |
| 实际历史 `Part3ActualWThreeCapacityRun.lean` | `bf04ebca20b7e8769d0e1765b37ea996df4d464f7f23f92823827f88b7930469` |
| 实际历史 `Part3ActualWResidualCompletion.lean` | `c788dec7025b3d5a3d45a1a9f5ff80af8423ddfa8d1978dcd53bd6d30196eca8` |
| 新 `.olean` | `2d854ed3ce5793c81b51724fcc9140bb0783348883ede63e633180133a06023e` |
| 新 `.ilean` | `5ca867120e719759b4cde43b70ef76dbf16037dd8602f5b6c0ffa2a61c3f6e1a` |
| archive | `a6fd3a81375c254b59248de875b0f9ac6d6d5c829a3ba99447b2f20629ff72ef` |
| manifest | `d1c6205c154921fa30e3f1103685834fb1fa69b5a27d7f6e6b347e87ff2491b7` |

上述 run/finish 历史源码来自实际 donor `/workspace/line-b-w627-20261206/src/ImbalancedChen/`；本轮已获取对应文本，独立复算源码 SHA。它们与最初读取的 working 源码整文件哈希不同，因此没有将 working 字节追认给旧对象。实际 kernel 使用原已验收对象：run 对象 SHA256 为 `87ae294959113e039d9bb855d27915c76d77f1e0e89474fc6f4dfa52746657d7`，completion 对象为 `925975ad0a19b7d86acef9b82d35d11074354dce9e8ef2d422ac24cd07885ddc`。与历史 round-1602/final-receipts 的绑定见本轮 source/object 证据。

独立范围审查进一步逐项确认，本轮长度证明实际展开的 `Bins`、`wp`、`putLeft`、`putMiddle`、`putRight`、`Outcome`、`run`、`finish`、`complete` 共 9 项定义，在历史文本与 working 文本中逐字相同；差异发生于其他旧证明的名字转义与脚本。这项定义比较支持程序行为判断，不能替代完整对象绑定。

## 实际对象归档与恢复

增量包 `f086-w-scalar-norm-20261208.zip` 为 367356 字节，manifest 共 55 项，包含实际新 `.olean`（459856 字节）、`.ilean`（78168 字节）、对应源码与全 7 声明审计、kernel、绑定证据。包已在独立目录 `/workspace/c-f086-w-scalar-norm-restore-20261208.ekbklfed` 恢复，核对实际解析对象，并通过恢复后的 import resolution、audit 与独立 kernel。

该包是增量包，仍需要 C8 和原 donor 对象及锁定环境；不是可独立重建的完整生产传递 DAG。恢复环境软链接的 2125 个既有依赖条目不计作包内对象。archive/manifest 的实际身份见上表；backup、inspect、restore、verify 回执均已保存。

下载后已独立核对 zip、manifest 及全部 55 个 entry 的 SHA/size，源码和所有 drivers 与 archive 字节一致。实际包与证据已持久保存，并在保存后再次核对哈希；保存回执摘要 SHA256 为 `88616f74d8ebc54151ff7eeb0e5d21df5add3291ca9399a2383778811da1bb63`。这些本地与持久保存核对单独记录，不由云端恢复回放自动推出。

GitHub Release 尚未发布，本轮未尝试发布，也没有新的 GitHub 网络探测。此前发布通道的阻塞仅引用[上一轮发布通道记录](evidence/prior-release-channel-check-20261208.json)，不将旧探测写成本轮 fresh 结果。最终归档与发布状态见 [checkpoint.json](checkpoint.json)。

## 终端增量与下一必要原依赖

真实终端消费者仍是 `ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers` 的 `h₁₀₁₁`：对每个 δ>0，充分大偶数 N 上的原 `U10(N)+U11(N,E N)` 联合上界。其实际源 Git blob 仍为 `d5639f38d8c3c55b4fce6138ce5a2a1671e10571`。

| 项目 | 本轮前 → 当前 |
| --- | --- |
| C8 同一 W 行完整 all-rank、retained support 恒等式 | 已验收 → 直接复用，原结论完整保留 |
| 同一实际 atom 族在 N 前固定的 total absolute scalar norm | OPEN → 已严格编译、全 7 声明审计、独立 kernel、对象绑定与恢复回放验收 |
| 原实际 SW/PP/density 与该族解析误差求和 | OPEN → OPEN |
| 原 prefix/policy 完整覆盖及 crossing/order/rough-wall 预算 | OPEN → OPEN |
| 原 h₁₀₁₁、F086 / S1 终端 | OPEN → OPEN；新增闭合均为 0 |
| 新唯一有限数值覆盖 | 0 |

固定总 norm 完成后，原解析链仍须把真实 SW/PP/density 输入实例化到这同一物理系数、同一三个组与原支持条件；每个 atom 的实际误差须使用固定 C 汇总，再连到原 h₁₀₁₁。原覆盖和 wall 预算仍是独立未闭合输入。下一必要工作应先核对已有原供应者与这些真实消费者的对应关系，定位缺失的同系数实例化或原估计；不能用新增调用者解析假设、任意 partition 或不同的 scalar 族代替。

本轮未启动全 policy、新 prefix 全覆盖、S2 精度或新的解析根工程。成本选择限于真实 allocator 的长度保持、既有 factorial/count 供应者的适配及原有限和；没有重新支付 C8/rank/mesh 或旧物理系数证明成本。完整 F086 原解析根的剩余证明成本仍未由本局部结果确定。
