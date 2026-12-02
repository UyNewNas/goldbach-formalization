# G19 uploaded production receipt archive — 2026-12-02

## 中文审核摘要

**原报告保持 `INCOMPLETE`。本轮完成上传凭证的字节、字段、区间、整数和哈希引用一致性审查，没有运行 Lean、独立内核或当前分支重建；新增证明覆盖与闭合公式数均为 0。**

原附件 `production-full-summary(1).json` 为 4,916,899 字节，SHA-256：
`12f9c1606b9c75315f488c6339358c133562bfafce40fcc15d29d373e2b9f7c9`。
[`production-full-summary.json.gz`](production-full-summary.json.gz) 无损保存附件全部原字节，解压后字节和 SHA 均与附件一致。
归档只提交该 gzip 载荷，不重复提交 4.9 MB 的未压缩 JSON；复现不需要原 `upload/` 路径。

报告包含 **1,459 个模块记录：1,458 PASS，1 个 MEMORY_LIMIT_NORMAL**。
逐条审查表明，全部 1,458 PASS 记录都有 normal/kernel `exit=0`、`timeout=false`、`memory_limit=false`，及相符的预期公理声明集合。
共 5,831 个公理条目：5,741 个为标准三项 `propext, Classical.choice, Quot.sound`，14 个为 `propext, Quot.sound`，50 个仅 `propext`，26 个为空；未见额外公理。
这些是**报告内记载及其一致性**，不是本轮生成的编译或公理审计回执。

### 单元端点与唯一行覆盖

| Cell | 原行数 | 报告内一致验收行数 | 完整 cell endpoint |
|---:|---:|---:|---|
| 0 | 56 | 56 | PASS receipt |
| 1 | 144 | 144 | PASS receipt |
| 2 | 2938 | 2938 | PASS receipt |
| 3 | 427 | 427 | PASS receipt |
| 4 | 2864 | 2864 | PASS receipt |
| 5 | 56 | 56 | PASS receipt |
| 6 | 113 | 113 | PASS receipt |
| 7 | 2799 | 2799 | PASS receipt |
| 8 | 2842 | 2842 | PASS receipt |
| 9 | 3693 | 3693 | PASS receipt |
| 10 | 2017 | 2017 | PASS receipt |
| 11 | 4369 | 4369 | PASS receipt |
| 12 | 6600 | 0 | absent |

1,400 个 `terminal_ranges` 全部与各自 LocalRows 模块名、半开区间、PASS 证据及对应 endpoint 导入相符；12 个完成 cell 的区间恰好覆盖 `[0, rows)`。
**重复范围、重叠计费、缺口均为 0（限这 12 个完成 cell）**。
唯一总缺口是 cell 12 的 `[0,6600)`；报告未记录该 cell 的 LocalRows 或 Endpoint 模块。
唯一覆盖数、`sum(verified_rows)`、`completed_rows_credit` 和完成 cell 的行数之和严格同为 **22,318**；总需求 **28,918**，剩余 **6,600**。

### Cell 12 的确切阻塞

`G19ProdCell12Bank`、`G19ProdCell12Gates` 记载为 PASS。
`G19ProdCell12LiftBank` 记载 `MEMORY_LIMIT_NORMAL`：normal exit `-9`，`memory_limit=true`，`timeout=false`，耗时 `1577.521` 秒，峰值 `16387184 KiB`，该阶段预算 `16000 MiB / 1800 s`。
它没有 kernel、olean 或公理审计记录。normal log 摘要等于空字节串的 SHA-256；原日志正文未附带。
这是报告中的普通编译资源失败，不能据此称数学反例，也不能给该 cell 行覆盖信用。

### 来源、工具链与证据边界

- Lean：`4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`。
- Mathlib：`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。全部模块的工具链字段相符。
- 1,459 个模块各有源 SHA；26 个 witness 文件记有 SHA/大小。附件没有这些 Lean/witness 原始文件。
- 5,684 条报告内模块导入边的 olean SHA 均对应供应模块记录，模块图无环；8 个外部或未列入报告的依赖只有导入摘要。这不是声明 type/value DAG 或完整传递证明闭包审计。
- `fresh_branch_build=false`；986 个 PASS 记录标记 `resumed=true`，其余 472 个 PASS 没有该标记，不能自动解释成当前分支新构建。
- 报告没有项目 Git commit/branch、实际构建命令或原始 normal/kernel 日志正文。工具链 commit 不是项目 commit。

报告逐 cell 的 Q96 元数据精确相加：全 13 cell 分子为 `283388722705335806564439`，完成 12 cell 分子为 `243218667119637169132547`，缺失 cell 12 分子为 `40170055585698637431892`，共同分母 `2^96`。
**这些整数加和不构成新 Lean 总端点证明；报告没有 FullEndpoint 模块记录。**

### 双阶段状态

默认继续 S1：`b=3/4`。G19 作为 `DEFERRED_PHASE_II_CANDIDATE` 保存，是否可从 S1 必要依赖中移出仍须严格预算和真实声明 DAG 审计。
本归档不把暂缓写成 PASS/FAIL，不改原 G19 的 `INCOMPLETE` 或任何历史单模块状态，不停止、删除或修改用户正在运行的任务。

## English audit summary

**This is an archive and internal consistency audit of an uploaded receipt, not a new Lean build or independent kernel replay. The original G19 status remains INCOMPLETE. This archive adds zero newly certified rows and zero closed formulas.**

The report records 1,458 PASS modules and one normal-phase memory-limit failure. All PASS records contain consistent successful normal/kernel phase fields and all 5,831 expected axiom entries; every listed axiom set is a subset of the three standard axioms. The attachment provides metadata and digests, not the underlying source, olean or raw log files.

The 1,400 terminal ranges uniquely cover all 22,318 rows of completed cells 0–11, with no overlap or gap in those cells. The exact integer coverage agrees with `verified_rows`, `completed_rows_credit`, and the completed-cell row totals. Cell 12 contributes no reported accepted rows: its full range `[0,6600)` remains absent, and there is no full G19 endpoint receipt.

Cell 12 Bank and Gates have PASS records. Its LiftBank failed the normal phase with exit −9, the memory-limit flag set, timeout false, 1577.521 seconds and peak RSS 16,387,184 KiB under a 16,000 MiB worker budget. No kernel phase, output olean or axiom audit is recorded for that module. This is reported resource exhaustion, not a mathematical refutation.

All 5,684 internal import hashes match the corresponding recorded olean hashes; the recorded module graph is acyclic. Eight imported dependencies have no separate module receipt in this attachment. The report says `fresh_branch_build=false`, and 986 PASS records are marked resumed. Neither these checks nor the module import graph establish a fresh current-branch build or a declaration-level transitive proof closure.

The active default is S1 at `b=3/4`. G19 remains a preserved S2 deferral candidate pending a proved one-sided budget and actual consumer-DAG audit. No historical proof status or user job is changed by this archive.

## Files and reproduction

- [`AUDIT.json`](AUDIT.json): exact counts, per-cell gaps, endpoint digests, failure record, source identities, toolchain and evidence limits. Large Q96 integers are stored as decimal strings to avoid downstream floating-point rounding.
- [`audit_g19_report.py`](audit_g19_report.py): deterministic local extraction and checks; no compiler, network or Git calls.
- [`archive-manifest.json`](archive-manifest.json) and [`SHA256SUMS`](SHA256SUMS): artifact identities.

From this archive directory, re-run `python audit_g19_report.py`. It reads an optional adjacent `production-full-summary.json` if present; otherwise it decompresses the committed `production-full-summary.json.gz` directly in memory. No original upload directory is required, and no raw JSON copy is created.

An explicit input is also accepted: `python audit_g19_report.py /path/to/receipt.json` or `python audit_g19_report.py /path/to/receipt.json.gz`. The decompressed bytes must match the frozen SHA above. These commands audit the uploaded bytes only; they do not compile Lean or alter proof status.
