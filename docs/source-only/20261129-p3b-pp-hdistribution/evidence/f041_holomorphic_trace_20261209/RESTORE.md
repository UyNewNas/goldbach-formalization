# 恢复本轮 canonical H 全族 trace 归一化增量

归档名称：`f041-holomorphic-trace-20261209.zip`。本轮只包含指定的 6 个严格编译模块和 `CACHE_RECOVERY_BINDINGS.json` 中的 26 个历史缓存模块，不复制整个 214 对象旧库，也不打包父缓存或 Mathlib。

## 1. 对象角色与准确计数

| 角色 | 模块数 | 必须归档的真实对象 | 新数学计数 |
| --- | ---: | --- | --- |
| `unchanged_source_restoration` | 4 | 各自本轮严格编译的 `.olean`、`.ilean`，共 8 个 | 0 |
| `new_production` | 1 | `.olean`、`.ilean` | 本轮必要 H 身份祖先 |
| `new_private_acceptance_only` | 1 | `.olean`、`.ilean` | 不另计一个数学节点 |
| `selected_historical_cache` | 26 | 26 个选定的历史 `.olean`，以及各自绑定源码 | 0 |

4 个原字节恢复模块按以下顺序编译：

1. `ImbalancedChen.Part3OriginalPeterssonHighStrip`
2. `ImbalancedChen.Part3OriginalHighStripFourierMass`
3. `ImbalancedChen.Part3OriginalHolomorphicBasisMass`
4. `ImbalancedChen.Part3OriginalHolomorphicWeightSum`

它们的源码必须与当前基线 Git blob 完全相同。当前索引的四源字节总数为 **27,809**；脚本以逐源字节哈希与 blob 为实际门槛，不通过改源恢复来替代这一要求。

新模块为 `ImbalancedChen.Part3ActualHolomorphicTrace` 与私有 `HolomorphicTraceApplicationCheck`。6 个严格编译模块共需 **12 个真实对象**。当前复制记录中 26 个历史模块均只有 `.olean`，所以本轮预期总计 **38 个真实对象、32 份模块源码**。

脚本允许历史 `.ilean` 在它实际存在、已被复制并列入 `historical-cache-records.json` 时一并归档；它不是必需品，不能虚构或通过其他模块的 `.ilean` 补齐。实际数量会单独记录。26 个选定历史 `.olean` 的总大小固定为 **11,673,464 bytes**。

历史对象没有本轮 `compile_record`，并明确标为 `strict_compiled_this_round = false`。它们必须绑定当前源码、历史对象哈希和本轮逐模块独立 leanchecker 回执。四个旧模块的严格恢复与 26 个历史对象的 replay 是验证和恢复成本，均不记作新增数学。

## 2. 数学范围

新生产把同一 canonical H 的原两 cusp printed 行接到原 `regularAtom` / `basisTerm`，保留原 `1/(2*pi)`、Γ 因子、mark 与自然频率次序及共轭位置，并用现成实际全权绝对收敛证明 H weighted-norm summability 与 weighted tsum / `holSpectrum` 身份。负号 H 原子按原 mask 为零。

私有原应用实际消费该 H 供应，再接原 `termwise_trace`。原 Maass summability、连续 cusp 可积性以及原 native geometry trace 等式继续显式保留。完整 H 经典实例、完整 trace、最终统一 `CR`、S03/F041、F043、`hUpper`、S1 和数值覆盖没有因此关闭；原八字段不变。

归档必须保留 `ADMISSION.md`、`ADMISSION_REVIEW.md`、`MATHEMATICAL_REVIEW.md`、`ROOT_CONSUMPTION.json` 和 `TERMINAL_DELTA.json`。`MANUSCRIPT_SOURCE.json` 也为必需文件，保留冻结 TeX 原 CRLF 字节身份与来源记录；脚本不另把整份大 TeX 重复加入本增量。

## 3. 固定环境与父绑定

Lean：`4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`。
Mathlib：`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

本轮源码基线与父接受提交均固定为
`768f10dc36e35f867126a65f79ebd53581226883`。

- 本轮目录：`/workspace/b-f041-holomorphic-trace-20261209-r1`
- 父目录：`/workspace/b-f041-holomorphic-measure-20261209-r1`
- 父 `lean-path.txt` SHA-256：`0e40524b52d929b47dd907cee33cce0f7d5130eb56441dd936ff3746f85f46d0`
- 父增量：`f041-holomorphic-measure-20261209.zip`
- 父增量 SHA-256：`cc29977517b8e97828a7cf4cf1e9d48f8804489c59bb83f73e25ee22fe277f4a`

归档和恢复均核对父 lean-path 的实际文件字节。恢复只使用原父缓存路径的既有顺序，不添加原 214 对象历史库路径，也不把本轮原 `lib` 放进恢复 LEAN_PATH。

## 4. 归档前需要的记录

下列记录由协调者实际生成；脚本不补写成功记录。任何失败或缺项都阻止归档完整 H 求和目标。

| 文件 | 必需内容 |
| --- | --- |
| `setup-record.json` | `baseline_commit`、`base`、`parent`、`parent_lean_path_sha256`，与上述固定值一致。 |
| `compile-records.json` | 恰好 6 条最终成功记录：`module`、`command`、`exit_code=0`、`source_sha256`、`object_sha256` 等。命令含 `-DElab.async=false`、`-DwarningAsError=true`，`-o/-i` 指向本轮真实对象。 |
| `kernel-records.json` | 同 6 个模块的独立 leanchecker 成功记录，含 `module`、`command`、`exit_code=0`、工作区内 `log`。 |
| `CACHE_RECOVERY_BINDINGS.json` | 精确 26 项 selected，`missing=[]`、`nonmatching_count=0`，原源码和对象哈希及大小。脚本钉住其选择身份，不接受扩到整个旧库。 |
| `historical-cache-records.json` | 恰好 26 项复制记录，各含 `module`、`copied_source` 与 `objects=[{file,sha256,size}]`；路径可为本轮工作区内绝对或相对路径，文件必须真实且非 symlink。 |
| `cache-kernel-records.json` | 恰好 26 条本轮 **direct** replay，详见下段。 |
| `current-source-index.json` | 当前基线索引；4 个严格恢复源和 26 个缓存绑定源的 blob 均逐项匹配。 |
| `audit-record.json` | 实际审计命令、日志与 `exit_code=0`。 |
| `src/holomorphic-trace-closure.json` | 完整 type/value 闭包，`unresolved=[]`，公理仅 `propext` / `Classical.choice` / `Quot.sound`。 |
| `ROOT_CONSUMPTION.json` | `all_required_roots_consumed=true`，以及真实消费路径证据。 |
| `REUSE_SOURCE_BINDINGS.json` | 本轮既有供应的源码 / 对象绑定证据。 |

`cache-kernel-records.json` 的每一条必须含：

```json
{
  "module": "ImbalancedChen.<selected module>",
  "source_sha256": "<current bound source sha256>",
  "source_git_blob": "<current Git blob>",
  "object_sha256": "<the selected historical olean sha256>",
  "verification_kind": "direct_leanchecker_replay",
  "command": ["...leanchecker", "ImbalancedChen.<selected module>"],
  "log": "<log file inside this workspace>",
  "exit_code": 0,
  "elapsed_seconds": 0.0
}
```

以上 JSON 是字段形状示例，数值和路径必须来自实测。当前路线不接受只凭新 consumer 覆盖推断的替代 cache replay 模式。列表记录也可以包装在一个 `records` 键内。

选择身份摘要为 `89abcbf6485bc2de002ef62ee3faa50f49d9ee45ca1173ec4ec6ff2ecebe7046`：按 module 排序，仅对每项 `module/source_git_blob/source_sha256/source_bytes/object_sha256/object_bytes` 做规范 JSON 摘要。这样固定 26 项真实身份，同时不把元数据缩进或附加回执字段当作对象改变。

`src/RestoreCheck.lean` 必须实际 import 新生产和私有应用。归档还要求保留审计源码、项目依赖边、全部上述证明与身份记录、README、本文及本轮编译 / 验证 / 消费 / `replay_cache.py` / `prepare_workspace.py` 脚本。

本轮实际复用和诊断材料同样是必需 payload：`H_TRACE_REUSE_REVIEW.md`、`H_TRACE_SOURCE_METADATA.json`、`TRACE_SUM_REUSE_REVIEW.md`、`API_PROBE.txt`、`src/CacheImportCheck.lean`、`src/TraceCastDiagnostic.lean`、`cache-import-record.json`、`cast-diagnostic-record.json`。不依赖不存在的前轮 H_BINDING 报告文件名。工作区日志和候选失败记录随包保存，包括实际存在的 `restore1-records.json` 至 `restore4-records.json`；失败尝试不能混入最终成功清单。

## 5. 归档与独立恢复

在全部实测门槛完成后，协调者运行：

```sh
python3 archive_increment.py /workspace/b-f041-holomorphic-trace-20261209-r1
```

脚本只按固定模块和 26 项复制元数据取文件；不递归收集旧历史库。每份绑定源码、每个严格对象和每个历史对象都先做字节校验，随后写入逐文件 manifest。历史源 / 对象以 canonical `src/<module>.lean`、`lib/<module>.olean` 归档；原历史路径留在 provenance 中，恢复不需要访问这些历史原目录。

脚本生成 zip 后，自动在本轮目录下创建一个此前不存在的解压目录，调用恢复脚本。要单独恢复，可运行：

```sh
python3 restore_increment.py \
  f041-holomorphic-trace-20261209.zip \
  /absolute/path/new-extraction \
  /workspace/b-f041-holomorphic-measure-20261209-r1/lean-path.txt
```

可选第四参数是同一固定版本的 Lean 可执行文件，默认 `/opt/lean/bin/lean`。

恢复校验 zip 完整性和路径安全、全部 payload 哈希、精确角色和模块集合、当前源 blob、严格编译及独立 kernel 回执、26 项历史身份与 direct replay 记录，以及父 lean-path 身份。所有本包对象都必须是解压出的真实文件。

之后仅为未包含的既有 `ImbalancedChen` imports，按已接受父路径原顺序建立别名；已解压的 38 个实际对象优先且保持非 symlink。执行 LEAN_PATH 为新解压 `lib` 加原父路径，导入 `RestoreCheck.lean`。恢复过程中不重新编译任何依赖模块。

只有实际运行成功，才生成成功的 `restore-record.json`、`restore-import.log` 和归档 summary。脚本准备完成、源码 / 对象存在或核心验收通过，都不代替 fresh restore 的真实结果；本说明不预填恢复成功，也不执行 release 上传。
