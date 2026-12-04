# Lean 编译缓存备份、迁移与验收

这组工具保存实际 `.olean` 和相关文件，支持跨目录、跨兼容 Linux/WSL/云环境恢复。
它不修改数学证明，不增加公式完成数，也不把旧日志或缓存命中当成新证明。

## 工具与边界

| 文件 | 用途 |
| --- | --- |
| `tools/lean_cache.py` | 选择对象、分片备份、检查归档、恢复、验证实际导入和独立内核回放 |
| `tools/lean_cache_imports.lean` | 读取实际编译对象的 import 头；不是证明检查器 |
| `tools/lean_cache_release.py` | 发布/下载 GitHub Release 资产，断点续传完整分片并回读校验 |
| `tools/lean_cache_inventory.py` | 比对 Full87 等旧验收清单，定位缺失对象、哈希冲突和搜索路径遮蔽 |
| `tools/lean-cache.example.json` | 可复制修改的配置模板 |

需要 Python 3.10+、项目固定版本的 Lean、Git。Release 传输另需已授权的 `gh`；工具不读取令牌、不发起登录。
`--kernel` 需要同工具链的 `leanchecker`。Python 部分仅使用标准库。
编译对象头读取器已针对本项目 Lean 4.33.0-rc1 验证；其他 Lean 版本须先运行文末 smoke 测试。
`.olean` 是版本相关格式，头读取 API 不兼容时工具会失败，不会退回正则表达式冒充完整依赖解析。

### 验收层次

| 状态 | 实际验证 | 没有声称什么 |
| --- | --- | --- |
| `ARCHIVE_VERIFIED` | 全部压缩分片、tar 成员及逐文件 SHA-256 | 尚未证明目标环境可导入 |
| `TRANSFER_VERIFIED` | Release 的实际下载字节与本地完全一致 | 尚未执行 Lean |
| `RESTORED` | 兼容性检查、全部文件验证、逐对象安装和目标回读 | 尚未执行新的导入/内核检查 |
| `OBJECTS_VERIFIED` | 目标对象、搜索路径和环境身份一致 | 尚未运行导入测试 |
| `IMPORT_VERIFIED` | 新环境真实执行 `lean --stdin` 导入指定消费者成功 | 尚未独立内核回放 |
| `KERNEL_RECHECKED` | 导入成功，且独立 `leanchecker` 对指定消费者退出 0 | 不代替公理审计或数学依赖闭合 |

历史 receipt 作为普通附件保留原字节，不重写其绝对路径、旧 PASS、源码绑定分类或证明结论。
G19 等旧 runner 如需重绑自己的 receipt，应继续运行其经过验收的专用恢复步骤。

## 1. 写一份明确的缓存配置

普通 Lake 项目可从 `tools/lean-cache.example.json` 开始，将 `Example.Main` 改为真实消费者。
配置中的所有相对物理路径都相对于 `--project`，与配置文件自身的位置无关。

```json
{
  "schema": "lean-cache-config-v1",
  "roots": {
    "project": ".",
    "accepted": "/workspace/accepted-cache",
    "mathlib": "/workspace/mathlib"
  },
  "search_path": [
    "accepted:lib",
    "project:.lake/build/lib/lean",
    "mathlib:.lake/build/lib/lean"
  ],
  "source_roots": [
    "accepted:src",
    "project:.",
    "mathlib:."
  ],
  "modules": ["Example.Main"],
  "include": [],
  "evidence": ["project:verification/accepted-run"],
  "dependency_roots": {"mathlib": "mathlib:."},
  "header_timeout": 300
}
```

这个例子展示路径映射，不代表本仓库完整的包路径。实际使用时，把当前已经验证的 **完整有序 `LEAN_PATH`** 逐项写入 `search_path`，包括需要的 Batteries、Qq、Aesop 等包。可查看现有 runner 的路径文件，或在已配置的 Lake 环境运行 `lake env printenv LEAN_PATH`。

- `roots` 给物理目录起稳定名称。恢复时保留名称并改成新机器路径；归档中没有必须复刻的 `/workspace/...` 目标路径。
- `search_path` 的顺序保留原样。前面的顶层包目录可能遮蔽后面的同名模块，即使前面缺少具体 `.olean`。
- `modules` 是实际导入消费者。工具以 `lean --deps --stdin` 获取真实解析路径，再从 `.olean`、`.olean.private`、`.olean.server` 的编译头递归收集项目与第三方模块依赖，不用源码 import 正则。
- 对每个收集到的模块，现存的 `.olean`、`.olean.private`、`.olean.server`、`.ilean`、`.ir`、`.ir.sig`、`.trace`、`.setup.json` 和部分 hash sidecars 一同保存。
- `source_roots` 用于保存可找到的实际源码。记录仅为 `observed_not_recompiled`，不声称已证明该源码生成了对象。找不到源码时记录 `unavailable`；已有对象仍可归档与导入检查。
- `include` 可补充具体文件或目录，例如 Lake native 动态库、`.lake/build/ir` 中的原生目标、证书数据。不会自动打包整个 `.lake` 或工作区。至少必须有一个实际 `.olean`；只选择日志/清单会失败。
- `evidence` 保存所选验收 JSON、原始 normal/kernel 日志和必要证书。自行选定与缓存相关的附件，不把环境文件、凭据或无关数据加入配置。
- `dependency_roots` 在 Lake 的 git 包位于外部工作树时给出其真实目录。工具始终核对实际 Git HEAD 与 lockfile `rev`；自定义搜索路径不跳过这一检查。默认位置是 `.lake/packages/<name>`。
- `lean` 与 `leanchecker` 可选，指定可执行文件。也可用命令行 `--lean` 覆盖 Lean 路径。

标准库不重复装入每份归档：恢复端必须安装同一工具链。归档绑定编译器实际二进制、完整版本输出、系统/架构及所到达的标准库模块与 sidecars；其余标准库依赖由完整可信工具链安装提供。

归档输入和输出路径内的软链接会被拒绝。已有 overlay 用软链接拼接对象时，可用旧清单比对器找到真实文件，在配置中显式映射真实目录，或先复制已核对的字节到独立收集目录。不要静默跟随目录软链接打包无关文件。

## 2. 创建并检查实际对象归档

在已经通过验收且对象稳定的 checkpoint 执行：

```bash
python3 tools/lean_cache.py backup \
  --project /workspace/my-project \
  --config /workspace/cache-profile.json \
  --lean /path/to/pinned/bin/lean \
  --output /workspace/backups/checkpoint-001 \
  --chunk-mib 256

python3 tools/lean_cache.py inspect \
  --bundle /workspace/backups/checkpoint-001
```

输出目录必须尚不存在。备份会检查空间，在临时目录流式生成 gzip/tar 分片，对实际归档内容再逐文件验证；全部成功后才发布完整目录。
源文件在备份期间变化会导致失败。备份不会删除输入对象。

归档目录：

```text
manifest.json
SHA256SUMS
objects.tar.gz.part00000
objects.tar.gz.part00001
...
```

manifest 包含实际对象大小和 SHA-256、模块导入图、可用源码、验收附件、工具链/Lake 配置/依赖 pins、来源各 root commit、有序搜索路径和每个分片的校验值。
来源 commit 是溯源信息；允许目标 checkout 因无关文档提交而改变，只要必要文件、配置、依赖和对象身份通过核验。不会仅凭 HEAD 相同宣布兼容。

分片最大 1 GiB，默认 256 MiB。生产数据无需先拼接成一个大 tar，内存使用不随整个归档大小增长；编译头读取仍受单个 Lean 对象大小影响。
`--include` 的 native 文件不会自动改变 Lean 的插件/动态库启动选项；需要这类配置的项目还应执行自身真实 consumer build。

## 3. 发布到 GitHub Release

将 `EXACT_40_HEX_COMMIT` 替换为本次已核对的完整来源 commit：

```bash
python3 tools/lean_cache_release.py publish \
  --bundle /workspace/backups/checkpoint-001 \
  --repo UyNewNas/goldbach-formalization \
  --tag lean-cache-checkpoint-001 \
  --target EXACT_40_HEX_COMMIT
```

新 Release 需要完整 commit。可加 `--draft` 保留为草稿；已有 Release 可省略 `--target`。
一个 Release tag 对应一份 bundle，因为资产使用固定文件名。

传输器只上传 manifest、SHA256SUMS 和 manifest 白名单内的分片：

1. 先核对全部本地资产。
2. 已有同名资产先实际下载并核对；相同内容跳过上传，不同内容拒绝。
3. 分片先上传，元数据后上传。中断后对同一 bundle/tag 重跑可继续。
4. 完成后逐项从远端下载回读 SHA-256，不只相信 GitHub 资产名或 digest 字段。

不会 `--clobber`、删除或替换既有 Release 资产。未登录、权限失败和网络失败会报错，不会被当成“Release 不存在”。
发布日志里的 `TRANSFER_VERIFIED` 不代表已经完成异地导入；做完下节才能报告经过恢复演练。

## 4. 下载、映射到新环境并恢复

下载时建议固定来自可信验收记录的 manifest SHA-256：

```bash
python3 tools/lean_cache_release.py fetch \
  --repo UyNewNas/goldbach-formalization \
  --tag lean-cache-checkpoint-001 \
  --output /workspace/downloads/checkpoint-001 \
  --manifest-sha256 EXPECTED_MANIFEST_SHA256
```

已下载且哈希相同的完整分片会复用，缺失/损坏分片下载至临时文件，校验后再替换。
不同 manifest 不得混进已有下载目录；无关文件保持原样。
这里是按分片续传，不是单个分片内部的 HTTP Range 续传。

在目标端准备匹配的 `lean-toolchain`、`lakefile.*`、`lake-manifest.json`，以及固定版本的依赖 checkout 和 Lean。将配置里的物理 root 改为新路径；root 名称和 `search_path` 顺序保持不变。

```bash
python3 tools/lean_cache.py restore \
  --project /workspace/new-project \
  --config /workspace/new-cache-profile.json \
  --lean /path/to/pinned/bin/lean \
  --bundle /workspace/downloads/checkpoint-001 \
  --manifest-sha256 EXPECTED_MANIFEST_SHA256

python3 tools/lean_cache.py verify \
  --project /workspace/new-project \
  --config /workspace/new-cache-profile.json \
  --lean /path/to/pinned/bin/lean \
  --bundle /workspace/downloads/checkpoint-001 \
  --import-check --kernel --timeout 1800 \
  --report /workspace/new-checkpoint-verification.json
```

`--report` 只能写尚不存在的新文件；不能覆盖 manifest、对象、配置或旧验收记录。

恢复先核对工具链/系统架构、Lake 文件、每个 git dependency 的实际 revision、有序搜索路径、标准库对象和所有归档分片。
如果目标已有不同字节，默认失败，没有覆盖开关。已有相同文件可以复用；缺失源码/附件可按归档原字节补齐，但现有不同源码绝不被替换。

恢复空间预检包括隔离 staging 与目标新增文件的保守预算，低空间立即失败，不自动删除缓存。全部 tar 成员先在隔离目录验证，再逐对象原子发布；拒绝路径穿越、链接、重复成员、额外成员、大小/哈希不符及已有冲突。
**原子性针对单个文件，不是整个批次自动回滚。** 安装中断时已核验且安装成功的文件保留；重跑会复用它们。全部文件已经匹配时只流式验包，不再分配整份 staging。

跨 OS/架构或不同 Lean/Lake 配置会拒绝恢复。Linux 与 WSL 的复用也以这些实际身份一致为条件。
缓存能被直接导入，不保证 Lake 会跳过每一个构建步骤；完整 Lake trace、native 编译环境和插件参数应按项目实际需要补充归档并验证。

## 5. Full87：先查缺口，再备份实际找到的对象

兼容格式：

- `validation-full.json[.gz]` 中的 `module_objects`（数组或按 module 建索引的对象）。
- `reachable_sources.tsv` 中的 `module / olean_sha256 / bytes / resolved_object`。

```bash
python3 tools/lean_cache_inventory.py \
  --manifest /workspace/evidence/validation-full.json.gz \
  --search-root /workspace/overlay/lib \
  --search-root /workspace/project/.lake/build/lib/lean \
  --output /workspace/full87-object-diff.json
```

候选只按模块的准确相对路径查找，不递归扫描整个磁盘，按字节数和 SHA-256 判定身份。
只读比对器可解析候选软链接并报告真实路径；备份器则要求显式映射真实对象根。

计数互斥：`expected_count = matched_count + shadowed_count + missing_count`。

- `matched_count`：模拟的首解析位置字节正确。
- `shadowed_count`：首位置错误/缺失，但后根存在匹配件；必须修正搜索路径或隔离 overlay 后再验证真实导入。
- `missing_count`：所有候选根均无匹配件。
- `recoverable_count`：前两类之和。另列缺失字节和遮蔽字节，保留原 source status。

可用 `--root-declaration EXACT_DECLARATION` 筛选旧声明审计子集。输出明确标为 `declaration_dependency_subset_not_import_closure`：声明闭包不能替代加载整个模块所需的模块导入闭包。
比对器始终报告 `lean_import_check=NOT_RUN` 和 `kernel_replay=NOT_RUN`。真正的模块闭包由新备份器读取编译头，恢复后的导入/内核步骤另行执行。

### 已核对的历史输入

- [Full87 固定来源清单目录](https://github.com/UyNewNas/goldbach-formalization/tree/ffa1886656a1bd9f47dde64fdddccabf60fbe898/verification/p1a-line-a-20261130/evidence/S1UpperBudgetAndRetainedEighth20261202)：470 项，期待对象总大小 2,958,888,992 字节。`validation-full.json.gz` 为 120,690 字节，SHA-256 为 `974c3c9ebf6fb227379aa0baf6a39351fd70ba91ab66ce23b1f9a3fa736666e4`。本工具已用真实小清单验证 schema；这不是 470 个对象已经恢复的证据。
- [G19 原归档](https://github.com/UyNewNas/goldbach-formalization/releases/tag/g19-checkpoint-20261203)：保留现有分片和 `g19_restore_checkpoint.py`。旧 `tar.zst` 包不属于 `lean-cache-v1` 格式；先按原恢复流程使用它，再从恢复好的真实对象生成新格式 checkpoint。没有重打包或覆盖旧 Release。
- G19 bootstrap 源 commit 与 Release commit 并不完全相同，因此新格式保存实际逐文件身份，来源 HEAD 只作溯源信息。

## 6. 开发与验收

离线回归：

```bash
python3 -m unittest discover -s tests -p 'test_lean_cache*.py' -v
```

真实编译器演练（目录必须尚不存在）：

```bash
python3 tests/lean_cache_smoke.py \
  --lean /path/to/pinned/bin/lean \
  --work-dir /workspace/lean-cache-smoke
```

演练构建小型真实模块链，备份多个分片，在全新目录恢复，验证对象身份、真实导入和独立 `leanchecker`，再验证幂等恢复。它不编译 Full87/G19 或推进任何数学公式。
离线测试中模拟的编译器/gh 结果不计作真实 Lean 或真实 Release 验收；实际执行情况见 `verification/lean-cache/VALIDATION.md`。

官方格式与命令依据：

- [Lean Source Files and Modules](https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/)
- [Lean Environment API](https://lean-lang.org/doc/api/Lean/Environment.html)
- [Lake 构建配置](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)

SHA-256 提供内容一致性检查，不是来源签名。只使用可信仓库/Release，并固定独立保存的 manifest 哈希。归档可以含可执行的 Lean/native 代码，恢复并验证它与运行其他项目缓存具有相同的信任前提。
