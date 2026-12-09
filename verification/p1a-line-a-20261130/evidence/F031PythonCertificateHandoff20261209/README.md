# F031 Python 原证书交接检查点

用户最新已明确授权：**把目前完成的成果上传 GitHub，并记录可继续工作的检查点，优先最快路线。** 本检查点保存已完成成果、验证证据和恢复入口，发布目标为 `UyNewNas/goldbach-formalization` 的 `codex/p1a-line-a-20261130` 分支。

## 从这里恢复

先读 [最终验收记录](VALIDATION.json)、[缓存与恢复记录](CHECKPOINT.json)，再读 [下一步行动](NEXT_ACTION.md)。已完整保存源码、对象增量归档、原始日志、声明依赖图和各阶段记录；[TRANSPORT.json](TRANSPORT.json) 记录导出包及全部 92 个成员的传输哈希。[FILE_MANIFEST.json](FILE_MANIFEST.json) 给出本目录交接文件清单。旧 [SOURCE_STATUS.json](SOURCE_STATUS.json) 已明确包装为历史源码审查快照，其中的 `PENDING` 和旧待办不能代替最终验收状态。

主路线为 **Python 生成 ORIGINAL 冻结证书数据 → 现有通用 Lean 验收 → 原始实际积分**。先复用原始 `Leaf.box_sound`、实际 `fixedRows` 及 `drop 18` 的积分等式；完整大表的 Lean 验证后补。现有 `box_sound` 等通用定理可直接复用；面向 ORIGINAL 批量的统一接入接口尚待下一轮实现。尚未证明的来源、几何、数值与总和性质保留为具名显式有限前提。Python 的布尔结果、JSON 数据及筛选日志不构成 Lean 证明，条件验收不登记为无条件端点。

## 当前接受状态

| 项目 | 状态 |
| --- | --- |
| 原始实际 prefix | 已接受 prefix18，界为 `2725804391339037374 / 2^80` |
| 实际剩余积分 | **11290** 个，仍是原始 `fixedRows.drop 18` |
| 本轮数学模块 | **8 个已接受模块：7 个 Local256 模块 + 1 个原始 block443 几何聚合模块**，作为复用备份保留 |
| 16 单元 pilot | 已连接 `[2,33/16]` 上实际 `fbar` 直接区间积分；复用已有 1024 行点数据 |
| 原始 ref443 | DFS `[260,447)` 的 **187 叶几何聚合已接受**；数值界未解除，未数值闭合 |
| 新增实际数值叶覆盖 | **0**；不因 pilot 或几何聚合减少 11290 余项 |
| 两份 candidates | **均未验收**，不属于上述已接受模块，也不是已闭合数值供应者 |
| 根状态 | F031/F037 **OPEN/OPEN**；F/S1 根闭合 **0/0** |

最终验收任务为 `56d61a1f266648be9674696ee5620f85`。验收 DAG 有 **2131 个节点、11 个验收根、0 个新公理**；复用 **107 个旧对象的精确哈希**，产生 **9 个新对象（含诊断对象）**；恢复检查 **PASS**。这里的 11 个验收根不是 F/S1 主根闭合数，恢复 PASS 的具体范围以 CHECKPOINT 为准。

## 文件与恢复条件

- [TASK_LEDGER.json](TASK_LEDGER.json)：编译、失败尝试、筛选、最终验收和归档任务，以及此前 prefix15–18 的四个提交。
- [ARCHIVE.json](ARCHIVE.json) 与 [cache-bundle/manifest.json](cache-bundle/manifest.json)：9 个新对象及相关源文件的增量归档；清单 SHA256 为 `be7e247ae21257798b538b8a2754d11be4f2fc92672d8f3fddfbe5149c7371ec`。
- [IMPORT_IDENTITY.json](IMPORT_IDENTITY.json)：107 个复用对象的身份。本增量归档不是完整独立环境；已完成的恢复验收借用了这些锁定旧对象，并重新验证哈希及实际导入。
- [FAILED_ATTEMPTS.json](FAILED_ATTEMPTS.json)、`attempts/` 和 `candidates/`：保留失败源码与日志。`Local256Leaf` 在 `0≤innerTotal` 处解析失败；`Local256Block443` 尚未编译。两者均不列入接受清单。
- [BOUNDED_HYBRID_SCREEN.json](BOUNDED_HYBRID_SCREEN.json) 及相关审查：Python 有限试算，仅作为方法选择证据；不构成新的 Lean 数值端点。

可在本目录用现有归档工具检查已保存数据，不需要启动 Lean 编译：

```sh
python3 tools/lean_cache.py inspect --bundle cache-bundle \
  --manifest-sha256 be7e247ae21257798b538b8a2754d11be4f2fc92672d8f3fddfbe5149c7371ec
```

需要恢复备用模块时，使用 `cache-profile.json` 和 `tools/lean_cache.py restore`，按 `IMPORT_IDENTITY.json` 配齐锁定依赖；已执行的恢复流程保存在 `finalize_checkpoint.py`。该脚本记录本轮工作目录，不应在新环境中直接沿用旧绝对路径。当前主线后续工作仍以 NEXT_ACTION 为准，无需先重做这些备用模块。

## 固定边界与后续动作

保留原始 compact 域、核系数 **4**、Q80、两个误差 reserves、S1/S2 划分及稿内/稿外边界，只推进主线 A。原始 `trial2.json`、生成器、树、来源映射及 Lean 源码的精确冻结哈希已列在 [NEXT_ACTION.md](NEXT_ACTION.md)。不得把 Local256 的数字直接当作原始 `boxCharge` 的证书，也不得用 Python 检查结果解除 Lean 前提。

下次先沿上述冻结输入输出 ORIGINAL 批量证书清单，并以同一个有限前提验收接口接到实际积分；现有 187 叶块可作首个结构化输入。大表证明、未验收 candidates 及数值义务分别记账。本轮不执行这些后续工作，也不扩展到 B/C/G19、外部定理或新的缓存搜索。
