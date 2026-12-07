# 主线 A：F031 cross2048 查询、有限样块与内积分接通

日期：2026-12-07（Asia/Shanghai）。范围：Phase I，b = 3/4。源码基线：`a6e1a80012f030f1ed1ce25378a19438f0acdd60`。

**本轮验收了粗查询供应者、128 个粗积分区间的数值证书，以及真实仿射/倒数内积分消费者。F031 和 F037-S1 仍为 OPEN。** 完整外层 leaf 数值端点尚未验收；本目录不表示已完成标准项目根目录 Lake 构建。

## 为什么做这一项

沿用先前 F031 网格必要性审查选定的 cross2048 路径，在原 16384 点网格上复用已认证的点值，只将原函数积分网格改为 2048。候选积分区间总数从 163840 变为 20480；这是区间数量的比例，不是已测得的全任务加速比。先做有限样块和实际消费者接通，再决定哪些剩余前缀确有必要。

本轮没有重新认证点递推，没有启动 20480 区间全量任务。原完整候选路线保留在历史证据目录，未被粗网格候选替换。

## 源码与真实进展

| 文件 | 本轮内容 | 实际验收 |
| --- | --- | --- |
| `P2OriginalCompactPrimitive2DCoarse2048.lean` | 复用实际 fbar、原函数和尾界；证明固定 2048 网格的 prefix、partial、tail 和 query soundness | 严格编译 + 独立内核回放 |
| `P2OriginalCompactPrimitive2DCoarse2048Pilot.lean` | 用既有 `reader0007/prefix0007` 绑定真实原函数，核算 coarse IDs 0–127 | 严格编译 + 独立内核回放 |
| `P2OriginalCompactPrimitive2DAffineCandidate.lean` | 将既有仿射/倒数内积分证明的查询供应者作必要参数化；原四个公开 API 的类型保留 | 严格编译 + 独立内核回放 |
| `P2OriginalCompactPrimitive2DCoarse2048Affine.lean` | 用已证明的粗查询直接满足查询有效性条件，接到实际 fbar 的内积分 | 严格编译 + 独立内核回放 |

`Coarse2048Acceptance.lean` 在同一最终环境中检查旧计算 API 的定义等式、三个最终入口的公理，以及真实编译声明的类型/证明依赖图。源码 SHA256 必须以 `VALIDATION.json` 和 `ACCEPTANCE.json` 为准。

共享证明中的查询有效性参数在粗网格实例中已经由 `Coarse2048.query_sound` 消去。公开实例不要求调用者另交一个自由的点表或 primitive 有效性假设。原零区间、零斜率、正负斜率、取整、非负截断、倒数换元条件均保留。

## 数值结果与统计口径

`pilot128_primitive` 对原实际 primitive 证明：

```lean
q80 1133246655479355681421 ≤ primitive ((33:ℝ)/16) ∧
primitive ((33:ℝ)/16) ≤ q80 1133248743112553466882
```

| 统计项 | 本轮增量 |
| --- | ---: |
| 粗积分区间证书 | 128，编号 0–127 |
| 原细点表新认证 | 0 |
| 新增物理域覆盖 | 0 |
| 完整外层 leaf 端点 | 0 |
| 原冻结 F 公式新增闭合 | 0 |
| S1 终端公式新增闭合 | 0 |

这 128 个粗区间覆盖 `[2,33/16]`，对应原细网格的 1024 个区间，仍在已覆盖的物理范围内。复用的是原 `Block0000..0007` 的 1024 条数值行与 `PrefixOK 33792` 证明；不能把它们再计为新增点表认证。若以后继续此路线，剩余粗区间是 20352，但本次验收不构成启动全量任务的依据。

## 实际编译与审计

最终四模块任务：`8437f8ed75c44019895d9979aaddea2b`。

| 模块简称 | 严格编译秒 | 独立内核回放秒 |
| --- | ---: | ---: |
| Coarse2048 | 3.725 | 8.112 |
| Coarse2048Pilot | 4.763 | 7.612 |
| AffineCandidate | 3.156 | 5.390 |
| Coarse2048Affine | 2.075 | 5.244 |

严格编译采用 `-DwarningAsError=true`；完整命令、退出码、日志、源码和对象哈希在 `VALIDATION.json`。此时间只描述匹配依赖缓存下的本次四模块检查，不代表整个项目重建耗时。

最终验收任务：`dfc43025216e4c55913f2cfb6f0048c9`；严格编译 3.204 秒，独立内核回放 5.616 秒，均 exit 0。三个最终入口只依赖 `propext`、`Classical.choice`、`Quot.sound`。审计遍历 460 个可达项目声明，未发现项目自定义公理；实际依赖包含原 `primitive_rounded_step`、`tableArray_lookup`、`prefix0007` 和共享内积分 soundness。边界之外的 Lean/Mathlib 声明由固定版本和根公理检查约束，并未宣称遍历整个仓库。

完整 DAG 在对象归档的 `declaration-dag.json.gz` 中，解压后 SHA256：

```text
ee97cb87e349387b3761eacea0fb7cde1ecd3e046d770cb9e1854cf4731d5066
```

三次早期失败（导入路径遮蔽、类型转换定型、加法次序定型）保留在 `FAILED_ATTEMPTS.json`，不计为验收成功。最终通过的源码没有 `sorry`、`admit`、`axiom`、`native_decide` 或 `unsafe` 声明。

## 固定环境与复用

- Lean：`leanprover/lean4:v4.33.0-rc1`，commit `62eed1db4d67327ec8120be05f1a1b0847d74561`。
- Mathlib：`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
- goldbach 依赖：`09b97db5764ade1246bfb77206baa1b124760958`。
- 原源码位置及 Git blob：`BASELINES.json`。
- 原点块源码/对象、查询依赖对象指纹：`NUMERIC_INPUTS.json`。
- 冻结 short lock：`3d34cbc3cd9982c6664e3666f6edf6299f45a458`；稿件 commit：`b09e5791235ea2249ebc100db9d728251b276efa`。

这是证据目录中的已检查候选。还原时，将四个 Lean 文件按其 `ImbalancedChen` 模块路径置入独立 source root，保持匹配的依赖对象；按上述表格顺序编译，再运行 `Coarse2048Acceptance.lean`。Lean 的同名命名空间目录会遮蔽后续搜索路径，因此本次独立输出目录只为不变依赖建立只读复用链接；替换新模块前先移除该输出目录中同名链接，不覆盖旧缓存。精确执行路径和参数均保留在验收回执。

## 实际对象归档和恢复边界

`OBJECTS.tar.gz` 保存四个本轮新对象、对应源码、最终验证回执和完整 DAG。大小 529875 字节；SHA256：

```text
6755c0f9a381c9c2384e2a1c930e1141babdd2af5fed56e61e445ceeb2eb48a5
```

`CHECKPOINT.json` 记录逐文件哈希核验和还原任务 `6e64893ec56a4f409b0b89d6012159d3`。在新的独立目录中解包，复用固定旧依赖后，Pilot 与 CoarseAffine 两个入口再次独立内核回放通过（8.146 秒、5.304 秒）。这是新对象增量还原检查，不是空环境完整重建。

实物小归档随本次 Git 提交保存。**GitHub Release 上传仍为 OPEN**：当前连接未提供 Release asset 上传操作，本地 gh 没有已认证主机；本轮未更改任何凭据。Git 保存不等同于完成 Release 上传门槛。

## F029 与下一项必要工作

F029 的点态接口补丁已在基线提交中。本轮仅核查其必要依赖与缓存：未找到匹配的 Bank/Integral/CornerIntegral 完整验收凭证；P4、P1 查询返回不可用；Slava 的指定 WordAccess 归档不存在。未启动 309 个 Bank 块的批量构建。

已定位历史 SavedSixth Archive 的六分片清单及已有还原脚本：

- commit `c9d4639569f76433521b4a524e349f226b6d9ef9`；
- `docs/p1/20261128/p15-saved-sixth-archive/GITHUB_PARTS.json`；
- 同目录 `reassemble_evidence.py`。

其精确哈希见 `AUDIT.json`。Archive 定位不等于 Bank 或积分闭合；本轮没有下载这套大归档，也没有把 WordAccess 读取等价性当成几何和积分证明。下一已知解析依赖是 `P5OldFifthFiveCoordinateBarycentric`。

**下一项限定工作：**固定既有 LeafPilot 的同一矩形、分片和几何条件，将当前粗查询内积分供应者接入既有外层 leaf 分解，仅补该实例实际需要的前缀数值锚点，并验收完整 leaf 端点。整叶端点通过前，不启动全量 20480 粗区间。F029 仍需原生产数据链的匹配依赖和验收凭证。

本轮未修改冻结公式、B/C/G19、full87 或 all22，未新增 S1 终端闭合声明。
