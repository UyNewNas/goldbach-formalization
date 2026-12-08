# 主线 A / F031：原 ID11 的 D9/D7 分段数值消费与前十二项

日期：2026-12-08（Asia/Shanghai）。轮前已接受提交为
`3addfa521b5bcd1ea6a1c0df74f93a87f0a86da3`，分支
`codex/p1a-line-a-20261130`。本轮范围仅固定 DFS 第十二项的原 source ID11。
上一轮在这一叶遇到整盒 D95 门失败，本轮先审查同一叶的现成供应者和严格预算，
再准入原 zcore 两段的 D9/D7 实例。具体编译、内核、DAG、对象与恢复状态只以第4节的实际回执为准。

活动阶段仍为 **S1 `b=3/4` / A-F031→F037**。本轮目标是从原实际余项中消去一个原叶，
不改变1106公式、原核、域、排序、cube、截点、真实系数、两份独立误差或 S2 `b=0.74816865`。
F031/F037 继续 **OPEN**，原 F / S1 新闭合仍为 **0 / 0**。

## 1. 同一原叶、必要数值根与实际消费者

数值模块为
[P2OriginalCompactPrimitive2DRow11D7D9.lean](P2OriginalCompactPrimitive2DRow11D7D9.lean)，
其具体目标是：

```lean
def row11 : Rect :=
  ⟨2291/51200, 721/12800, 2291/51200, 721/12800, 1/100, 721/12800⟩

originalRow11_numeric :
  (∫ t in leafRegion row11, compactKernel t) ≤ q80 1688316206400537826
```

这里 `q80 n = n / 2^80`。所选叶界约为 `1.3965424337936008e-6`。
该数值是两个必要的固定端点实例、原分段积分比较和有限取整的结果；
不是外部数值回调、抽象 gap 假设、旧候选收费的重新命名，也不是新点表。

原整叶精确沿 **已经存在的** `zcore row11 = 2291/51200` 分为
`slab row11 (1/100) (2291/51200)` 与
`slab row11 (2291/51200) (721/12800)`。
`leafRegion` 的定义只取 XY，因此不能以两个带不同 z 字段的 `leafRegion` 冒充这两个子积分。
实现使用旧 `leaf_eq_slab` 与旧 `slab_split` 精确连接两份 `slab` 积分，保持原 `compactRegion`。

几何与完整消费者模块
[P4AOriginalCompactPrefix12Split.lean](P4AOriginalCompactPrefix12Split.lean)
只把旧 `fixedRows.drop 11` 分解成这一原 ID11 加原 `drop 12`。完整根为
`ImbalancedChen.P4AOriginalCompactPrefix12Split.originalCompactThird_le_prefix12_add_fixed_dfs_drop12`：

```lean
originalCompactThirdCorrection ≤ q80 2113029245830290858 +
  ((fixedRows.drop 12).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

其中
`424713039429753032 + 1688316206400537826 = 2113029245830290858`。
独立精确等式
`originalCompactThird_eq_prefix12_add_fixed_dfs_drop12`
仍以原 `originalCompactThirdCorrection` 为左侧，右侧为五份实际积分贡献加全部原余积分。
`prefix12Integral_eq_fixed_dfs_take12` 将这五份贡献与原固定 DFS 前十二项精确相等地连接，
不是只证明一个新定义的前缀小量。

前十二项的原 source IDs 次序为：

```text
0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11
```

贡献为两组已有合并证书，加原 row6、row10 和本轮 row11 三份单叶证书。
第4节验收已完成，唯一新增数值覆盖是 **[11]**；原前十一项不重计，新增几何覆盖为 **0**。
余项从 **11297** 项变为 **11296** 项实际积分，下一原 source ID 是 **17**，不是12。
两个 gap 端点实例不计为两个叶，也不构成新增分区。

## 2. 冻结来源与原几何边界

原稿锚点继续是
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
`paper/release-20261106/en/numerical-appendix.tex`，blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
公式锁继续是 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的
`docs/FORMULA_LOCK_1106.md`。本轮没有修改或改名原公式。

固定原 trial2 来自提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3` 的
`F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz`。
本轮直接核对冻结归档内部字节，并确认原 trial2 全部11308行与已有解码缓存相同；
这项来源比对不构成重新筛算全部叶。

| 冻结材料 | SHA256 |
|---|---|
| 原候选归档，387475 B | `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989` |
| 归档内 trial2，885631 B | `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf` |
| 原闭合分区树 | `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31` |
| 原 `certify_compact_2d.py`，9444 B | `fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c` |

原 ID11 字面行是：

```text
[36034314240, 45361397760, 36034314240, 45361397760,
 "44936068489380759", 3]
```

坐标共同分母为 **805306368000**；第五项是未验收的原候选 Q80 收费，
末项3是原 inner-piece 数，不能作外层系数或证书数。
原树路径为 `11306→11049→229→10→9→8→7→-12`。
raw 记录的 y 上界仍是 `159383552000/DEN = rho`，
字面行的 y 上界是 `45361397760/DEN = 721/12800`。
它们不是同一个字面 `Bounds`；旧 `region_normalize` 在原 `y≤x` 排序下将 raw 的 rho 上界裁至 x1，
由 `row11_raw_bounds_region` 证明所代表实际区域相等。
`toRect` 的占位 z 字段也不需要与完整 `row11` 字面相等，因为该桥接只识别 XY，实际 z 条件仍在原区域中。

原 producer 的 `pieces()` 给两个 hull 段，`box()` 又在既有 zcore 拆开第一段，故 trial2 实际记录三个 inner pieces：

| 原 z 段 | 原 producer 选用 plane | 原参数最小值 |
|---|---|---:|
| `[1/100, 2291/51200]`，core | `(153/256, 0, 0, -3/8)` | `173455/18328` |
| `[2291/51200, 193/3584]`，fringe | `(153/256, 0, 0, -3/8)` | `294573/38600` |
| `[193/3584, 721/12800]`，fringe | `(1/2, 1/2, 1/2, 1/2)` | `10637/1442` |

所选证明保持原 zcore，只把后两段用同一旧 `basePlane` 给出较粗但充分的比较。
它不假设原末段选用的 plane 与 basePlane 相等。两个实际盒上各自证明
`check ... basePlane .base = true`：其 plane 上界分别为 `3801/6400` 和 `237927/409600`，
均不超过 `299/500`，共同 `x1=721/12800≤25/128`，其余 base 条件也逐项保留。

由于 `zmax=721/12800 > y0=2291/51200`，完整长方盒不是原实际区域。
积分左侧继续使用原 `C∩box` 形式的 slab，保留 `z≤y≤x`、cube 与截点。
所选 slab 的 x/y 区间相同，旧 `diagonal_half_proxy_sound` 在已核前提下提供对角半盒比较，
所以外层系数为 **2**。它没有授权删除排序或把原叶换成整个盒。

完整来源和 raw/literal 对应关系见
[ROW11_SOURCE_IDENTITY.json](ROW11_SOURCE_IDENTITY.json) 与
[ROW11_GEOMETRY_SOURCE_IDENTITY.json](ROW11_GEOMETRY_SOURCE_IDENTITY.json)。

## 3. 已付供应者与本轮必要有限实例

轮前验收的82个导入对象共 **85239376 B** 已定点匹配，三个目标 gap 源和旧 OpenPrivate 工具对象也已核对，
记录为 [SUPPLIER_CURRENT_BINDING.json](SUPPLIER_CURRENT_BINDING.json)，任务
`347ad97fb95f4fc5a554d791b6adb156`。
这些核对证明本轮复用的对象身份；本轮没有重编这些82个旧对象。

现成实际 `all_cells` 已给所有所需 dyadic cell 的多项式与误差证明，本轮只用其 cell13 与 cell17 的右端：

| 所需实际 normalized gap | 旧 cell | 原53系数总和 | 原误差 | scaled 上界 | 本轮 Q80 上界分子 |
|---|---:|---:|---:|---:|---:|
| s=7，`actual_d7_le` | 13 | 23755025269884529113 | 274610945631 | 23755025544495474744 | 3393575077785067821 |
| s=9，`actual_d9_le` | 17 | 39073320327008704 | 4397801683551 | 39077718128692255 | 4341968680965807 |

有限归一化的整数余量分别为
`7*3393575077785067821−23755025544495474744=3`、
`9*4341968680965807−39077718128692255=8`。
它们是向上取整余量，不是另增误差。
两个 `actual_d*_le` 是本轮必要的新具体消费者：旧 cell、53个系数、误差与递推已付，
本轮没有生成新点表、改变原 gap、重证 all_cells 或建立新的递推对象。

关键来源身份为：

| 已付供应者 | 源 SHA256 | 对象 SHA256 |
|---|---|---|
| `Part4ActualThirdTailBound` | `bb7943ebff001e46ca5a61402d6fd3c5c28ca18100520b10446ce053f6140802` | `9bf6dae68ea4a55a95a7cba6b7b5609436c4a8f3d84f431f87a0ca6df47caa7a` |
| `Row10D95.row10LogWidth_values` 所在模块 | `12db4e1d7170437680bf6984451d3780cbdf50adfe1080aea9d65cb82fe64be6` | `2b790ecafeab2ecc28729b635333c9ed8a49083fbb303ab57ab677be763179d2` |
| 原 `Leaf.slab_split` 所在模块 | 见实际来源身份文件 | `a82bbbc8aab9f7eda96d61d459e72f28828f02e2cb81be983387b842f37e491e` |

源码通过已安装的 `Batteries.Tactic.OpenPrivate` 只在本模块局部访问旧
`all_cells`、`eval_one`、`slab_split`；没有公开导出旧私有别名，没有迁移 module 系统，
也没有为此重编父模块。OpenPrivate 旧工具对象 SHA 为
`3d1255588048305e6d7e97e3578d0a8c3a4a9e679a4dc54d06077090ca267b21`。
共享积分 helper 限于固定 row11 的 XY，只为这两个必要 slab 复用证明步骤；
未新增公共任意 Rect 框架。

basePlane 给出 `A0=97/200`、`C0=-11/8`。core 的参数门
`173455/18328≥9`，fringe 的参数门 `41733/5768≥7`。
实际 gap 反单调性、原 cap 比较、对角半盒和盒质量定理将两个具体端点用于对应原 slab。
全叶门 `41733/5768<19/2`，因此既有 D95/D10 不能直接提供这一整叶的常数界。

x/y 同时复用已接受的
`ImbalancedChen.P2OriginalCompactPrimitive2DRow10D95.row10LogWidth_values`：

```text
logWidth lower = 278282411915919395524616
logWidth upper = 278282411915919395524683
```

两轴区间都是 `[2291/51200,721/12800]`，没有新增 log 证明或数值算法。
两个内层倒数宽度及取整为：

| slab | 倒数宽度 | gap Q80 分子 | 向上取整后的 inner 分子 |
|---|---|---:|---:|
| core | `177900/2291` | 4341968680965807 | 337161164707034948 |
| fringe | `7590400/1651811` | 3393575077785067821 | 15594152279177084297 |

先加两份已经向上取整的 inner：

```text
337161164707034948 + 15594152279177084297 = 15931313443884119245
```

再只做一次外层取整：

```text
ceil(2 * 278282411915919395524683^2 * 15931313443884119245 / 2^160)
= 1688316206400537826.
```

这没有把原分段的两次 inner ceil 换成一次，也没有在外层重复收费。
新具体根经两个实际 slab、原 `slab_split` 和旧 `outer_rounding_sound` 形成整叶界；
其真实依赖必须从新 `originalRow11_numeric` 根本身核对，不能仅从旧 prefix 间接看到供应者。

## 4. 实际验收、对象归档与恢复

**本轮已完成 strict、独立内核、真实声明依赖、源码/对象绑定，以及增量归档恢复验收。**
实际成功状态见 [VALIDATION.json](VALIDATION.json)，恢复状态见 [CHECKPOINT.json](CHECKPOINT.json)。

### 4.1 编译和失败尝试

成功任务为 `28233b85166746b8ad5162c478d1b55e`，其六个阶段全部 exit0：

| 模块 | strict 秒 | 独立 kernel 秒 | 普通 `.olean` 字节 |
|---|---:|---:|---:|
| `P2OriginalCompactPrimitive2DRow11D7D9` | 5.355 | 11.778 | 757600 |
| `P4AOriginalCompactPrefix12Split` | 2.308 | 6.950 | 164968 |
| `Prefix12Acceptance` | 2.556 | 6.921 | 3472 |

六阶段累计 **35.868秒**；包含被拒的首轮 strict 后，编译/内核阶段累计 **53.253秒**。
这些是阶段耗时之和，不包含排队、准备、接口探测、报告和恢复成本；不能据此外推剩余全部叶的总成本。
本轮成功阶段最大 RSS 为 **4677992 KiB**。strict 保持 `-DwarningAsError=true`、
`-DmaxRecDepth=20000`、`-DmaxHeartbeats=4000000`，独立检查使用 `/opt/lean/bin/leanchecker -v`。
Lean 版本为 `4.33.0-rc1` / `62eed1db4d67327ec8120be05f1a1b0847d74561`；
mathlib 固定于 `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，
goldbach 固定于 `09b97db5764ade1246bfb77206baa1b124760958`。

首轮任务 `0f0fdf5bf56247ed83dc2511fd1d737f` 的数值 strict 在17.385秒后因两处 lint 拒绝：
`field_simp` 后多余的 `ring`，以及最后求和处不必要的 `<;>`。
该次对象字节为0，成功阶段和新增接受覆盖均为0。
修补仅删除前一处冗余 tactic，并把后一处改为顺序 `ring`；声明类型、参数、域、常数、imports 与证明范围不变，
没有关闭 linter。原源码、原来源身份和完整失败日志保留在
[attempts/attempt1](attempts/attempt1)，实际失败阶段另见
[ROW11_PREFIX12_ACCEPTANCE_1_VALIDATION.json](ROW11_PREFIX12_ACCEPTANCE_1_VALIDATION.json)。
成功六阶段原始回执为
[ROW11_PREFIX12_ACCEPTANCE_2_VALIDATION.json](ROW11_PREFIX12_ACCEPTANCE_2_VALIDATION.json)。

准备环境时另有一次元数据传输错误：setup 已成功核82个旧对象并建立工作目录，
外层随后把一个 `Path` 当作源码文本写入，任务 `26ee16c299bd4feeabd383028cc21bc7` exit1。
修复任务 `9f25fffde3634e91aaab2b0f9994adbe` exit0，在同一目录补写原始 setup 文本和两份记录，
未重建环境或旧对象。该过程完整保存在 [SETUP_TRANSPORT.json](SETUP_TRANSPORT.json)，不算作 Lean 成功编译。

### 4.2 实际依赖、公理及源码对象身份

后处理任务 `2de97cc49b68410f92e1d7a610018691` exit0。
六个独立根覆盖新数值界、raw 区域归一化、固定 DFS 单叶、前十二项等式、完整原积分等式和完整原积分上界。
真实 type/value DAG 共 **1423个项目声明**，新数值根可达 **602个项目声明**，最终上界根可达 **1409个**。
24项新数值必需供应者全部直接从 `originalRow11_numeric` 可达；
raw 区域根的2项依赖、两个实际端点根各8项依赖也分别通过。
项目自定义公理 **0**；禁用入口 **0**；所有检查的根仅依赖标准
`propext`、`Classical.choice`、`Quot.sound`。
证据见 [DAG_SUMMARY.json](DAG_SUMMARY.json)、[AXIOMS.json](AXIOMS.json) 和
[declaration-dag.json.gz](declaration-dag.json.gz)。

独立审查记录 [SCOPE_AUDIT.json](SCOPE_AUDIT.json) 保留原 source-only pending 状态：
32项精确有限检查与9项源码数学审查全部通过，8份输入身份全匹配。
绑定任务 `ca181a65aafa454cb159949a62db2ee4` exit0，将该审查实际绑定至编译、内核、DAG、导入和源码/对象证据；
[SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json) 另核审查方要求的10项新叶直接供应者，含原 `leaf_eq_slab`。
该绑定文件 SHA256 为 `e5fbae210de3c56ea8aae9b54a00a38759ec9ac05c94093163d1d72ce97cca65`。
PRECHECK、筛查、来源与独立审查文件中的运行前时态保留为历史；实际接受状态由 VALIDATION、绑定报告和 CHECKPOINT 给出。

| 模块 | 最终源 SHA256 | 普通对象 SHA256 |
|---|---|---|
| `P2OriginalCompactPrimitive2DRow11D7D9` | `181d31272a094ac6a9083d1fdd9166159fcdb0cb8940aec719e9223714b56987` | `945fc2b7fcc39147fc6426dbabe4316983d81534f38795e5ea1457fa4f344e7e` |
| `P4AOriginalCompactPrefix12Split` | `f5e01fae5be8e71fe7e8d79111587ed5f32035b2cd67807e9d44631390a7aeca` | `4694c3284c3f3e89fc3812d82c9cb292052ba32c41dafc8eefe817669be36343` |
| `Prefix12Acceptance` | `7d598c5a004f6077f5855c783340a5e41dcf561c6aa7a099dc0fefac4c882211` | `840324329af4060a9e793aa01f1d163395ef2b303eb3b5e96912602282810d7e` |

实际导入共 **84个项目对象，86161944 B**；其中82个旧对象 SHA256 全部与轮前 pin 匹配，0个不一致，旧供应者重编 **0**。
两个新项目模块加一个诊断模块产生三个普通对象；诊断模块本身不作为其自身导入计数。
已有 OpenPrivate 的7个源码/对象/辅助文件恢复前后逐件核验，未重建，未公开导出旧私有别名。

### 4.3 增量归档、恢复和传输

使用既有 `lean_cache.py`，工具提交
`aa43d92eeedb77234f4ab1a4be7aad9dab27341e`；归档/恢复任务
`1655978954614a0d9999baa33ab067b5` exit0。
归档选定 **57个文件，未压缩1618334 B**，包含三个实际新对象、源码、失败尝试及证据；
三份 bundle 资产共 **682447 B**。

| 资产 | 字节 | SHA256 |
|---|---:|---|
| `SHA256SUMS` | 171 | `16440919cce8ec53826028445c215d4a0c3e2efbf2c3d9c29934399f7d22f713` |
| `manifest.json` | 17186 | `b07acd96157e7c274eb63b6fb3cdbced277620ca85920370728969046fa3e4be` |
| `objects.tar.gz.part00000` | 665090 | `522e18fdfa20109b9d3a07e7f1b42913a7ceef9e41d7b061aa05d1dd5a70a5b2` |

恢复到全新目录 `/workspace/f031-prefix12-restore-20261208._7deoep9` 后，
三个新源码/对象是普通文件且字节和哈希与编译结果一致；实际导入、三个独立 kernel 重放全部 exit0。
restore / 实际 import / 三个 kernel 阶段分别为
`0.343 / 1.978 / 7.230 / 7.063 / 7.182` 秒。
84个实际导入对象身份全匹配，82个旧项目对象与7个工具文件仍由固定原环境提供。
因此这是**已验证的增量恢复**，`standalone_complete_environment=false`，不声称包含完整独立环境。
恢复回执与 [ARCHIVE.json](ARCHIVE.json)、[RESTORE_RAW.json](RESTORE_RAW.json) 一同保存。

导出任务 `ccc2925fa03548099b39001fa3c347b0` 成功。
63个导出成员通过15页二进制传输回收；总长971236 B，SHA256
`23c3e6630122abdadb77c2a2d17d3e7d2a1ecf8d35678eea400bfc926dd7380a`。
所有成员长度/哈希及三份 Lean 源、审查、成本记录均逐字节一致，见
[TRANSPORT_VERIFICATION.json](TRANSPORT_VERIFICATION.json) 和 [EXPORT_INDEX.json](EXPORT_INDEX.json)。
本地既有缓存工具另给出 [LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json) 的 `ARCHIVE_VERIFIED`：
这一步只核字节，明确 `lean_verified=false`、`kernel_verified=false`；数学验证由前述真实远程回执支持。

本轮沿既有 A 分支保存实际 bundle 与证据；`github_release_uploaded=false`，没有声称完成 Release 上传。
唯一新增原叶数值覆盖为 ID11；两份 gap adapter 只服务该叶，原 F / S1 新闭合仍为0/0。

## 5. 三条本叶路线与条件预算

本轮只比较同一个原 ID11 的三条具体路线，没有扫描后续叶或另造原节点：

| 路线 | 外层 Q80 分子 | 条件剩余裕量 | 未付工作与准入决定 |
|---|---:|---:|---|
| D7 常数整叶 | 29578701009240792321 | 约 `−1.98337772433e-5` | 超过严格预算，拒绝 |
| D7 加现成 quadratic 衰减，原整叶 | 5251142481529572007 | 约 `2.89507521573e-7` | 严格充分；仍需一个 D7 实例与具体常数 z 权重积分桥，本轮不选 |
| 原 zcore 两段 D9/D7 | 1688316206400537826 | 约 `3.23660834225e-6` | **选择**；两个旧 cell 实例、旧 slab/半盒/盒质量与一次 outerceil |

quadratic 路线的点态供应者
`ImbalancedChen.actualSieveGap_normalized_le_quadratic_tail` 已接受，
具体可用 `old≥7*z1/z` 推出 gap 的二次上界，消去原 z^-2 权重。
其常数 z 质量是 `7590400/519841`，inner ceil 为 `49550905508453120837`。
主控实际核对了 `integral_box_tensor`、`box_fubini_z`、`xy_mean_mass` 的已编译类型，
记录于 [SUPPLIER_INTERFACE_PROBE.json](SUPPLIER_INTERFACE_PROBE.json)。
该路不是因没有供应者或正裕量较小而失败；选择 D9/D7 是因为旧 slab/盒质量接口与已验收证明同型，
免去另一种 z 权重的积分适配，并保留更多后续原条件预算。

同一 quadratic 路线的未选锐化变体使用质量 `185964800/15733341`，
外层分子 `4250788144053443508`，条件裕量约 `1.11698123522e-6`；
它另需一个具体仿射逆平方积分恒等式。它不是第四条独立路线，本轮没有实现或扩大到它。
任何未选路线的完整编译、对象、恢复与重验证耗时仍未知，不能只按端点数或更锐数值判断全域最优。

原 ID11 候选收费为 `44936068489380759/2^80`。
保持其余 trial2 候选收费与原 G1–G4 条件账本不变，允许本叶替换收费的最大整数 Q80 分子为
**5601135599332315803**。所选新分子较原候选增加
`1643380137911157067`，替换后的条件全域分子为：

```text
144431250636749977075190 / 2^80.
```

相应严格条件裕量为：

```text
477695411149097941816708992620522869481219 /
147591355096220122794678061909935321513984000000
≈ 3.236608342254674e-6.
```

这些数值只用于有限准入。它们没有给剩余11296项实际积分的充分总上界，
没有验收 G1–G4 实际端点，也没有消去原增益或两份独立误差。
完整有限整数、三路线的所有门、条件余额和选择前快照身份见
[ROW11_REUSE_SCREEN.json](ROW11_REUSE_SCREEN.json)。

## 6. 终端成本、既有恢复边界与本轮停止点

此前 row6、row10 两个单叶轮次的成功 strict/kernel 阶段分别为67.271秒与93.100秒，
合计160.371秒，仅增加两个固定原 IDs；该测量尚不含全部失败、适配、后处理和恢复开销。
它已显示按叶重复发布存在消费者、导入和验收成本。
本轮又在 D95 门失败处需要另一种具体供应，不能把单叶成功解释为全余域可免费复制的算法。
也不能用这两个耗时乘以剩余叶数推断完成时间，或据此断言历史批量路线必然更便宜。
完整剩余域的最低总未付成本仍未知。

本轮的必要进展是解决当前原 ID11 这一明确缺项，并检验已有强供应者能否通过有限适配实际消费。
它没有准入继续无界逐叶生成包装、重建表、扩展积分区间或扫描新节点。
下一原 ID17 须按自身的原门、已付供应者和充分预算重新准入；本轮未对它给出端点适用性或数值收费结论。

其他全域路线沿用已经记录的成本边界，不重复环境或缓存探测：

| 既有路线 | 已付 | 继续保留的未付部分 |
|---|---|---|
| 原16384 primitive | 原163840动态点节点/640块；9216积分区间 | 兼容 reader、154624积分区间、实际累计/外层/全域消费 |
| 细表加 cross2048 | 原完整点表及条件筛算 | 精确 reader/查询适配、20480积分区间及实际汇总 |
| 细表加 local512 | 原完整点表及条件筛算 | reader、同方向增量积分语义与边界适配、5120积分区间及实际消费 |
| 历史三维 SourceForest | 原实际积分端点与回执 | 精确对象、域并差集、同核和实际收费连接；不能与二维叶数混加 |
| 原四成本根 | 历史 strict/kernel/公理验收 | 已记录九个兼容模块/对象入口恢复及后续真实消费 |

原四项成本仍为 `U0 = 4/Theta + I1 + I3,c + I3,t`，历史根为
`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`。
其中 actualCompactThird 正是本轮的 originalCompactThirdCorrection。
历史验收继续保留，当前兼容对象和真正后续组装仍是独立工程缺口；不以新假设代替恢复。

精确旧恢复结论继续引用
[FOUR_COST_RECOVERY.md](../F031Prefix9D10Acceptance20261208/FOUR_COST_RECOVERY.md)
与上一轮记录，详见本轮 [COST_FRONTIER.md](COST_FRONTIER.md)。
旧结论只说明已定点查询的入口未恢复对象，不证明其他环境或未枚举归档绝无副本。
本轮未得到改变该判断的新对象入口，因此不重试旧失效连接、不全缓存扫描、不查 G19 大归档、
不重建历史父闭包。将来若有具体新入口，再按其证据作一次有界恢复判断。

GitHub Release 写入口继续沿用既有不可用记录，本轮不重新探测。
实际对象备份、Git 归档与新目录恢复分别以第4节的回执为准，不将 Git 中的对象包称为 Release 资产。
原 S2 延后目标及全部旧验收保留；本轮无 B/C/G19 的证明、缓存或任务改动。

## 7. Terminal delta

| 字段 | 本轮具体边界 |
|---|---|
| 活动阶段 / 根 | A/F031，S1 `b=3/4`，服务原 F037 实际密度 |
| 唯一原数值目标 | 固定 DFS 第12项，source ID11 |
| 真实消费路径 | 新 D7/D9 固定端点 → 原两 slab → `originalRow11_numeric` → 原 drop11 精确拆分 → 原完整紧积分的 prefix12 根 |
| 轮前真实缺项 | 11297项实际积分的充分总数值控制；四成本兼容对象、真实增益、双误差及密度组装 |
| 本轮直接复用 | 原 all_cells13/17、row10 两轴 log、cap/实际核、反单调、slab_split、对角半盒/盒质量和固定分区 |
| 必要新增 | 两个具体 normalized gap adapter、同一原 ID11 数值根和 prefix12 消费者；实际验收见第4节 |
| 计数边界 | 唯一数值覆盖目标[11]；旧11项不重计；5份实际贡献对应原DFS前12项 |
| 新点表 / 旧供应者重编 / 新几何 | **0 / 0 / 0** |
| 验收后仍保留 | **11296项实际余积分**；四成本兼容对象与真实后续组装义务 |
| 原 F / S1 新闭合 | **0 / 0** |
| F031 / F037 | **OPEN / OPEN** |
| 停止点 | 原下一ID17；需重新审查其供应者/门/预算，或在具体新入口出现后比较既有全域恢复 |
