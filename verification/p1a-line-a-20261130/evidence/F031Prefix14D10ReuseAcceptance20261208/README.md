# 主线 A / F031：原 ID13 复用 D10 与旧标量上界，推进前十四项

日期：2026-12-08（Asia/Shanghai）。轮前已接受提交为
`fde7400212b22e5c953651682fb343b9c066da7e`，证据目录为
`F031Prefix14D10ReuseAcceptance20261208`。
本轮仅原 source ID13，即固定 DFS 的第十四项。
活动阶段保持 **S1 `b=3/4` / A-F031→F037**，F031/F037 **OPEN**，原 F / S1 新闭合 **0 / 0**。

本轮准入的是一个固定实际叶的必要消费：已有 D10 支付点态界；两个对数宽度分别不超过旧 leaf0 的宽度，
z 倒数宽度不超过旧宽度两倍。因此可以复用旧 inner、旧 outer 的标量上界，
无需新 gap 端点、精确 log 值、innerceil 或 outerceil 证书。
本轮首次 strict/kernel 与实际公理、DAG 审计已经通过，具体回执见第4节；
对象归档、新目录恢复、实际导出及本地完整字节核验也已完成。
本目录记录仅原 ID13 的一次增量验收，原公式与终端边界见第7节。

## 1. 具体原叶与完整积分目标

[P2OriginalCompactPrimitive2DRow13D10.lean](P2OriginalCompactPrimitive2DRow13D10.lean)
只导入已有 `P2OriginalCompactPrimitive2DLeaf0D10`，公开接口限于：

```lean
def row13 : Rect :=
  ⟨721/12800, 407/5120, 1617/102400, 221/10240, 1/100, 221/10240⟩

row13_region :
  leafRegion row13 = compactRegion ∩ Icc (lower row13) (upperPoint row13)

originalRow13_numeric :
  (∫ t in leafRegion row13, compactKernel t) ≤ q80 64502646895657528
```

`q80 n = n/2^80`，该叶界约为 `5.335533897044164e-8`。
虽然分子与上一轮 ID17 相同，本轮必须重新证明 ID13 的实际区域、参数门、两个 log 比较和 z 宽比较。
已接受的 `originalRow17_numeric` 不提供相邻原域的积分覆盖。

[P4AOriginalCompactPrefix14Split.lean](P4AOriginalCompactPrefix14Split.lean)
只从已接受 `fixedRows.drop 13` 中拆出原 ID13，并保留原 `drop 14` 全部实际积分。
完整上界根为
`ImbalancedChen.P4AOriginalCompactPrefix14Split.originalCompactThird_le_prefix14_add_fixed_dfs_drop14`：

```lean
originalCompactThirdCorrection ≤ q80 2242034539621605914 +
  ((fixedRows.drop 14).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

分子独立核算为
`2177531892725948386 + 64502646895657528 = 2242034539621605914`。
完整精确等式与 `take14` 对应关系也独立保留，左侧继续是同一个原
`originalCompactThirdCorrection`，不是重新定义的前缀小量。

前十四项原 source IDs 的固定次序为：

```text
0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11, 17, 13
```

它们由两份原合并证书与 row6、row10、row11、row17、row13 五份单叶贡献组成，共七份实际贡献。
本轮唯一新增数值 ID 为 **13**，旧十三项不重计，新增几何覆盖为 **0**。
当前实际余项为 **11294项**，轮前是11295项。
下一原 source ID **53** 只作为既有 DFS 的交接标记，本轮未筛查它的区域、门或收费。

## 2. 冻结来源、原两段与实际系数

原 ID13 字面行是：

```text
[45361397760, 64015564800, 12716605440, 17380147200,
 "99859735597100359", 2]
```

坐标共同分母为 **805306368000**，第五项是原保存候选收费，末项2是原 effective-piece 数。
原路径为 `11306→11049→229→228→20→14→12→11→-14`。
最终 raw XY 与 normalized literal XY 相同；此前路径上的原排序正规化仍使用已有证明，
本轮不增加重复 raw 包装。`toRect` 的 z 占位字段不参与 `leafRegion` 的 XY 识别。

[ROW13_GEOMETRY_PRECHECK.json](ROW13_GEOMETRY_PRECHECK.json)
绑定了冻结归档、原行、固定树路径、producer 和当前已接受前沿。
其 SHA256 为 `90ee5b65cba60369bb963a1d90e8cadb5bc3f1492c50784dbe6c7fb2e68c20cd`。
其中固定输入继续为：

| 固定输入 | SHA256 |
|---|---|
| 原 trial2 字节 | `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf` |
| 原闭合分区树 | `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31` |
| 原 `certify_compact_2d.py` | `fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c` |

原 producer 的 hull 只有一条 basePlane；原 `box()` 在既有 zcore 处把它分为两段：

| 原 z 段 | 原 dispatch | plane | 原参数门 |
|---|---|---|---:|
| `[1/100,1617/102400]` | core | `(153/256,0,0,-3/8)` | `129671/4312` |
| `[1617/102400,221/10240]` | fringe | 同一 basePlane | `38249/1768` |

即 `zcore=1617/102400`、`zmax=221/10240`。
按实际 `A0 = p.a+(p.b-1)*x1+(p.c-1)*y1`，
本叶 `A0=1017/2048`、`C0=-11/8`，**整个物理盒的参数门为 `38249/1768≥10`**。
basePlane 的整盒上界为 `3801/6400≤299/500`，且 `x1=407/5120≤25/128`，
`.base` 检查的所有侧条件保持原义。

统一常数 D10 比较已覆盖这两个原 z 段，所以本轮无需另作实际 `slab_split`。
这没有改动原 producer 的分段，也没有创建新切面；只是对同一个实际叶使用充分的整盒 majorant。
本叶 XY 非对角，原实际系数始终为 **4**。
`zmax>y0`，完整盒仍含 `z>y` 的点，因此实际积分始终在 **`C∩box`** 上，
保留原 `z≤y≤x`、cube 和截点。只有非负 majorant 的积分可以扩大到完整盒。

## 3. 本轮必要的数学适配

记

\[
Q=2^{80},\quad G=\frac{1053377669279429}{Q},\quad
I=38630362268565331,\quad N_0=16125661723914382,
\]

以及

\[
L_x=\log(2035/1442),\quad L_y=\log(2210/1617),\quad
L_0=\log(1617/1024).
\]

### 3.1 既有点态和积分供应者

公开 `OriginalThirdTailActualIdealSourceOnly.actual_d10_le` 给出
实际 normalized gap 在10处的上界
`668681894992131129186433/2^112≤G`。
本叶旧参数门不小于10，实际 gap 反单调性与已有 lower-factor 差比较给出其全盒 proxy 界。
`actual_kernel_le_proxy` 继续只在原 `C∩box` 的有效排序条件下比较实际核。

通过已有 `integral_boxWeight`、`boxMass_pos`、原核可积性和非负 majorant 的集合积分比较，
本轮实际积分满足

\[
\int_{\text{原 ID13}}K\le4L_xL_y\,W_{13}G,
\qquad W_{13}=\frac{11860}{221}.
\]

这一步需要当前固定 ID13 的实例证明；上一轮实际叶数值根没有替代它。
新源只使用已有公开积分 API，没有新增通用 Rect 框架、连续性理论或 OpenPrivate 别名。

### 3.2 两个 log 与一个 z 宽的有限比较

三个新适配均由固定有理数关系决定：

| 比较 | 精确余量或比例 |
|---|---|
| `2035/1442≤1617/1024` | 右减左为 `123937/738304>0` |
| `2210/1617≤1617/1024` | 右减左为 `351649/1655808>0` |
| `W13≤2W0`，`W0=59300/1617` | `W13/W0=1617/1105<2`；余量 `2W0−W13=7032980/357357>0` |

现成 `Real.log_le_log` 因而给出 `Lx≤L0`、`Ly≤L0`。
对应固定 private 声明为 `row13_logX_le`、`row13_logY_le`、`row13_zWidth_le`。
本轮没有运行新精确 log 值算法，也没有建立新的实际 gap 点或积分网格。

旧 `Leaf0TailArithmetic.tailInner_literal` 已证明

\[
\lceil W_0\cdot1053377669279429\rceil=I.
\]

因此 `W13·G≤2·q80 I`。这里的2倍只是已有上界的实数倍数，
没有宣称原 ID13 的 innerceil 等于 `2I`，也没有创建该新取整证书。
由非负性组合得

\[
\int_{\text{原 ID13}}K
\le4L_xL_y\left(2\frac{I}{Q}\right)
\le8L_0^2\frac{I}{Q}
=4\left(2L_0^2\frac{I}{Q}\right).
\]

### 3.3 只消费旧 outer 的解析标量

旧 `outer_rounding_sound leaf0 true I` 与旧 `tailLeaf_literal` 给出

\[
2L_0^2\frac{I}{Q}\le\frac{N_0}{Q}.
\]

于是

\[
\int_{\text{原 ID13}}K
\le\frac{4N_0}{Q}
=\frac{64502646895657528}{Q}.
\]

原核系数4、z 宽比较中的2，以及旧 outer 对角标量中的2各自承担明确的代数角色。
旧 leaf0 仅提供解析/取整上界，未给本叶实际域覆盖。
旧 row17 只通过已经接受的 prefix13 保留此前贡献；本轮新的数值根不消费其实际积分上界。
DAG 的正向供应者检查与这两个旧实际根的负向检查均属于本轮验收要求。

来源和对象身份集中记录于
[ROW13_REUSE_SCREEN.json](ROW13_REUSE_SCREEN.json) 与
[ROW13_SOURCE_IDENTITY.json](ROW13_SOURCE_IDENTITY.json)。
它们精确引用已接受 prefix13 的86个对象 pin、回执和 manifest，
并单列本轮使用的 D10、旧 inner/outer、原核、盒质量与区域接口。
不复制未变的旧证明历史，也不把已接受导入清单当作当前新叶已经验收。

## 4. 实际验证与归档状态

数值源为11054 B，SHA256
`c46226e172581b7871cf8e218f705d4f3420b9953974fc93b9ce9c0480f4cbcd`。
编译前仅纠正了 proxy 说明注释：D10 给点态 gap，z 宽比较在积分估计时单独使用。
该注释调整未改声明类型、证明项、区域或常数。

本轮第一次 Lean 验证任务 `3734c34b2cca4a76aaf06da76001ceba` 的三个模块全部通过，
证明源无需修补，Lean 失败次数为 **0**。

| 模块 | strict 秒 | 独立 kernel 秒 | 新对象字节数 |
|---|---:|---:|---:|
| `P2OriginalCompactPrimitive2DRow13D10` | 12.989 | 11.493 | 630024 |
| `P4AOriginalCompactPrefix14Split` | 2.552 | 7.836 | 178280 |
| `Prefix14Acceptance` | 2.745 | 7.592 | 3472 |
| **合计** | **18.286** | **26.921** | **811776** |

六阶段合计 **45.207秒**。这里只记录本轮实际阶段耗时，不据此推断全余域吞吐，
也不把前置设置、排队、后处理和恢复成本视为已包含。
每个源文件与实际对象均已和其 strict、kernel 两个阶段的身份对应。
三个新对象 SHA256 为：

- `P2OriginalCompactPrimitive2DRow13D10`：`85d933b4e3d1f297686782bf1268d812c4d7286d1c6803b48856ec070f924314`。
- `P4AOriginalCompactPrefix14Split`：`8bb4febd02d72c49578094ea109b08dd62619ed19011f927d9eecd38d89a430c`。
- `Prefix14Acceptance`：`814f9e81010a48d353a7f02309c7ce7f1174cf3ff0c488b9eb66839ca068b559`。

实际后处理已通过。五个根是本叶数值界、原切片等式、take14 等式、原完整积分精确等式及其上界。
实际项目 DAG 有 **1469个节点**；完整上界闭包 **1452个节点**，
新 `originalRow13_numeric` 闭包 **563个节点**。
**18个指定供应者全部从新数值根可达**，其中包括两个固定 log 比较、z 宽比较、
旧 D10、旧 logWidth/inner/outer，以及原核、盒质量和区域接口。

负向检查只针对新数值根闭包：旧 `originalLeaf0_numeric` 和 `originalRow17_numeric` 均未被该根消费。
先前 row17 的实际贡献仍通过已接受 prefix13 留在完整消费者中。
项目 axiom 和禁用 edge 均为 **0**；五根只依赖允许的
`propext`、`Classical.choice`、`Quot.sound` 标准公理。
当前实际 imports 为 **88个 / 87737504 B**，**86个旧 pin 全部匹配**。
DAG gzip SHA256 为
`d9719cb0401cf4d7a2bdb1411d9e8c819e5675b15a54bb16016a05ce5fd27025`。

本轮还纠正了筛查 metadata 中一个旧供应者的 owner 名字：
实际声明为 `ImbalancedChen.P2OriginalCompactPrimitive2DFringe.proxy_arguments`。
Lean 源一直使用这个真实接口，校正只涉及 owner 记录；原 metadata 字节保存在 `prechecks/`，
具体见 [SUPPLIER_OWNER_CORRECTION.json](SUPPLIER_OWNER_CORRECTION.json)。
该 metadata 校正不属于 Lean 证明失败。

绑定、备份与恢复任务 `0cb426b618dd435aa4b2553d960a7c72` 已 exit0。
当前源码审查已绑定到实际 strict/kernel、DAG、公理和 import 证据，
`SCOPE_VALIDATION_BINDING.json` 为 **12019 B**，SHA256
`e2183a1aec228007540ebc4d82e21a1196ac34f2639f6748294ba8cee9a5f838`。

实际对象增量包使用既有缓存工具提交
`aa43d92eeedb77234f4ab1a4be7aad9dab27341e`，备份阶段耗时 **0.610秒**。
归档有 **54个文件 / 1462426 B 解压后字节**，
资产共 **637315 B**：

| 资产 | 字节数 | SHA256 |
|---|---:|---|
| `SHA256SUMS` | 171 | `cc4c7ed806066a4e1536664732e058ca47bccd462dba1d16bfa0f10f2ef210e7` |
| `manifest.json` | 16511 | `8d197ecfc27ecfc02547719b661bea822add35b577a3200959da4215a87d47f2` |
| `objects.tar.gz.part00000` | 620633 | `e32d7650a5ec82ffcfac5c8231a27e99802bdc513dab2caa95dadc4c15de5263` |

已在新的恢复目录
`/workspace/f031-prefix14-restore-20261208.tt5jzn0h`
完成恢复、实际 import 和三个新模块的独立内核复验：

| 恢复后的实际阶段 | 秒 | exit code |
|---|---:|---:|
| 恢复对象包 | 0.363 | 0 |
| 实际导入完整 prefix14 消费者 | 3.670 | 0 |
| `Row13D10` kernel | 9.487 | 0 |
| `Prefix14Split` kernel | 7.926 | 0 |
| `Prefix14Acceptance` kernel | 7.964 | 0 |
| **合计** | **29.410** | **全部0** |

checkpoint 为 `DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS`。
**88个实际 imports 匹配，86个旧对象复用，三个新对象以普通文件恢复**。
恢复仍依赖这些已有对象及7个已有私有名称工具文件，`standalone_complete_environment=false`；
本轮没有把增量包声称为独立完整 Lean 环境，也没有上传 GitHub Release 资产。

实际导出任务 `89cf19c4823d4e4b90da1c8407ec5cbc` 已成功生成导出包和逐成员索引。
导出 tar.gz 为 **926772 B / 61个成员**，SHA256
`32606cb41f77cc686624024ae8b9f54c197d547b77eaed251fdff915d7f789f9`。
`EXPORT_INDEX.json` 列出这些实际成员各自的字节数与 SHA256；
二进制运输任务 `decf0c03544249ea9eb683977bb67e2a` 已成功完成。
本地接收的15个分页、完整导出包长度与 SHA256，以及61个实际成员的长度与 SHA256，均逐一核验通过。
只有这些检查和本轮验证身份匹配后，才创建当前证据目录。
运输回执见 [TRANSPORT_VERIFICATION.json](TRANSPORT_VERIFICATION.json)。

使用包内同一版本 `tools/lean_cache.py inspect` 的本地复核结果为
**ARCHIVE_VERIFIED / 54个文件 / 1462426 B**，见
[LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json)。
该本地检查核验归档字节，报告中的 `lean_verified=false`、`kernel_verified=false` 如实保留；
实际 Lean 编译与内核验收由 [VALIDATION.json](VALIDATION.json) 记录，
全新目录中的实际导入和内核复验由 [CHECKPOINT.json](CHECKPOINT.json) 记录。

[SCOPE_AUDIT.json](SCOPE_AUDIT.json) 和成本准入文件保留源审查阶段的历史 PENDING 状态；
[SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json) 将其原字节、7项输入及真实验证结果绑定，
没有回写历史审计为虚假的预先成功。供应者 metadata 更正前的记录同样保留在 `prechecks/`。

本 README、导出索引、运输回执和本地归档检查是在导出后生成的审阅资料，未改写原对象包或其 manifest。
提交范围仅为当前新证据目录，父提交为 `fde7400212b22e5c953651682fb343b9c066da7e`，
分支为 `codex/p1a-line-a-20261130`；具体提交身份由该目录的 Git 历史记录。

## 5. 三路线选择与累计条件预算

本轮止于同一个原 ID13 的三条具体路线：

| 路线 | 本叶收费 | 严格预算与必要未付工作 |
|---|---:|---|
| 整叶 D10 加旧 scalar majorant | **64502646895657528** | **选择**。固定 cap/gate、实际积分比较、两个 log 比较、z 宽比较与消费者；无新点/log值/ceil证书 |
| 保留原两 slab，分别用同一 D10/旧算术 | 64502646895657528 | 仍严格充分；core 宽为旧宽，fringe 宽为旧宽的 `512/1105`，但要增加实际 slab_split 与两份积分接线，界相同 |
| 原两 piece 的 core/fringe primitive 流程 | 原保存候选99859735597100359 | 条件账本充分；实际原查询/primitive 收费与这个保存整数的绑定未付，恢复和验证成本未知 |

第二条路线合法，原切点也已存在；它对当前统一常数 majorant 没有改善收费。
第三条路线的原解析 `Leaf.box_sound` 接口已付，但保存的候选整数不等于真实积分验收。
本轮不为后两条路线创建证明、恢复 reader、重建旧 grid 或启动批量任务。
没有把较小的正裕量改判为失败，也没有加入原严格预算之外的新裕量要求。

当前账本包含全部已接受 prefix13 替换：

| 累计量 | Q80 整数分子 |
|---|---:|
| 原前十三项候选和 | 1225750744426767428 |
| 已接受 prefix13 和 | 2177531892725948386 |
| 已累计替换 delta | 951781148299180958 |
| 轮前条件全域分子 | 144431158497959347329914 |
| 原 ID13 候选收费 | 99859735597100359 |
| 本轮选中收费 | 64502646895657528 |
| 本轮替换 delta | −35357088701442831 |
| 替换后条件全域分子 | 144431123140870645887083 |

ID13 保持严格正裕量时允许的最大替换整数为 **4104817919158623612**。
选择的收费满足此门槛，替换后精确条件裕量为

```text
493260708286744176422696386622352757481219 /
147591355096220122794678061909935321513984000000
≈ 3.3420704618178332e-6.
```

该账本仍以其他原 trial2 候选收费及原 G1–G4 条件输入保持为前提。
它没有给11294项实际余积分的充分总上界，没有验收 G1–G4 实际端点，
也没有支付真实增益、两份独立误差或最终密度消费。
本轮没有退回未经此前替换的原预算。

## 6. 剩余真实成本与停止点

本轮可采用旧算术，是因为本叶满足三个已经精确核对的比较条件。
下一叶能否这样处理仍未知；没有准入机械地复制证明到整个剩余域。
当前新数值根和完整消费者已通过实际 strict/kernel、公理、DAG 以及新目录恢复后的 import 与内核复验。
全余域的充分数值总控和后续组装仍然开放，其最低总未付成本尚未确定；
不能由这一个固定实例推断全余域吞吐或整体完成时间。

原四成本根
`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`
继续保留历史验收，其中 actualCompactThird 仍为本轮同一个 originalCompactThirdCorrection。
原实际余积分总控、四成本兼容对象、增益、双误差与密度组装仍然开放。

本轮具体成本见 [COST_FRONTIER.md](COST_FRONTIER.md)。
原 primitive、cross、local 与三维森林的已付/未付记录沿用
[上一轮 COST_FRONTIER.md](../F031Prefix13D10ReuseAcceptance20261208/COST_FRONTIER.md)；
九个缺失兼容入口的既有恢复边界沿用
[FOUR_COST_RECOVERY.md](../F031Prefix9D10Acceptance20261208/FOUR_COST_RECOVERY.md)。
本轮未出现需要重新探测这些旧入口的新证据，没有全缓存扫描、旧闭包重建、G19 大归档调查或 Release 通道重探。
旧局部恢复失败不证明其他未枚举位置没有对象；如以后出现具体新入口，再按新增证据作有界判断。
跨轮链接是 Git evidence 的兄弟目录依赖，不把本轮对象增量包描述为独立完整环境。

原1106公式、S2延后目标和全部历史验收保留；本轮无 B/C/G19 的证明、缓存或任务改动。

## 7. Terminal delta

| 字段 | 本轮边界 |
|---|---|
| 活动根 | A/F031，S1 `b=3/4`，服务 F037 实际密度 |
| 唯一新原数值项 | 固定 DFS 第14项，source ID13 |
| 直接复用 | 公开 D10、旧 leaf0 inner/outer、原核/区域/盒质量及固定分区 |
| 必要新增适配 | 两个固定 log 比较、z 倒数宽≤2旧宽、当前原叶实际积分与 prefix14 消费 |
| 新 gap 点 / log 值 / innerceil / outerceil 证书 | **0 / 0 / 0 / 0** |
| 实际系数 | **4**；旧 outer 仅用作标量不等式 |
| 新增数值 ID / 新几何 / 新分区 | **[13] / 0 / 0**；旧十三项不重计 |
| 验收后实际余项 | **11294项** |
| 原 F / S1 新闭合 | **0 / 0** |
| F031 / F037 | **OPEN / OPEN** |
| 下一交接 | 原 ID53，仅记录身份；其数学条件和路线需另行有界准入 |
