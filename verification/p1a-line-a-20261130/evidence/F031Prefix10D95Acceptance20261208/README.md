# 主线 A / F031：复用原 dyadic cell18，接通第十项实际积分

日期：2026-12-08（Asia/Shanghai）。父提交：
`3bd6f10320a7926f1a94d42c4b221b8fc9a8893f`。
活动阶段仍为 S1 `b=3/4`，当前目标仍是 F031 的原 compact 第三积分，服务 F037 的真实密度。

本轮选定并完成的是**原 source row6 的一个实际数值端点及前十项消费者**。
它是固定 DFS 的第十项，接在此前已接受的九项之后。
当前前十项由**两份合并证书和一份单叶证书**共同覆盖；新增固定二维数值 ID 只有 **6**，
此前九项不重复计数。原 compact 成本保留其余 **11298 项实际积分**。
新闭合原 F 公式 / S1 终端仍为 **0 / 0**；F031、F037 均保持 **OPEN**。

原稿锚点仍为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`
的 `paper/release-20261106/en/numerical-appendix.tex`，blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
公式锁仍为 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的
`docs/FORMULA_LOCK_1106.md`。
F031 仍消费同一真实四项成本 `U0 = 4/Theta + I1 + I3,c + I3,t`；
本轮只推进其中原 compact 分量，原 1106 公式、S2 参数和两份独立误差均保持原状。

## 1. 本轮实际数学结果

数值模块 [P2OriginalCompactPrimitive2DRow6D95.lean](P2OriginalCompactPrimitive2DRow6D95.lean)
定义原 source row6：

```lean
def row6 : Rect :=
  ⟨849/25600,2291/51200,849/25600,2291/51200,1/100,2291/51200⟩
```

原 `compactRegion`、`compactKernel`、排序、旧 cube 门和 z 截点不变。
实际叶区域精确等于

```lean
leafRegion row6 = compactRegion ∩ Icc (lower row6) (upperPoint row6)
```

从已经编译的原 dyadic 供应者提取所需具体端点：

```lean
actual_d95_le :
  actualSieveGap (19/2 : ℝ) /
      (2*Real.exp Real.eulerMascheroniConstant) ≤
    q80 744169601899728
```

同一实际核的单叶数值根是：

```lean
originalRow6_numeric :
  (∫ t in leafRegion row6, compactKernel t) ≤
    q80 10369424340113778
```

其中 `q80 z = (z : ℝ)/2^80`。该实际单叶上界约为 `8.57738677747759e-9`。

几何与消费者源码
[P4AOriginalCompactPrefix10Split.lean](P4AOriginalCompactPrefix10Split.lean)
把原行精确识别为 `(fixedRows.drop 9).take 1`，证明原余项积分和精确拆成
row6 的实际积分加 `fixedRows.drop 10` 的实际积分和。
它还保留前十项与固定 `take 10` 的等式，以及完整原积分的精确等式。
最终消费者为：

```lean
originalCompactThird_le_prefix10_add_fixed_dfs_drop10 :
  originalCompactThirdCorrection ≤ q80 408775553472567672 +
    ((fixedRows.drop 10).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

最终上界消费此前已接受的前九项界，对其实际余项使用精确列表分解，
再将本轮单叶数值界使用一次。没有从两个上界相减，没有假设剩余积分的数值端点。

| 已消费证书 | 原 source IDs，保持固定 DFS 顺序 | Q80 分子 | 本轮状态 |
|---|---|---:|---|
| 原 ref4 / prefix6 合并证书 | 0,1,2,3,4,5 | 211501668934407565 | 复用此前验收 |
| 原 ref6 / next3 合并证书 | 7,8,9 | 186904460198046329 | 复用此前验收 |
| 原 source row6 单叶证书 | 6 | **10369424340113778** | 本轮新增 |
| 前十项合计 | 0,1,2,3,4,5,7,8,9,6 | **408775553472567672** | 真实原积分消费者 |

这些数字只属于原固定 trial2 二维数值账本，不与历史三维 SourceForest 叶数相加。
此前完整分区的几何已经验收，本轮新增几何覆盖记为 **0**。
没有把两份合并证书改称九个独立逐叶端点。

## 2. 同一原行：原始路径上界与归一化边界

冻结数值来源为提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3` 的
`verification/p1a-line-a-20261130/evidence/F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz`。
档案 SHA256 为 `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989`；
内部 trial2 SHA256 为 `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf`。
原树 SHA256 为 `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31`。
本轮从固定 Git 档案重新读取并核对这些输入。

原叶路径为：

```text
11306 → 11049 → 229 → 10 → 9 → 8 → leaf(-7)
```

负叶引用 `-7` 对应自然 source row6。其原四个整数 XY 字面值是
`[26707230720,36034314240,26707230720,36034314240]`，分母为 `805306368000`。

这里须区分**未经归一化的路径边界**和**原行字面边界**。
只累积原路径切分时，y 的上界仍是原 rho，即 `19/96`；该路径本身没有新增
`y ≤ 2291/51200` 的切面。由于原 C 已有 `y ≤ x`，而此路径给出
`x ≤ 2291/51200`，所以在同一个实际域内可把 y 上界收紧到 `2291/51200`。
这正是此前已验收的 `normalizeBounds` / `region_normalize` 关系。
因此原路径区域与上述原行区域相等，但二者未经归一化的边界字面量不同。

z 的上界来自 C 中原有的 `z ≤ y`，下界仍为 `1/100`。
本轮没有丢弃原路径的一部分，也没有改变原二叉分区。
来源及归一化路径逐步核对见 [ROW6_SOURCE_IDENTITY.json](ROW6_SOURCE_IDENTITY.json)。

固定 DFS 前十项确为 `0,1,2,3,4,5,7,8,9,6`；下一 source ID 是 **10**。
本轮只增加 ID6，一个实际叶端点；剩余长度 **11298** 由固定列表长度定理消费。

## 3. 为什么无需新建筛函数表

原 `basePlane = ⟨153/256,0,0,-3/8⟩` 在 row6 整盒上给出旧参数下界

```text
(153/256 - 2*(2291/51200))/(2291/51200) - 11/8
= 182943/18328.
```

它小于10，却大于 `19/2`。上一轮的 D10 门控因此不能直接应用；
本轮检查已付证明的完整命题后，找到了同一模块中已经接受的更广供应者：

```text
_private.ImbalancedChen.Part4ActualThirdTailBound.0.ImbalancedChen.D10DyadicListCertificate.all_cells
```

原 `all_cells` 对每个 `2 ≤ i ≤ 19` 的 `[i/2,(i+1)/2]` 证明实际
`scaledSource` 与原整数多项式之间的误差界。既有公开 D10 根只是它在
`i=19,s=10` 的一个实例；本轮使用原 **i=18,s=19/2**。
没有重证误差递推、历史函数或原表，也没有重新编译该父模块。

原供应者的源为 **59119 B**，SHA256
`bb7943ebff001e46ca5a61402d6fd3c5c28ca18100520b10446ce053f6140802`；
被复用的实际对象 SHA256 为
`9bf6dae68ea4a55a95a7cba6b7b5609436c4a8f3d84f431f87a0ca6df47caa7a`。

最终源码使用已安装的 `Batteries.Tactic.OpenPrivate`：

```lean
open private all_cells eval_one from ImbalancedChen.Part4ActualThirdTailBound
```

这个命令只在当前文件中提供两个既有私有供应者的可解析名称，不导出公共替代证明。
实际证明继续引用被固定源/对象身份约束的原声明；没有迁移父模块的 module 系统。

所需原有限数据与归一化取整是：

| 量 | 整数 |
|---|---:|
| 原 cell18 的 `endValue` | 7060815346243408 |
| 原 cell18 的 `err` | 8795871803999 |
| `scaledSource (19/2)` 上界 | 7069611218047407 |
| 归一化 gap 的 Q80 上界分子 | **744169601899728** |
| 归一化向上取整余量 | `19*744169601899728 - 2*7069611218047407 = 18` |

原 `actualSieveGap_eq_source` 将这一实际函数界转回同一个 normalized gap。
随后复用 `antitoneOn_actualSieveGap`、`thirdTailLowerFactor_difference`，
在 row6 的完整盒上得到实际差界。
本矩形 x/y 区间相同，原 `basePlane` 对 x/y 对称，故合法消费
`diagonal_half_proxy_sound`；盒质量、原对数及外层取整沿用已接受供应者。

具体数值端点的有限算术为：

| 量 | 整数 |
|---|---:|
| 新 logWidth 下端 | 362118394745380470817336 |
| 新 logWidth 上端 | 362118394745380470817403 |
| 内层向上取整 | 57786020156246884 |
| 对角半盒外层向上取整 | **10369424340113778** |

对数仍由原32项历史整数算法认证；解释用小数不参与证明。

## 4. 实际验收、失败尝试、对象与恢复

最终数值源码 **11026 B**，SHA256：

```text
c886656d377dd9eedd6b33cded09b77a8c4ce77ffe351f319f756e2c3e7fb314
```

任务 `f28dd2df8fd14b61a3d04b70f4915252` 对该原字节完成 strict **18.344 秒**、
独立 kernel **11.790 秒**，均 exit0，产生 **611408 B** 的实际数值对象。

此前两次数值 strict 尝试均保留，且均未产生对象：第一次将私有声明名中的
数字组件直接写成普通名字，导致名称解析错误；第二次在 `open private` 命令前
使用了不能附在该命令上的声明文档注释。最终修复仅使用现成局部名称解析命令，
并将该处改成普通注释。原数学声明、全部整数端点、原区域和原供应者保持不变。
修复身份链见 `ROW6_SOURCE_IDENTITY.json`，实际验收状态以本轮 VALIDATION 为准。

最终几何源码 **5912 B**，SHA256 为
`ecd39ec18ef607a54ab04932efe3d6abd726d63d084d507e15208b8a003562a8`。
任务 `aa4e790f1add41e8ae9e789629cf4d37` 完成几何 strict **16.245 秒**、
独立 kernel **11.127 秒**，均 exit0，产生 **155976 B** 对象；同任务中的
Acceptance strict **2.604 秒**、独立 kernel **7.161 秒**也均 exit0，
产生 **3472 B** 对象。

首次几何 strict 在 **16.287 秒**后失败，未产生对象。错误限于最终不等式的
加法单调性证明项：原 `add_le_add_left` 把固定加数放在右边，最终改用
`add_le_add le_rfl` 保持左侧固定加数的位置。数学声明、原区域、全部数值与
覆盖范围均未改变。失败原源及修复前 scope audit 保存在 `attempts/`，
修复字节身份见 `ROW6_GEOMETRY_SOURCE_IDENTITY.json`；三组失败日志与
两组最终成功日志分别归档，失败记录不计入成功验收。

六个成功 strict/kernel 阶段合计 **67.271 秒**，峰值 RSS 为 **4656304 KiB**。具体命令、资源、源码与对象指纹、原始日志见 [VALIDATION.json](VALIDATION.json) 及其引用的两组成功回执。

实际声明审计遍历类型和证明体：六个根共 **1357 个项目声明**，最终上界根可达其中 **1352 个**。另外从新的 `actual_d95_le` 根独立追踪 **75 个项目声明**，确认原 `all_cells`、`eval_one`、`finiteGood`、`row`、`err`、`scale`、`scaledSource`、`actualSieveGap_eq_source` 和两个新有限端点共 **10 个必要供应者**全部可达；单叶根实际消费该新点根。因此本轮复用关系直接来自新点证明体，而不只是经旧 prefix9 间接看到了供应者。完整精确 prefix10 等式作为独立根同时验收。

项目公理为 **0**，接受依赖中禁止的 `sorryAx`、`ofReduceBool`、`trustCompiler`、`native_decide` 均为 **0**。六根的 `#print axioms` 均只列标准 `propext`、`Classical.choice`、`Quot.sound`；三条原列表字面身份无公理。详见 [DAG_SUMMARY.json](DAG_SUMMARY.json)、[AXIOMS.json](AXIOMS.json) 和原始 [declaration-dag.json.gz](declaration-dag.json.gz)。

独立范围审查完成 **31 项有限检查、8 项源数学检查**，均通过。原 [SCOPE_AUDIT.json](SCOPE_AUDIT.json) 保留其源审查生成时的 pending 字段和原字节；其最终编译绑定已经在 [SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json) 完成，并固定六个输入、最终源码/对象和实际验收文件。绑定回执 SHA256 为 `960ce16eaad57315fc9b68caa5421ba0ffe6e8e7a5e409210254d789a7d05e27`。

[IMPORT_IDENTITY.json](IMPORT_IDENTITY.json) 固定 **80 个项目导入对象，共84554376 B**。其中 **78 个旧对象**与上轮 pin 全部匹配，旧对象重编为 **0**。三个新实际对象为普通文件，共 **770856 B**：

| 模块 | 对象字节 | 对象 SHA256 |
|---|---:|---|
| `P2OriginalCompactPrimitive2DRow6D95` | 611408 | `db25e68d89da63cbff14e512d0ecdddd121bd5211e5ae79d3118be0ad07d35f9` |
| `P4AOriginalCompactPrefix10Split` | 155976 | `c284c30b50bd2e1857b30a088987e78f44e8e14af461fea06d4954d8a9628aed` |
| `Prefix10Acceptance` | 3472 | `3eeb1810ed2e701b947ad965296efe83b4f35ebc681f89090ccd86ab54957808` |

实际归档使用已固定的原 `lean_cache.py`，没有改缓存工具。[ARCHIVE.json](ARCHIVE.json) 记录 **62 个归档成员、1425378 B 未压缩内容**；压缩对象分片 **597082 B**，加 manifest 与 SHA256SUMS 后全部资产为 **615513 B**。

- manifest SHA256：`fde30d123cd68086160e4e4ee25b176f14bf002eeebaaa4d3cb8c9cf9ef0dc01`。
- 对象分片 SHA256：`b58eee62fb35ab8bfcff84ed76609f851c9f0b0988f3818846f4c703d4a8de4b`。
- 实际包：[bundle/objects.tar.gz.part00000](bundle/objects.tar.gz.part00000)。

任务 `cb154674bf174f8c831573472f5d7952` 在新目录 `/workspace/f031-prefix10-restore-20261208.hd1cvm8f` 完成实际恢复。三份控制文件先复制并核验，恢复后重新核对 **80 个项目导入对象**及既有 private 名称工具的 **7 个文件**，三个新对象均与原指纹一致。真实 `import Prefix10Acceptance` 和三个独立 kernel 检查全部 exit0。[CHECKPOINT.json](CHECKPOINT.json) 状态为 `DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS`，其 SHA256 为 `3f315ba35c0d49da4b9df7e555e03b0ff3c75f4308a64c640e8c2ba8f7d5e25b`。

这是一份依赖既有 **78 个固定导入对象**的可恢复增量包；`standalone_complete_environment` 为 false。传回的真实 export 共 **892875 B**，SHA256 为 `daf8d49937c74ed5a68289d5012b522fa738be0feb272b866ffba75239b4e76c`，**68 个传输成员**全部通过逐字节校验；这与归档本身的62成员分别计数。[LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json) 也确认 `ARCHIVE_VERIFIED`。该 inspect 只检查归档字节，所以其中 `lean_verified` / `kernel_verified` 为 false；实际 Lean 和 kernel 验收由前述 VALIDATION、CHECKPOINT 单独记录。Git 中保留了真实对象包，`github_release_uploaded` 仍为 false。

`PRECHECK.md`、`ROW6_REUSE_SCREEN.json` 和来源记录中的候选/未验收标签保留其生成时点。
它们提供来源和筛算证据；不能代替上述 strict、独立 kernel、实际 DAG、公理及恢复记录。

## 5. 复用成本与条件预算

本轮比较最多三条具体路线：

| 路线 | 整叶/组候选 Q80 分子 | 未付成本与决定 |
|---|---:|---|
| 原 row6，复用原 cell18 端点 `19/2` | **10369424340113778** | 小型端点实例化、单叶数值消费、固定原列表接线；本轮选择 |
| 同一 row6，复用原 cell17 端点9 | 60501954943444740 | 相同类型适配但界更弱；未实现 |
| 原 ref8 三叶组，复用原 cell13 端点7 | 156643118425981864380 | 粗界约1.2957e-4，超过现有条件预算；拒绝扩组 |

已付的完整原 `all_cells` 优先于新造点值表或弱化 F031。
新增工作是必要的接口名称解析、一个具体端点实例化、原单叶数值证明及实际消费者。
旧 16384 primitive 路线尚余154624积分区间；细点表+cross2048仍需原缓存、
查询接线和20480积分区间。本轮未启动这些旧网格，也未迁移历史三维森林。
缓存复用不计作新的数学覆盖。

原 row6 候选收费为 `24863598392027364/2^80`；本轮实际端点较它减少
`14494174051913586/2^80`。若其他 trial2 候选收费及原 G1–G4 条件标量账本均保持原值，
全域**条件试算**变为：

```text
144429629231323336336880 / 2^80 ≈ 0.11946938917837271
```

条件裕量为

```text
675644218425424614904595713162177909481219 /
147591355096220122794678061909935321513984000000
≈ 4.577803476260163e-6.
```

这些 Fraction 计算只用于路线准入。**剩余11298项实际积分的充分总上界、
原 G1–G4 完整实际端点，并未由条件试算得到。**
详细算术见 [ROW6_REUSE_SCREEN.json](ROW6_REUSE_SCREEN.json)。

## 6. 保留的工程与数学缺口

四项成本的真实历史根仍是
`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`。
其历史验收不因当前兼容对象未恢复而回退。
上一轮有界恢复检查的结果继续沿用，详见
[上一轮 FOUR_COST_RECOVERY.md](../F031Prefix9D10Acceptance20261208/FOUR_COST_RECOVERY.md)；
本轮没有重复探测失效连接、全工作区扫描或重建历史完整依赖。
当前完整消费接线仍需恢复对应实际 imports 后进行验收。

本轮范围止于原 source row6。下一固定 DFS source ID 是 **10**，未纳入本轮数值覆盖。
新的 `19/2` 实际端点可以作为后续复用候选，但任何其他原行仍需自己的
域、参数门控、预算与实际消费者检查，不能自动计为已证。

实际对象包必须与验收源码和日志一起保留；GitHub Release 写入入口仍不可用。
Git 中的实际对象归档与 Release 资产应分别报告，不把前者称作后者。

## 7. Terminal delta

| 字段 | 本轮结果 |
|---|---|
| 活动阶段 / 根 | S1 `b=3/4`，A 的 F031 原实际成本，服务 F037 实际密度 |
| 具体目标 | 原 row6 数值界与固定 DFS 前十项消费者 |
| 真实消费者 | `originalCompactThird_le_prefix10_add_fixed_dfs_drop10`，后续原四项实际成本根 |
| 轮前缺项 | 11299项实际积分待充分数值控制；下一原row6不满足旧D10粗门控；四成本兼容对象与最终增益/误差/密度义务 |
| 复用供应者 | 原已接受 `all_cells` cell18、原 actual gap、原核/盒质量/对角半盒/取整、前九项消费者和完整固定分区 |
| 已验收必要进展 | 原 `19/2` 具体端点、原 row6 单叶界、原余项精确拆分、前十项实际上界接线 |
| 新增有限覆盖 | 固定二维 ID6，一项；旧九项不重复计数；新增几何覆盖0 |
| 轮后缺项 | **11298项实际积分**的充分数值界；四成本兼容对象恢复与接线；真实选定增益、两独立误差和密度组装 |
| 原 F / S1 新闭合 | **0 / 0** |
| F031 / F037 | **OPEN / OPEN** |
| 下一不可省动作 | 审核下一实际未付输入的可复用供应者及预算，或恢复四成本根的精确兼容对象；不自动扩大当前单叶证书范围 |

S2 延后范围与所有历史接受回执继续保留。本轮没有 B/C 或 G19 的证明、缓存或任务改动。
