# 主线 A / F031：原 ref6 三叶数值证书与九项前缀接线

日期：2026-12-08（Asia/Shanghai）。基线：
`eeae4a7aaf235a8084a883285349e66f4a934742`。
本轮仅推进主线 A 的 F031 原 compact 第三积分，活动阶段仍为 S1 `b=3/4`。
冻结的 1106 原公式、S2 参数和两个独立误差边界均保持原状。

**本轮新增一张原三叶组的实际数值证书，覆盖固定 trial2 IDs 7、8、9，
并将它与已接受的六叶组接到同一个原积分消费者。**
当前固定 DFS 前九项由两张组证书覆盖，原 compact 总成本保留其余
**11299 个实际积分**。新闭合原 F 公式 **0**，新闭合 S1 终端公式 **0**；
F031、F037 仍 OPEN。

## 1. 已验收的实际数学结果

数值模块 `ImbalancedChen.P2OriginalCompactPrimitive2DNext3D10` 定义：

```lean
def next3 : Rect :=
  ⟨849/25600,721/12800,1/100,849/25600,1/100,849/25600⟩
```

其区域是原 `compactRegion` 与上述闭盒的交，并保留原排序、实际
`compactKernel`、旧 cube 门和 z 截点。
原树 ref6 的两个 y 切分恰将此区域分成固定 DFS 第 7、8、9 项。
数值根为：

```lean
originalNext3_numeric :
  (∫ t in leafRegion next3, compactKernel t) ≤
    q80 186904460198046329
```

其中 `q80 z = (z : ℝ) / 2^80`，新组界约为 `1.5460374587551295e-7`。

几何模块 `ImbalancedChen.P4AOriginalCompactPrefix9Split` 证明原 ref6 的
真实积分恰等于原固定行的三项，而后拆分原实际余项：

```lean
next3Integral_eq_fixed_dfs_slice :
  (∫ t in leafRegion next3, compactKernel t) =
    (((fixedRows.drop 6).take 3).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum

prefix6Remainder_eq_next3_add_fixed_dfs_drop9 :
  (∫ t in prefix6RemainderRegion, compactKernel t) =
    (∫ t in leafRegion next3, compactKernel t) +
      ((fixedRows.drop 9).map
        (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

最终实际消费者为：

```lean
originalCompactThird_le_prefix9_add_fixed_dfs_drop9 :
  originalCompactThirdCorrection ≤ q80 398406129132453894 +
    ((fixedRows.drop 9).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

前九项是**两个已验收组积分**之和：

| 组 | 原 source row IDs | 数值上界分子，分母均为 2^80 | 本轮状态 |
|---|---|---:|---|
| 原 ref4 / prefix6 | 0,1,2,3,4,5 | 211501668934407565 | 直接消费此前验收证书 |
| 原 ref6 / next3 | 7,8,9 | 186904460198046329 | 本轮新增组证书 |
| 固定 DFS 前九项合计 | 0,1,2,3,4,5,7,8,9 | **398406129132453894** | 两张组证书各消费一次 |

这没有给每一叶分别制造独立数值端点，也没有将前九项宣称为一个单独 x 截断区域。
接线先证明固定行拆分和实际积分等式，然后对两个组积分分别使用已验收上界。
其余每一项继续保留为原 `compactKernel` 的实际积分；没有从两个上界相减，
没有假设余项数值界，闭切分边界仍由既有零测度定理处理。

## 2. 固定来源与真正新增覆盖

原稿锚点仍为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
`paper/release-20261106/en/numerical-appendix.tex`（blob `428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`）；
公式锁仍为 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的 `docs/FORMULA_LOCK_1106.md`。
F031 仍消费真实四项成本 `U0 = 4/Theta + I1 + I3,c + I3,t`，本轮仅推进其中原 compact 分量。

冻结数值来源：

- 提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3`。
- 路径 `verification/p1a-line-a-20261130/evidence/F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz`。
- 档案 SHA256 `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989`。
- 内部 `trial2.json` SHA256 `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf`。
- 原树 `closed-cut-tree.json.gz` SHA256 `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31`。

原树路径是 `11306 → 11049 → 229 → 10 → 9 → 6`。
ref6 仅有下面两个原节点：

```text
ref6 = split y 17380147200 ref5 row9
ref5 = split y 12716605440 row7 row8
```

原边界分母为 `805306368000`，选定节点 XY 边界为
`[26707230720,45361397760,8053063680,26707230720]`。
三个原行的字面边界保存在 `NEXT3_SOURCE_IDENTITY.json` 和
`NEXT3_GEOMETRY_SOURCE_IDENTITY.json` 中，已从冻结 Git 档案重新读取核对。
Lean 的三个固定列表身份由 `rfl` 得到，有限原树路径身份由 ordinary `decide` 得到。

固定 DFS 首十二项是：

`0,1,2,3,4,5,7,8,9,6,10,11`。

本轮新增数值覆盖是 **IDs 7、8、9，共 3 项**；先前的六项不重复计数。
原 11308 项固定列表现有九项组数值覆盖，剩余长度为 **11299**。
整个固定分区的几何覆盖在此前已验收；本轮新增几何覆盖计为 **0**。
这些数字只属于固定 trial2 二维行账本，不能加到历史三维 SourceForest 叶数，
也不声称所选物理区域在其他历史分区中没有粗界。

## 3. 为什么可以直接复用 D10

保持原 `basePlane = ⟨153/256,0,0,-3/8⟩`。
在选定整盒上，旧 proxy 参数的最坏下界为

```text
(153/256 - 721/12800 - 849/25600)/(849/25600) - 11/8
= 94733/6792 > 10.
```

因此消费原真实函数的下列供应者：

- `thirdTailLowerFactor_difference`：实际上下参数之间的差控制。
- `antitoneOn_actualSieveGap`：把实际 gap 控制到点 10 的 gap。
- `OriginalThirdTailActualIdealSourceOnly.actual_d10_le`：已验收 D10 端点。
- `P2OriginalCompactPrimitive2DOuter.actual_kernel_le_proxy`：原实际核到原 proxy 的比较。
- `OriginalThirdBoxMomentsSourceOnly.integral_boxWeight`：原盒权重的确切质量。
- `P2OriginalCompactPrimitive2DOuter.outer_rounding_sound`：原外层向上取整规则。
- `P2OriginalCompactPrimitive2DPrefix6D10.prefix6LogWidth_values` 与
  `prefix6Inner_literal`：相同 y、z 方向的已验收整数恒等式。

本盒在 x/y 上不是对角方盒，故完整系数是 **4**。
证明在原 C 内把实际核比较到 `4 * boxWeight * gap`，
再利用该函数的非负性和可积性扩大到整盒。
所以扩大仅作用于已经证明可控的上界函数。

新工作只需一个 x 方向对数宽度和一次原外层取整：

| 数量 | 精确整数 |
|---|---:|
| x logWidth 下端 | 640400806661299866341960 |
| x logWidth 上端 | 640400806661299866342027 |
| 原 y logWidth 上端 | 1449359092365004744331574 |
| 原 gap Q80 分子 | 1053377669279429 |
| 原 reciprocal-width × gap 内层 ceil | 73575142271225136 |
| 完整整盒收费 | **186904460198046329** |

x logWidth 与最后收费使用 ordinary `decide +kernel`；y-log 与内层 ceil
直接引用此前验收定理。没有构造新筛函数点值、primitive 前缀或数值积分网格。

## 4. 实际编译、内核、依赖与归档

三个新模块的原字节首次验收全部成功：

| 模块 | strict 编译秒数 | 独立 kernel 秒数 | 结果 |
|---|---:|---:|---|
| `P2OriginalCompactPrimitive2DNext3D10` | 17.826 | 11.720 | exit 0 / exit 0 |
| `P4AOriginalCompactPrefix9Split` | 2.655 | 6.896 | exit 0 / exit 0 |
| `Prefix9Acceptance` | 2.802 | 6.914 | exit 0 / exit 0 |
| 合计 | | **48.813** | 六阶段全部通过 |

编译任务：`853aa24fd5a244359090017e394736fe` 和
`e7620724972142aeb17e3c0379ae9771`。
严格编译启用 `warningAsError=true`；内核验证是独立 `leanchecker`。
真实依赖、公理、导入身份、归档和恢复的完整验收信息如下：

实际 type/value 声明 DAG 的五个根合计 **1326 个项目节点、0 个项目 axiom**；
最终原积分上界根可达 **1324 个项目节点**，两种计数的范围不同。
全部 **19 项必要供应者可达**，包括新的三叶数值根、原六叶数值根、
已接受 y-log 与 reciprocal-width 算术、实际核比较、D10、原质量/取整、
两个原切分的路径身份和完整原积分等式。没有禁止的可达声明。
主根公理仅限于 `Classical.choice`、`Quot.sound`、`propext`；具体有限身份另见
[AXIOMS.json](AXIOMS.json)。实际边、根及指纹见 [DAG_SUMMARY.json](DAG_SUMMARY.json)
与 [VALIDATION.json](VALIDATION.json)，不是按 import 名称推算的闭包。

实际项目 imports 共 **78 个、83786992 字节**，其中 **76 个旧 pin 全部匹配、冲突0**；
新增两个主模块，另有 Acceptance 对象。三份新对象均为普通文件，共 **702528 字节**。
旧供应者重编 **0**，新数值网格任务 **0**。Lean 为 `4.33.0-rc1`，提交
`62eed1db4d67327ec8120be05f1a1b0847d74561`；mathlib 为
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，goldbach 依赖为
`09b97db5764ade1246bfb77206baa1b124760958`。本轮已实际读取这些版本并核对。

[SCOPE_AUDIT.json](SCOPE_AUDIT.json) 包含独立源码审核及 **37 项有限检查**，
覆盖固定来源、两次原切分、DFS身份、D10门控、两个32项整数对数、向上取整及覆盖边界。
主线程随后将不变源码指纹绑定到实际 strict/kernel/DAG/axiom 回执；
独立源码审查不冒充编译或恢复验收。

原样复用缓存工具提交 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`。
实际增量包包含 **44 个文件、1085082 字节未压缩内容**，有全部3份新对象、
对应源码、原始日志、声明 DAG、来源/范围审计和原缓存工具。
压缩对象分片 **480413 字节**，连同 manifest 与 SHA256SUMS 合计 **494543 字节**。
manifest SHA256 为：

```text
e43fc26368788ac462baf338a3b7ba27141de9ac92ea4f9296ba0fd80dab4b63
```

首次归档任务 `3e7a2c67e7684f1dba318213a4480205` 在工具要求项目控制文件时停止，
原始失败回执保存在 [BACKUP_ATTEMPT1.json](BACKUP_ATTEMPT1.json)。
从父轮已验收包复制并核对完全相同的 `lean-toolchain`、`lakefile.toml`、
`lake-manifest.json` 后，任务 `fc071fd59a984af7a191c1887cb9e0c8` 完成归档与恢复。
控制文件身份见 [CONTROL_IDENTITY.json](CONTROL_IDENTITY.json)；Lean 证明源码和对象没有改动。

恢复目录 `/workspace/f031-prefix9-restore-20261208.8lxilln9` 的实际结果如下：

| 恢复阶段 | exit | 秒 |
|---|---:|---:|
| 原缓存工具恢复 | 0 | 0.320 |
| 恢复目录实际导入最终消费者 | 0 | 11.850 |
| 恢复后三叶数值对象独立内核 | 0 | 12.602 |
| 恢复后九项消费者对象独立内核 | 0 | 6.928 |
| 恢复后 Acceptance 对象独立内核 | 0 | 7.627 |

3份新对象在恢复目录中都是实际普通文件，全部对象哈希匹配；
**78 个实际项目 imports 全部匹配**，其中借用76个已接受旧对象。
这是经过实际恢复/导入/内核验证的增量包，完整 Lean/Mathlib/项目环境需要原匹配依赖。
完整命令、日志和借用范围见 [CHECKPOINT.json](CHECKPOINT.json)；
实际包见 [bundle/](bundle/)，清单见 [ARCHIVE.json](ARCHIVE.json)。
接收端校验与原缓存工具字节检查见 [TRANSFER_VALIDATION.json](TRANSFER_VALIDATION.json)。
`ARCHIVE_VERIFIED` 是归档字节校验，不能单独替代上述 Lean 与内核证据。

源码、验收回执和实际对象包随本轮 A 分支证据提交保存。
**GitHub Release 未上传**：当前连接器仍只有 Release 读取接口，没有资产上传接口。
本轮对象通过 Git 保存，不能称为 Release 资产；能力记录见
[RELEASE_CAPABILITY.json](RELEASE_CAPABILITY.json)。

`PRECHECK.md`、`NEXT3_SOURCE_IDENTITY.json`、`NEXT3_GEOMETRY_SOURCE_IDENTITY.json`
中的 candidate / 未编译字段记录它们的生成时点，作为原始审计记录保留。
当前验收状态以本 README 及本轮 `VALIDATION.json`、归档/恢复记录为准；
不会通过修改历史标签来替代实际验收。

## 5. 数值改善的确切解释

原 trial2 三叶候选费用和为 `460299800776520905/2^80`。
本轮新证书较该候选收费减少 `273395340578474576/2^80`。
这里比较的是旧候选收费与新实际组界，旧候选的其他全部积分端点仍有独立验收义务。

若其余原 trial2 候选费用和原 G1–G4 条件标量账本均保持原样，则：

- 完整条件候选为 `144429643725497388250466/2^80`，约 `0.11946940116767248`。
- 原条件裕量为
  `673874701425610417922417401987034485481219/147591355096220122794678061909935321513984000000`，
  约 `4.565814176489451e-6`。

这些计算用精确有理数完成；解释用小数不参与证书。
**这仍未证明剩余 11299 项的总上界，也未证明原 G1–G4 的完整实际增益端点。**
`NUMERICAL_SCREEN.json` 明确保留该条件性，不能据此关闭 F031/F037。

## 6. 复用成本比较与本轮停止边界

先从原固定树的有理边界筛选了可直接复用现成 D10 的节点，再比较必要消费接线成本。
选定 ref6 的原因是它紧接已接受前缀，只需两个原 y 切分即可连接 `drop6` 到 `drop9`。

| 路线 | 尚未支付的必要工作 | 本轮决定 |
|---|---|---|
| 原 ref6 + 现成 D10 | 一个具体数值根、两个原切分的三叶接线、实际验收/归档 | 完成本轮选定目标 |
| 原 ref14 / ref232 + 同一 D10 | 分别为原5叶、4叶组，但还需非当前前缀的接线 | 仅作候选比较，未实现、未计覆盖 |
| 旧 16384 primitive 机械续跑 | 154624 原积分区间及收费/汇总，原缓存恢复仍需核实 | 维持既有 HOLD |
| 细点表 + cross2048 | 精确缓存恢复、20480 区间、原查询/收费及消费者验收 | 维持既有候选，无批量启动 |
| 旧三维森林端点 | 原对象恢复、不同分区之间的区域与费用接线 | 保留全部历史证明，本轮无需迁移 |

接受当前小块无需新数学函数估计，新增工作集中于同一原核上的 D10 实例化和真实消费者。
本轮实测验收耗时见上一节；没有把缓存复用算为新证明覆盖。

下一个 DFS 项是原 **source row6**，其对角上界为 `2291/51200`。
同一粗 D10 门控给出的旧参数下界为

`182943/18328 = 10 - 337/18328 < 10`。

这界定了直接沿用当前证明模板的停止点。
本轮没有实现 row6、D9/D8 或新网格，也不推断其余所有原行均不能复用 D10。

## 7. 四个实际成本消费者的对象恢复状态

本轮独立进行了有界只读恢复检查，详见 [FOUR_COST_RECOVERY.md](FOUR_COST_RECOVERY.md)。
原已验收消费者保持为：

`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`。

该根的历史 strict、kernel 和公理记录仍保留，未被重新判作数学缺口。
已知 `actualCompactThird` 与当前 `originalCompactThirdCorrection` 定义一致，
兼容导入恢复后需要的是小型不等式消费接线。

恢复检查没有找回新对象：

- 发布的 GitHub Release 元数据仅见 G19 checkpoint；其小型源引导清单的252模块
  未列出待恢复的五个 wrapper 和四个边界模块。
  没有下载/枚举约3 GB大档案，不能据此断言其中不存在任何附带副本。
- 一个此前配置的私有编译器单次 `system_info` 返回连接不可用（429）。
  这说明该次连接不可用，不能推出宿主机没有对象。
- 未重试已终止的 P1 连接，没有广域扫描、历史闭包重建或 G19 修改。

本轮该恢复子任务新增 `.olean` 为 **0**，新增数学覆盖为 **0**；
四成本的本轮完整消费集成仍 OPEN。它与本轮已成功验收的固定三叶数值进展分别记录。

## 8. Terminal delta

| 项目 | 本轮结果 |
|---|---|
| 活动阶段 / 根 | S1 `b=3/4` / A 的 F037-S1；当前推进 F031 原 compact 第三积分 |
| 具体目标 | 原 ref6 的真实积分端点，以及原固定 DFS 前九项消费接线 |
| 真实消费者 | `originalCompactThird_le_prefix9_add_fixed_dfs_drop9`；后续原四个实际成本根 |
| 轮前缺项 | 前六项已接受；11302项实际积分待数值控制；真实增益、两独立误差和密度组装仍有义务 |
| 已接受供应者复用 | 原 D10、gap 单调性、原核比较、原盒质量/取整、prefix6已验收算术、完整固定分区 |
| 本轮必要进展 | 一张三叶实际数值证书；两个原切分与固定列表身份；实际余项精确拆分；最终原积分不等式 |
| 新增有限覆盖 | 固定2D账本 IDs7,8,9，共3项；旧6项不重复计数；新增几何覆盖0 |
| 轮后缺项 | **11299项实际积分**的数值控制；四成本兼容对象恢复/接线；真实增益、双误差和最终密度组装 |
| 原 F / S1 新闭合 | **0 / 0** |
| F031 / F037 状态 | **OPEN / OPEN** |
| 下一不可省动作 | 对下一实际未付输入做供应者/门控复用审核；当前 row6 的 D10 粗门控不足，不能按本模板直接批量续跑 |

S2 延后范围、原1106公式和所有历史验收凭据继续保留。本轮没有 B/C 或 G19 的证明、缓存或任务改动。
