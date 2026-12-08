# F031：原前六叶 D10 合并数值界与实际 DFS 余域接线已验收

日期：2026-12-08（Asia/Shanghai）。主线 A / F031，活动阶段仍为 S1 `b=3/4`。
本轮父提交：`8eed98af345260b9611eefbd987a2a4b532d1a34`，
工作分支：`codex/p1a-line-a-20261130`。

**本轮四个具体根已通过严格编译、独立内核、公理及实际声明 type/value DAG 验收。**
新增 **1 份合并数值证书**，覆盖原 trial2 rows **0–5** 的完整原子树 ref4；
其中新进入当前二维数值账本的 ID 为 **1–5，共 5 个**，既有 row0 不重复计数。
原 compact 积分现已接成该合并上界加 **11,302 项剩余实际积分**。
新闭合原 F / S1 终端为 **0 / 0**；F031、F037 仍 **OPEN**。

这是一份覆盖六叶并集的合并证书，不是五个或六个独立逐叶数值端点。
其覆盖数只按当前固定 trial2 / DFS ID 统计，不与旧三维 SourceForest 的叶数合并。
当前验收状态以 [VALIDATION.json](VALIDATION.json) 及所绑定源码/对象为准。
[PRECHECK.md](PRECHECK.md)、[NUMERICAL_SCREEN.json](NUMERICAL_SCREEN.json)
和数值源码内的候选注释保留了验收前的原字节与证据层级，不被改写成历史上已经通过。

## 1. 同一实际域、核及原子树

冻结稿仍为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`
的 `paper/release-20261106/en/numerical-appendix.tex`（blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`）；公式锁仍为
`short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的 `docs/FORMULA_LOCK_1106.md`。
F031 的真实四项成本是 `U0 = 4/Theta + I1 + I3,c + I3,t`；本轮仅推进其中同一实际
compact 分量，保留其他分量、完整余域和两份独立误差义务。

沿用原 `OriginalThirdCompactPartitionSourceOnly.compactRegion`，记为 C；
沿用原 `compactKernel`，不改变原 old-cube 门、z 截点、坐标顺序或筛函数。
本轮只消费原二叉见证的 ref4 子树。其原路径为
`11306 → 11049 → 229 → 10 → 4`，DFS 叶正好是原 rows 0、1、2、3、4、5。

取

```text
q = 26707230720 / 805306368000 = 849/25600,
prefix6 = ⟨1/100,q,1/100,q,1/100,q⟩.
```

原 C 已有 `1/100 ≤ z ≤ y ≤ x`，所以其共同区域精确满足

```text
leafRegion prefix6 = C ∩ {t | t 0 ≤ q}.
```

余域定义仍保留完整原 C：

```lean
def prefix6RemainderRegion : Set Point :=
  compactRegion ∩ {t : Point | (849 / 25600 : ℝ) ≤ t 0}
```

闭分割在公共面的重叠由已有零测度证明处理；不声称两个闭集合严格不交。
原 ref4、整数坐标、固定 trial2 与已验收完整分区源码的来源核对见
[PREFIX6_SOURCE_IDENTITY.json](PREFIX6_SOURCE_IDENTITY.json)。该文件是来源审计，
Lean 的具体路径、区域及积分结论另由本轮编译对象提供。

## 2. 四个实际验收根

数值根位于 `ImbalancedChen.P2OriginalCompactPrimitive2DPrefix6D10`；
其余三个验收根位于 `ImbalancedChen.P4AOriginalCompactPrefix6Split`。
`q80 z = (z : ℝ)/(2 : ℝ)^80`。

### 原六叶并集的数值上界

```lean
originalPrefix6_numeric :
  (∫ t in leafRegion prefix6, compactKernel t) ≤
    q80 211501668934407565
```

### 同一区域对应固定列表的前六项

```lean
prefix6Integral_eq_fixed_dfs_take6 :
  (∫ t in leafRegion prefix6, compactKernel t) =
    ((fixedRows.take 6).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

### 实际剩余域对应固定列表的其余项

```lean
prefix6Remainder_eq_fixed_dfs_drop6 :
  (∫ t in prefix6RemainderRegion, compactKernel t) =
    ((fixedRows.drop 6).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

### 原 compact 实际量的具体消费者

```lean
originalCompactThird_le_prefix6_add_fixed_dfs_drop6 :
  originalCompactThirdCorrection ≤ q80 211501668934407565 +
    ((fixedRows.drop 6).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

实际完整分区供应者复用上一轮
`P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals`。
`fixedRows_take6` 只归约原左脊和前六个列表构造子；`prefix6_pathBounds` 检查原六叶有限树。
`fixedRows_drop6_length` 已证明剩余长度为 **11,302**。
先建立精确积分等式，再代入合并数值界；余域等式通过消去同一个实际前缀积分得到。
没有相减两个积分上界，也没有把未验收的余域上界作为前提。

源码分别见 [P2OriginalCompactPrimitive2DPrefix6D10.lean](P2OriginalCompactPrimitive2DPrefix6D10.lean)
和 [P4AOriginalCompactPrefix6Split.lean](P4AOriginalCompactPrefix6Split.lean)。

## 3. 数值供应者复用与范围停止点

原 `basePlane = ⟨153/256,0,0,-3/8⟩` 在完整对角盒 `[1/100,q]^3` 上给出

```text
proxyOld ≥ (153/256-2q)/q-11/8 = 33159/2264 > 10.
```

因此直接复用 `thirdTailLowerFactor_difference`、`antitoneOn_actualSieveGap` 和
`OriginalThirdTailActualIdealSourceOnly.actual_d10_le`，再使用原盒质量、
`diagonal_half_proxy_sound` 以及 `outer_rounding_sound`。
本轮不重新认证旧筛函数点值表，不生成新的 primitive 积分网格。

| 实际有限量 | 已验收整数 |
|---|---:|
| `logWidth (1/100) (849/25600)` 下端 | 1449359092365004744331442 |
| 同一 logWidth 上端 | 1449359092365004744331574 |
| 已有 D10 的 Q80 差上界 | 1053377669279429 |
| 内层向上取整 | 73575142271225136 |
| 对角半盒及外层向上取整 | **211501668934407565** |

最后的实际积分界约为 `1.749500800651509e-7`。
停止检验中的 row6 指**原自然行 ID 6**，并不是第七个 DFS 项。
既有 DFS 前十二个 ID 是 `0,1,2,3,4,5,7,8,9,6,10,11`。
自然行 ID 6 对应的更大对角叶，其截点为 `2291/51200`；
同一 basePlane 的旧参数下界为 `182943/18328 < 10`。
这只说明不能直接把当前整体 D10 证明扩大到该对角叶或其截点，
不说明其余全部叶都无法使用 D10。本轮范围止于原 ref4，没有扩到该自然行或另开新网格。

## 4. 条件全域筛算保持候选层级

原 trial2 前六叶候选收费和为 `501097642015831479`。
先将既有 leaf0 端点换入后的候选和为 `455735141228167873`。
本轮合并界分别减少 `289595973081423914` 与 `244233472293760308` 个 Q80 单位。

如果其余 trial2 候选收费、原 G1–G4 标量账本等条件保持原样，完整候选上界变为

```text
144429917120837966725042 / 2^80 ≈ 0.11946962731499777,
原 G1–G4 条件裕量 ≈ 4.339666851200605e-6.
```

这些数值仅用于剩余成本与预算筛选。其余 **11,302 项实际积分尚未由本轮提供充分数值上界**；
本轮也没有验收 G1–G4 的完整实际端点或整体 F031 数值终端。
[NUMERICAL_SCREEN.json](NUMERICAL_SCREEN.json) 保留原候选收费、精确 Fraction 比较、
输入指纹及 row6 停止检验，不把全域条件试算标为 Lean 已证结果。

## 5. 实际编译、内核与声明审计

六个定向阶段全部 exit 0，累计 **65.575 秒**：

| 模块 / 阶段 | 严格编译（秒） | 独立内核（秒） |
|---|---:|---:|
| `P2OriginalCompactPrimitive2DPrefix6D10` | 16.646 | 11.451 |
| `P4AOriginalCompactPrefix6Split` | 16.820 | 10.828 |
| `Prefix6Acceptance` | 3.014 | 6.816 |

所有严格编译使用 `-DwarningAsError=true`，完整命令、日志指纹、任务 ID、
源/对象绑定与实际资源观测见 [VALIDATION.json](VALIDATION.json)。
数值阶段任务为 `7add22fae2ec4f16ba6e988937c1eb86`；
接线及验收任务为 `734d6c3e9c8648ab877f66c0460b58f6`。
首次导入尝试另以 `a1acb16a6a2b4cc99ddaa46758085be0` 留档：
它在旧依赖对象尚未链接入新 overlay 时止于导入阶段，不计作已通过的证明验收。
修正依赖对象定位后复用原对象，旧供应者重编次数为 **0**。

四根合并的实际 type/value DAG 包含 **1,299 个项目节点、0 个项目 axiom**。
最终上界根可达的项目节点为 **1,293**，两者统计范围不同。
全部 **13 项必要依赖检查均为 true**，包括新数值根、前六行/路径身份、
全域积分恒等式、原整数分区供应者、D10、gap 反单调性、原盒质量及对角/取整定理。
这些结果来自实际编译声明的 type/value 边，不由 import 名称或源码行数推算。

四个主根的实际公理均仅为 `Classical.choice`、`Quot.sound`、`propext`；
有限 `prefix6_pathBounds` 的实际公理仅为 `propext`。
DAG 未发现禁止的可达声明。本轮没有增加 axiom、sorry、admit、native_decide 或 unsafe。

实际项目 imports 共 **76 个、83,087,936 字节**：
**74 个旧 pin 全部匹配、冲突 0**，另有 2 个新主模块。
Acceptance 另产生一个实际对象，所以新编译对象总数为 **3**，共 **704,056 字节**。
所有 3 个对象均为实际普通文件，其逐项身份见 `VALIDATION.json` 的 `new_objects`。

## 6. 四项实际成本的缓存边界仍开放

原实际消费者
`P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`
已有历史验收，`actualCompactThird` 按定义就是本轮 `originalCompactThirdCorrection`。
本轮完成的是 compact 数值块与 DFS 实际积分消费，不宣称已 fresh replay 四项成本根。

有界缓存检查仍未找到四个直接边界模块的匹配实际对象：

- `P4ASameRhoCompact`
- `P2FirstIntegralSeries`
- `P4AAll22AdditionalActualSuppliers`
- `P2OriginalFirstIntegralEndpoint`

P1 连接本轮不可用；对象缺失结论限定于实际检查的缓存目录，不能扩展为整个用户环境都无副本。
源码/历史对象身份与检查入口见 [FOUR_COST_FRONTIER.md](FOUR_COST_FRONTIER.md)。
该文件内保留了上一 leaf0 接线的最小文本，仍属于未编译工程前沿，
并非本轮 prefix6 的新验收根。既有四项成本历史验收不会因当前缓存缺失而回退。
没有恢复 imports 时，不把它改写成数学假设，也不扩大到旧全闭包重建。

## 7. 实际对象备份、恢复与发布

原样复用缓存工具提交 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`。
实际增量归档含 **34 个文件、1,296,192 字节未压缩内容**，包括 3 个新编译对象、
对应源码、原始编译日志、实际声明 DAG、固定来源和缓存工具。压缩对象分片为
484,666 字节；连同 manifest、SHA256SUMS 共 **496,104 字节**。

manifest SHA256：

```text
dcca8dab0ccb82549a29e7deb405a75c6e2ccc295bbf3cf72374dc03c2701a6e
```

实际文件见 [bundle/](bundle/)，内容清单见 [ARCHIVE.json](ARCHIVE.json)。
从编译环境传输后的 16 个导出成员均通过逐文件 SHA256 核对；接收端再次调用原缓存工具，
得到 `ARCHIVE_VERIFIED`。此检查验证归档字节，Lean 与内核证据分别见
[VALIDATION.json](VALIDATION.json) 和 [CHECKPOINT.json](CHECKPOINT.json)。
传输与整包校验记录见 [TRANSFER_VALIDATION.json](TRANSFER_VALIDATION.json)。

恢复任务 `671d7f5628284a4f904d1647c5329e05` 使用新目录
`/workspace/f031-prefix6-restore-20261208.w6qdlw12`：

| 恢复阶段 | 结果 | 秒 |
|---|---|---:|
| 原缓存工具恢复 | exit 0；安装 31 个文件、复用 3 个控制文件 | 0.290 |
| 恢复目录实际导入 | exit 0 | 16.833 |
| 数值对象独立内核 | exit 0 | 11.107 |
| 几何及整体消费者对象独立内核 | exit 0 | 6.817 |
| Acceptance 对象独立内核 | exit 0 | 6.689 |

3 个新对象均在恢复目录成为实际普通文件，SHA256 全部与验收对象一致；
全部 76 个实际项目 imports 的对象指纹匹配。恢复继续借用已经匹配的 **74 个旧对象**；
本包是通过实际恢复验证的增量包，不是完整独立 Lean/Mathlib/项目环境。
旧完整分区对象沿用父提交 `8eed98a` 的归档，本轮没有重复重编或重新打包它。
缓存配置为 [cache-profile.json](cache-profile.json)，实际恢复命令及借用范围见 CHECKPOINT。
`postprocess_at_run.py` 保留现场审计脚本及工作目录，供审查；不把它表述为跨环境通用 CLI。

源码、验收回执和实际对象包均在本目录，随授权的 A 分支证据提交保存。
**GitHub Release 尚未上传。** 当前工具清单仍只有 Release 读取能力；此前同环境的检查表明
Slava 没有 gh，本地 gh 未认证。沿用该能力记录，不把 Git 归档称为 Release 资产。
详见 [RELEASE_CAPABILITY.json](RELEASE_CAPABILITY.json)。

独立范围审查见 [SCOPE_AUDIT.json](SCOPE_AUDIT.json)：固定来源、同一域/核、6叶合并证书、
5个新增固定 ID、完整剩余积分和 row6 的有限停止解释均已核对。

## 8. 最小剩余成本决策与终端 delta

| 路线 | 尚未支付的必要工作 | 本轮选择 |
|---|---|---|
| 原 16384 primitive 机械续跑 | 154624 旧未完成积分区间、外层收费/汇总和缓存适配 | 保持既有 HOLD，未启动 |
| 已有细表配 cross2048 | 旧对象恢复、必要查询适配、20480 积分区间及实际叶验证 | 保留已有候选，本轮不批量排队 |
| 旧三维森林端点复用 | 相同实际域/核关系、不同分区适配、匹配对象恢复及预算核对 | 保留已有证据，不与二维叶数相加 |
| 原 ref4 加现成 D10 | 一个实际合并数值根、固定 DFS 前缀/余域接线及定向验收 | 本轮完成上述 65.575 秒六阶段验收 |

原数学域和预算保持冻结，选择依据是可复用供应者已存在及该实际消费者的剩余成本。
没有为了第一阶段另造较弱 F031、通用分区框架或替代系数。

| 字段 | 本轮结果 |
|---|---|
| 活动阶段 / 根 | A，S1 `b=3/4`；F031 实际成本，服务 F037 真实密度 |
| 本轮目标 | 原 ref4 前六叶并集的充分上界，接入已验收完整固定 DFS 积分和 |
| 轮前缺口 | 前六叶的合并实际数值界；其 take6/drop6 与实际余域接线；其余余域充分数值上界；四项成本 imports |
| 复用已验收供应者 | D10、原 gap 性质、物理质量、对角半盒、log/取整、完整原分区及实际积分恒等式 |
| 已验收必要进展 | 4 个具体根，包含 1 个合并数值证书及 3 个实际消费者根 |
| 合并证书覆盖 | 原 trial2 rows 0–5；不宣称逐叶独立端点 |
| 新进入本二维数值账本的 ID | **1–5，共 5 个**；row0 不重复计数 |
| 剩余实际积分 | **11,302 项**，仍完整保留 |
| 新网格任务 / 旧供应者重编 | **0 / 0** |
| 新闭合原 F / S1 终端 | **0 / 0** |
| F031 / F037 | **OPEN / OPEN** |
| 验收后缺口 | 剩余真实余域的充分定向数值上界；四项实际成本 imports 的恢复及消费验收；所选真实增益、独立误差与密度组装 |
| 下一必要动作 | 在同一冻结对象上选择下一项充分供应者，或恢复四项成本所缺的精确缓存边界；不机械扩展当前 D10 门槛 |

本轮没有修改 1106 原公式、S1/S2 数学目标、两份独立误差或外部输入边界，
没有修改 B/C 或 G19 的源码、缓存及运行任务。
