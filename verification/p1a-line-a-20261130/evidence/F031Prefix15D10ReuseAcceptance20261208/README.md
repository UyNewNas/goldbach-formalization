# A/F031：原 ID53 的 D10 算术复用与 prefix15

日期：2026-12-08（Asia/Shanghai）。当前状态：**STRICT_KERNEL_AXIOM_DAG_ACCEPTED / DELTA_RESTORE_PASS / TRANSPORT_VERIFIED**。
本轮基线为 `8148526b703b8caae6280911f9c9724b153d6d3d`，授权分支为
`codex/p1a-line-a-20261130`；只推进原固定 DFS 下一项 **source ID53**。

本轮基线为已接受的 [prefix14](../F031Prefix14D10ReuseAcceptance20261208/README.md)。
本轮数值源码与原消费者只补 ID53 的实际积分上界；首次严格编译、独立内核、实际声明 DAG 与公理审计均已通过。
三个新普通对象已归档并在新目录恢复，实际导入及三次独立内核复验全部通过；导出58个成员的字节和 SHA 已逐项核准。
本轮是借用既有导入的增量恢复，完整独立环境边界仍为 false。提交身份以本证据目录的 Git 历史为准。

## 1. 范围与实际终端

活动阶段仍为 S1 `b=3/4`，目标服务原 F031 的四项基础成本
`U0 = 4/Theta + I1 + I3,c + I3,t`，再供原 F037 的同一实际物理上筛密度。
原1106、S2 `b=0.74816865`、原核、参数、排序、截点和两份独立误差保持冻结。

基线真实消费者是
`ImbalancedChen.P4AOriginalCompactPrefix14Split.originalCompactThird_le_prefix14_add_fixed_dfs_drop14`，
其已接受结论保留了余下11294项**实际积分**。本轮已核直接消费者为
`ImbalancedChen.P4AOriginalCompactPrefix15Split.originalCompactThird_le_prefix15_add_fixed_dfs_drop15`：

```lean
originalCompactThirdCorrection ≤ q80 2306537186517263442 +
  ((fixedRows.drop 15).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

| 项目 | 本轮前已接受 | 本轮 strict/kernel/DAG 已核 |
|---|---:|---:|
| 原 DFS 已覆盖 ID 数 | 14 | 15 |
| 已消费的两组及单叶数值贡献 | 7 | 8 |
| 实际余积分数 | 11294 | 11293 |
| prefix 的 Q80 分子 | 2242034539621605914 | 2306537186517263442 |

唯一新增 ID 为 `[53]`。此前顺序
`[0,1,2,3,4,5,7,8,9,6,10,11,17,13]` 保留，只在末尾追加53。
旧覆盖不重计，新增几何覆盖和新分区均为0；原 F 与 S1 根闭合仍为 **0 / 0**，
F031/F037 仍 OPEN。下一原 ID14 只作身份交接，本轮没有筛查它的域、门值或收费。

## 2. 原来源与物理域

冻结候选 archive 提交为 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3`。
`trial2.json` 的 SHA256 为
`32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf`；
原 producer `certify_compact_2d.py` 的 SHA256 为
`fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c`。
原稿锚点仍为 `chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`
的 `paper/release-20261106/en/numerical-appendix.tex`。

原 ID53 行为

```text
[64015564800,82669731840,12716605440,17380147200,"73275882127163979",2]
```

共同坐标分母805306368000，DFS零基位置14，原路径为
`11306→11049→229→228→20→14→12→11→-54`。
冻结 archive 的此行、解码缓存和原路径字面边界一致，raw 与 normalized 相同。
物理包围盒为

```lean
row53 = ⟨407/5120,657/6400,1617/102400,221/10240,1/100,221/10240⟩
```

原 `zcore=1617/102400`、`zmax=221/10240`；producer 的单条 hull 在既有 zcore
处分成 core/fringe 两段，两段均为 `basePlane=(153/256,0,0,-3/8)`。
本轮 D10 常数界在整盒上充分，积分证明无需消费该内部切分，也没有新增切面。

实际域仍为 `compactRegion ∩ Icc (lower row53) (upperPoint row53)`。
由于 `zmax>y0`，整盒有违反 `z≤y` 的点，不能把整盒当作实际叶。
真实有序核保留系数 **4**；原行末尾的2表示分段数，不是核系数。
`leaf_eq_slab` 只用于识别同一实际叶，随后将非负 majorant 扩到完整物理盒。
冻结几何和来源细节见 [ROW53_GEOMETRY_PRECHECK.json](ROW53_GEOMETRY_PRECHECK.json)。

## 3. 现成供应者与固定数值证明

直接消费现有 `OriginalThirdTailActualIdealSourceOnly.actual_d10_le`，
原 leaf0 的 `tailInner_literal`、`tailLeaf_literal` 与 `logWidth_values`，
`P2OriginalCompactPrimitive2DOuter.actual_kernel_le_proxy`、`outer_rounding_sound`，
以及原 `integral_boxWeight`、`boxMass_pos` 和实际核可积性。
`proxy_arguments` 的真实 owner 为 `P2OriginalCompactPrimitive2DFringe`，
已根据当前实际 DAG 的 `node.module` 核准。

本叶重新检查的侧条件为：

| 条件 | 精确值 |
|---|---|
| `A0 / C0` | `24239/51200` / `−11/8` |
| 原参数整盒下界 | `181757/8840≥10` |
| basePlane 上界 | `3801/6400≤299/500` |
| x 比值 | `2628/2035≤1617/1024` |
| y 比值 | `2210/1617≤1617/1024` |
| 倒数 z 宽度 `W53` | `11860/221` |
| 旧宽度 `W0` | `59300/1617` |
| `2W0−W53` | `7032980/357357>0` |

令 `L0=log(1617/1024)`，旧 D10 的 Q80 上界为
`G=1053377669279429/2^80`，旧内层整数为 `I0=38630362268565331`，
旧外层整数为 `N0=16125661723914382`。
现成证明提供 `W0*G≤q80 I0` 及 `2*L0²*q80 I0≤q80 N0`。
本叶两个固定 log 单调比较及宽度比较给出

```text
实际 I53 ≤ 4*Lx53*Ly53*W53*G
         ≤ 8*L0²*q80 I0
          = 4*(2*L0²*q80 I0)
         ≤ 4*q80 N0
          = q80 64502646895657528。
```

这里的实际核系数4、宽度倍率2和旧辅助 outer 的对角系数2具有不同作用，均保留原意义。
旧 leaf0 只供应已验收的解析标量与取整；`originalLeaf0_numeric`、
`originalRow17_numeric`、`originalRow13_numeric` 都不作为 ID53 的几何覆盖或实际积分供应者。

新源码只公开 `row53`、`row53_region`、`originalRow53_numeric`。
统一声明名字后，与本轮基线已验收 row13 证明的差异仅为此原行的 x 两界和范围说明；
所需 cap/gate、比值比较由本叶字面数据重新核证。
没有新增 gap 端点、log值、innerceil、outerceil、OpenPrivate alias 或公共任意 Rect 框架。
所有旧供应者对象直接引用既有 pin，不将复用计成新数学。

源码及冻结身份：

- [P2OriginalCompactPrimitive2DRow53D10.lean](P2OriginalCompactPrimitive2DRow53D10.lean)：11059 B，SHA256 `7889a19788d491400a332dfd2eb2caa12ca35b6bb9e3e6097f33d3a955bc29d5`。
- [ROW53_SOURCE_IDENTITY.json](ROW53_SOURCE_IDENTITY.json)：8969 B，SHA256 `b98abd3ff50ebd2f44396488eacab8f9f8f1b728ad01ea07c59154612dc3c9b8`。
- [ROW53_REUSE_SCREEN.json](ROW53_REUSE_SCREEN.json)：28530 B，SHA256 `83ea655a4dfca18749aa2d03f13c6a0789f41aa9f56c1f527d8d48c0be2da1f0`。此文件保留准入前筛查快照；后续正式准入由 [PRECHECK.md](PRECHECK.md) 和源码身份记录绑定。

## 4. 成本选择与条件预算

只比较本叶三条路线：整叶 D10 加旧 scalar majorant；原两个 z 段各自使用 D10；
原 core/fringe primitive 保存收费。选定第一条，只需固定域适配与原消费者接线。
第二条给同一充分界却多付分段和求和接线；第三条的保存整数虽通过条件预算，
但尚缺实际 reader/query/primitive 数值身份，兼容恢复与总验证成本仍未知。
完整比较见 [COST_FRONTIER.md](COST_FRONTIER.md)。

同一 D10 路线中，`W53≤(3/2)W0` 的有限算术也成立，可以导出3倍旧 outer。
本轮选择已经充分的2倍宽、4倍旧 outer，以沿用已验收的代数接线。
该更紧标量没有数学失败，不新增第四路线，也没有开发它的证明。

累计账本包含已接受的全部十四项替换：

| 项目 | Q80 分子 |
|---|---:|
| 原前十四项候选和 | 1325610480023867787 |
| 已接受 prefix14 | 2242034539621605914 |
| 累计替换差额 | 916424059597738127 |
| 当前条件 whole | 144431123140870645887083 |
| ID53 原候选收费 | 73275882127163979 |
| 本轮选定收费 | 64502646895657528 |
| 本轮差额 | −8773235231506451 |
| 已核 prefix15 | 2306537186517263442 |
| 替换后的条件 whole | 144431114367635414380632 |

严格允许的本叶最大替换整数为 `4113591154390130063`。
本轮选择通过，替换后的条件余量为

```text
494331786143951907930490086981332341481219 /
147591355096220122794678061909935321513984000000
≈ 3.3493275119107025e−6。
```

这一预算仍依赖其余候选收费及原 G1–G4 条件输入；它没有认证实际余项或 G 端点。
本轮实际数值根已通过 strict/kernel/DAG；有限筛算本身仍不能充当实际余项或 G 端点的验收。

四成本兼容对象、九模块缺失恢复和 Release 通道沿用已记录的边界，本轮不重探。
既有证明与对象是否可以恢复分别记账；借用对象不能称为独立完整环境。
这一单叶适配也不是全域最优成本证明，后续行须另行复评，不能机械复制本轮方案。

## 5. 实际验证、DAG、归档与发布

### Strict / kernel 与普通对象

首次任务 `cd897c0bbf0c4d27b4233a21a4b3fafb` 的六个阶段均通过，退出码均为0。
源码未修补，Lean失败数为0；setup 首次成功。
工作目录为 `/workspace/f031-row53-d10-20261208.w64z6yqh`。
实际结果见 [VALIDATION.json](VALIDATION.json) 与
[NEW_OBJECT_IDENTITIES.json](NEW_OBJECT_IDENTITIES.json)。

| 模块 | strict 秒 | kernel 秒 | 普通对象字节 |
|---|---:|---:|---:|
| `P2OriginalCompactPrimitive2DRow53D10` | 36.322 | 19.892 | 630208 |
| `P4AOriginalCompactPrefix15Split` | 8.819 | 8.627 | 178728 |
| `Prefix15Acceptance` | 8.169 | 8.482 | 3472 |
| 合计 | 53.310 | 37.001 | 812408 |

六阶段合计 **90.311秒**，仅为本轮实际阶段观测，不对冷热缓存、代数耗时或全域工期作归因或外推。
三个普通对象的 SHA256 分别为：

| 模块 | 对象 SHA256 |
|---|---|
| `P2OriginalCompactPrimitive2DRow53D10` | `df77aaf8214004806794ab25d8d1b77bc4b69332ebd0ff72f9c61ae79d72ec95` |
| `P4AOriginalCompactPrefix15Split` | `cfb820c4a45643eceb4dd8fc6353ce82a517b73a0fede4355d6c7f40833d216e` |
| `Prefix15Acceptance` | `4056e2e07287ace245eb30add6b3c4cd2625a267dac9351d06de134b7c7df18b` |

工具链为 Lean `4.33.0-rc1`，编译器提交 `62eed1db4d67327ec8120be05f1a1b0847d74561`；
mathlib 为 `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，既有 goldbach 依赖为
`09b97db5764ade1246bfb77206baa1b124760958`，没有升级或重建旧供应者。

### 实际声明 DAG 与源码绑定

后处理任务 `1005862e10ac4defab34693796913574` 成功。
[DAG_SUMMARY.json](DAG_SUMMARY.json) 给出 **1491个项目节点**，
完整上界闭包 **1471个节点**，新数值闭包 **563个节点**；新数值根要求的 **18项依赖全部可达**。
五个独立根为新实际数值界、原 drop14 单项切片等式、八份贡献的 take15 等式、
原完整积分等式和完整上界。

新数值闭包中没有 `originalLeaf0_numeric`、`originalRow17_numeric` 或 `originalRow13_numeric`。
完整消费者继续合法消费此前 prefix14，负向检查没有误施加到包含旧贡献的完整闭包。
项目公理和禁止依赖均为空；[AXIOMS.json](AXIOMS.json) 中五根仅依赖
`Classical.choice`、`Quot.sound`、`propext`。
实际90个项目导入共88546440 B，88个旧对象与既有 pin 精确匹配，详见
[IMPORT_IDENTITY.json](IMPORT_IDENTITY.json)。

[declaration-dag.json.gz](declaration-dag.json.gz) 为193624 B，SHA256
`8ffe76af27bde6a20b812fc65a7705c9f9dd075e713ab6811aaefc6d968af91b`。

独立源码审查 [SCOPE_AUDIT.json](SCOPE_AUDIT.json) 为27402 B，SHA256
`9bcfa7ecaab4c1c2f24958115b1943f14b270332d1447a03ae690d91eb266a38`；
[COST_FRONTIER.md](COST_FRONTIER.md) 为14135 B，SHA256
`65d5367c3c5c6904bc144f67d4d39bc169a3c71e648f52e2bfdce694f8529243`。
二者原冻结字节保持不变。历史 source-only 的 pending 字段由独立
[SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json) 补上实际证据连接，
没有回写历史审查状态。该绑定为12176 B，SHA256
`7983841dd485de99d1a20528bc23d98029fe2083931252d200799e2d7fe483e4`，
确认实际源码/普通对象、六个成功阶段、DAG、公理、导入和全部固定适配相符。

### 增量归档与新目录恢复

绑定和恢复任务 `6b94975a0a0c4ecab06a6bc97114fa30` 完成。
[CHECKPOINT.json](CHECKPOINT.json) 的实际状态为
`DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS`。
使用既有缓存工具提交 `aa43d92eeedb77234f4ab1a4be7aad9dab27341e`，
归档51个文件、未压缩1457901 B，三个归档资产合计635839 B。

| 资产 | 字节 | SHA256 |
|---|---:|---|
| [SHA256SUMS](bundle/SHA256SUMS) | 171 | `9572c833aa28fc4f2bc1816cb43fd72c86541deb379e413658e81ea464b74760` |
| [manifest.json](bundle/manifest.json) | 15860 | `22af8652a877ac1d4428194e955a72abb9e49a63f4c3c76b65246efc3b37b62d` |
| [objects.tar.gz.part00000](bundle/objects.tar.gz.part00000) | 619808 | `2ddb70296dd04478687000e05fad917f3a2d0fb0ca228249c83eb347631598ce` |

新恢复目录为 `/workspace/f031-prefix15-restore-20261208.mtu9kyz7`。
恢复前准备控制文件，随后解包、实际导入消费者并独立重验三个模块；以下阶段均退出0：

| 恢复阶段 | 秒 |
|---|---:|
| 解包恢复 | 0.323 |
| 实际导入 | 14.458 |
| Row53 数值对象 kernel | 11.255 |
| Prefix15 几何对象 kernel | 7.541 |
| Acceptance 对象 kernel | 7.504 |
| 合计 | **41.081** |

三个新普通对象的字节/SHA保持一致，90个实际导入对象核准，其中借用88个既有导入，
另复用7个已验收私有名工具文件。旧对象重建为0；
`standalone_complete_environment=false`、`github_release_uploaded=false`。
这是实际通过的增量恢复，不声称归档包含完整独立编译环境，也不声称已上传 GitHub Release。

### 传输、本地检查与提交身份

导出任务 `ba7eac42187540e5af1276d5eb0e8075` 和二进制传输任务
`1e58de1f54684f57863c01693df4ab12` 完成。
实际 export 为926823 B、58个成员，SHA256
`2da574c6fef4853bc7649a7d3be86a6017fe839b9aa2416baf029116dd7ad756`。
[EXPORT_INDEX.json](EXPORT_INDEX.json) 与
[TRANSPORT_VERIFICATION.json](TRANSPORT_VERIFICATION.json) 记录传输后整体及每成员字节/SHA全部匹配。

[LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json) 为 `ARCHIVE_VERIFIED`，
独立核准51个归档文件、1457901 B。
此项仅是本地字节验收，其 `lean_verified=false`、`kernel_verified=false`；
Lean证明与新目录恢复的内核结果分别由前述 VALIDATION 和 CHECKPOINT 提供，不能混同。

本证据目录为 `F031Prefix15D10ReuseAcceptance20261208`。
发布提交身份由本目录的 Git 历史记录；父提交为
`8148526b703b8caae6280911f9c9724b153d6d3d`，授权分支为
`codex/p1a-line-a-20261130`。此 README 不预填尚未生成的自引用提交 SHA。

## Terminal delta

`A/F031 S1→F037 | 仅原ID53 | 当前prefix14实际余项 | 复用旧D10、算术、积分、固定分区 |
strict/kernel/axiom/DAG、增量恢复及传输核验通过 | 唯一新增[53]、11294→11293实际余项 |
原F闭合0 / S1闭合0 | F031/F037 OPEN | 下一ID14仅身份交接`。

本轮没有修改 B/C/G19、原1106、S2 或任何旧已验收来源。
