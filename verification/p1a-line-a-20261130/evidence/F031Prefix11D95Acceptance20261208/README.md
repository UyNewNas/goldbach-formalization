# 主线 A / F031：复用公开 D95，接通原 ID10 与前十一项消费者

日期：2026-12-08（Asia/Shanghai）。父提交：
`3be03bbefd6ef7078d250ad3757e411ec1f7fece`。
活动阶段保持 S1 `b=3/4`，目标保持原 F031 实际四项成本，服务 F037 实际密度。

本轮范围只有**原 source ID10 的实际积分界及其固定 DFS 消费者**。
前十一项的顺序是 `0,1,2,3,4,5,7,8,9,6,10`；它们由**四份证书**组成：
两份原组合并证书、原 row6 单叶证书与本轮 row10 单叶证书。
本轮新增数值 ID 只计 **10**，前十项不重复计数；完整原 compact 积分仍保留
**11297 项实际余积分**。下一 source ID 是 **11**，其本次整盒 D95 门控失败，
必须在该处重新评估，不能继续自动复制本轮实例。

本轮数值根与消费者的实际验收、对象身份及恢复结果由第4节的原始回执确定。
有限筛算和源码记录保留各自的证据边界。原 F 公式 / S1 终端的新闭合仍为
**0 / 0**，F031、F037 均保持 **OPEN**。

## 1. 同一原叶上的数值根与完整消费者

数值源码
[P2OriginalCompactPrimitive2DRow10D95.lean](P2OriginalCompactPrimitive2DRow10D95.lean)
只定义以下具体原叶：

```lean
def row10 : Rect :=
  ⟨2291/51200,721/12800,849/25600,2291/51200,1/100,2291/51200⟩
```

它消费原 `leaf_eq_slab` 和有限的 `zmax` 等式，识别同一个实际积分域：

```lean
row10_region :
  leafRegion row10 = compactRegion ∩ Icc (lower row10) (upperPoint row10)
```

本轮具体数值根为：

```lean
originalRow10_numeric :
  (∫ t in leafRegion row10, compactKernel t) ≤
    q80 15937485957185360
```

这里 `q80 z = (z : ℝ)/2^80`。该单叶上界的显示值约为
`1.3183179396619863e-8`，小数不参与证明。

几何与消费者源码
[P4AOriginalCompactPrefix11Split.lean](P4AOriginalCompactPrefix11Split.lean)
只新增一个原字面 `row10Bounds`，并识别它就是固定列表的下一项：

```text
(fixedRows.drop 10).take 1 = [row10Bounds]
fixedRows.drop 10 = [row10Bounds] ++ fixedRows.drop 11
fixedRows.take 11 = fixedRows.take 10 ++ [row10Bounds]
```

相应的实际积分和精确拆分为 row10 积分加 `drop 11` 余项。
最终上界直接消费此前已接受的 prefix10 上界，将其中的实际余项按该等式改写，
再使用本轮单叶界一次：

```lean
originalCompactThird_le_prefix11_add_fixed_dfs_drop11 :
  originalCompactThirdCorrection ≤ q80 424713039429753032 +
    ((fixedRows.drop 11).map
      (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

源码另外保留前十一项与 `fixedRows.take 11` 的精确等式，以及
`originalCompactThird_eq_prefix11_add_fixed_dfs_drop11` 的完整原积分等式。
后者作为独立验收根保留；最终上界直接复用 prefix10 上界，不要求它必须经由
这条新全积分等式形成 value-edge。没有相减两个上界，也没有假设余项已取得数值端点。

| 数值证书 | 原 source IDs，按固定 DFS 顺序 | Q80 分子 | 本轮角色 |
|---|---|---:|---|
| 原 ref4 / prefix6 合并证书 | 0,1,2,3,4,5 | 211501668934407565 | 已接受供应者 |
| 原 ref6 / next3 合并证书 | 7,8,9 | 186904460198046329 | 已接受供应者 |
| 原 row6 单叶证书 | 6 | 10369424340113778 | 已接受供应者 |
| 原 row10 单叶证书 | **10** | **15937485957185360** | 本轮唯一新增数值叶 |
| 前十一项合计 | 0,1,2,3,4,5,7,8,9,6,10 | **424713039429753032** | 同一完整原积分的消费者 |

四份证书的覆盖数与证书数分别记录，不将两份合并证书改称九个独立逐叶端点。
本轮使用的是固定 trial2 二维账本；它不与历史三维 SourceForest 叶数相加。
完整分区的几何早已验收，本轮新增几何覆盖为 **0**，没有新的切分树或余域。

## 2. 冻结来源、路径与真实几何边界

原稿锚点保持
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
`paper/release-20261106/en/numerical-appendix.tex`，blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
公式锁保持 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的
`docs/FORMULA_LOCK_1106.md`。原 1106 公式、S2 `b=0.74816865`、两份独立误差、
原核及全部排序、cube 门和截点均保持原状。

冻结数值来源为提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3` 的
`verification/p1a-line-a-20261130/evidence/F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz`。
本轮来源审查重新读取该固定 Git 字节，核对原 trial2 与解码行缓存相同。

| 原输入 | SHA256 |
|---|---|
| 原数值 archive，387475 B | `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989` |
| 原 trial2，885631 B | `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf` |
| 原 closed-cut-tree，76549 B | `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31` |
| 解码原行缓存，944107 B | `8a71e08bfcd4428c387f863cccc2a2ad195ca107270609caff85015dbeef7f9c` |

原 source ID10 的记录为：

```text
[36034314240,45361397760,26707230720,36034314240,
 "37912197227604117",2]
```

四个 XY 整数的共同分母为 `805306368000`。原记录最后的 `2` 是原内层 piece 数，
不是本轮外层积分的半盒系数。负叶引用 `-11` 对应自然 source ID10，路径为：

```text
11306 → 11049 → 229 → 10 → 9 → 8 → 7 → leaf(-11)
```

本叶的父节点 ref7 已取 `y ≤ 36034314240 / DEN` 的原左分支，因此这条路径
未经归一化的四个 XY 边界就等于原行字面值。本叶不需要额外的 rho 上界裁剪。
这个结论仅针对 ID10：兄弟 ID11 和父组 ref7 的原始 y 上界仍可为 rho，
它们与归一化字面边界的关系仍须依赖原 `y ≤ x` 排序，不能混称为字面相等。

原 z 截点由同一个 C 给出。具体有

```text
zmax row10
= min (2291/51200) ((299/500-2291/51200-849/25600)/3)
= min (2291/51200) (44381/256000)
= 2291/51200.
```

这里 **z1=2291/51200 大于 y0=849/25600**。完整代理盒包含 `z > y` 的点，
不能把它整体视为原 C 的子集，也不能使用要求 `z1 ≤ y0` 的 ordered-core 包装。
本轮左侧始终是 `compactRegion ∩ box` 上的实际核积分。核比较只在原排序域内应用，
随后由非负的常数 majorant 支付扩到完整盒的积分。

x/y 区间也不相同，原对角半盒定理的假设不成立。因此外层系数明确为 **4**。
本轮既没有删除 `z ≤ y`，也没有把 row6 的系数2搬到这个非对角盒。
完整来源与几何记录见
[ROW10_SOURCE_IDENTITY.json](ROW10_SOURCE_IDENTITY.json) 和
[ROW10_GEOMETRY_SOURCE_IDENTITY.json](ROW10_GEOMETRY_SOURCE_IDENTITY.json)。

## 3. 已付供应者、门控和仅新增的有限算术

本轮直接导入已接受的
`ImbalancedChen.P2OriginalCompactPrimitive2DRow6D95`，消费其公开定理：

```lean
actual_d95_le :
  actualSieveGap (19/2 : ℝ) /
      (2*Real.exp Real.eulerMascheroniConstant) ≤
    q80 744169601899728
```

这个供应者的接受源为 **11026 B**，SHA256
`c886656d377dd9eedd6b33cded09b77a8c4ce77ffe351f319f756e2c3e7fb314`；
其实际对象为 **611408 B**，SHA256
`db25e68d89da63cbff14e512d0ecdddd121bd5211e5ae79d3118be0ad07d35f9`。
它已经包含原 dyadic cell18 的有限端点、误差及实际归一化证明。
旧私有 `all_cells` / `eval_one` 的名称接线已由上一轮支付；本轮只用公开端点，
没有新开私有名称、重证旧 cell、增加点值定理或建立点表，旧供应者重编数为 **0**。

对原 `basePlane = ⟨153/256,0,0,-3/8⟩`，本叶有

```text
A0 = 153/256 - x1 - y1 = 1017/2048,
C0 = -11/8,
left = 51200/2291,
right = 100,
min proxyOld = A0*left+C0 = 178199/18328,
178199/18328 - 19/2 = 4083/18328 > 0.
```

该门小于10，故不能直接套用原 D10 门；已接受的 D95 端点满足本叶所需条件。
原 `proxy_arguments` 给出完整盒上的旧参数下界及 old≤new，随后实际 gap 的反单调性
与 `thirdTailLowerFactor_difference` 给出相同归一化下的代理差界。
实际核比较继续使用 `actual_kernel_le_proxy`。

所需有限算术如下，全部整数以原 Q80 算法处理：

| 算术事实 | 下端或精确整数 | 上端 | 本轮处理 |
|---|---:|---:|---|
| x-logWidth，区间2291/51200至721/12800 | 278282411915919395524616 | 278282411915919395524683 | 新有限事实 |
| y-logWidth，区间849/25600至2291/51200 | 362118394745380470817336 | 362118394745380470817403 | 直接引用 `row6LogWidth_values` |
| 内层 ceil | 57786020156246884 | — | 直接引用 `row6Inner_literal` |
| 外层 ceil，系数4 | **15937485957185360** | — | 新有限事实 |

内层取整是

```text
ceil((100-51200/2291)*744169601899728)
= 57786020156246884.
```

row10 和 row6 的 z 区间及 gap 整数相同，故源码在使用处直接引用旧内层定理，
没有另造一个重复的 inner lemma。y-log 同样直接引用旧定理。
新外层取整为

```text
ceil(4*278282411915919395524683
      *362118394745380470817403
      *57786020156246884 / (2^80)^2)
= 15937485957185360.
```

原32项对数算法来自
`F031OriginalForestCandidate/certify_conservative_chen.py`，源码 SHA256
`67b9429667e18786058e0fe58676fbe09d556868468f1281166cac2b55f8604e`。
本轮只有限计算这一个新 x-log，并用内核检查相应字面事实；没有运行原主程序或新网格。

整盒积分使用已付的 `integral_boxWeight`、`boxMass_pos`、测度积分单调性及
`outer_rounding_sound`。代理盒质量仍是

```text
log(x1/x0)*log(y1/y0)*(1/z0-1/z1).
```

已接受的 `Outer` / `FringeOuter` 包装分别固定 `actualCoreCharge` 或 `fringeCharge`，
不能仅凭名称就当作任意常数 gap 的整盒端点；已接受的 next3 数值根也是具体原组，
没有可任意改成 row10 的 Rect 参数。本轮沿用其已验证的积分比较结构，完成必要的
**具体 row10 消费证明**，没有增加公共任意矩形框架。

实际源/对象定点绑定见
[SUPPLIER_SOURCE_READ.json](SUPPLIER_SOURCE_READ.json)。其中 Outer 源为 **19443 B**，
SHA256 `73d01921eb186032b971b28bb560487ff3f2e58926638c453461f862e43bfebf`，
实际对象 SHA256 `287af9b1edaed9cdf8d1667fe84ff2d35308f71293a369004a93565f0da3b55c`。
该记录同时保存 Soundness、FringeOuter、Leaf 的真实源与对象身份，不依据猜测的接口扩展证明。

## 4. 实际验收、对象归档与恢复

本稿的三个源码身份如下；本轮验收须绑定这些实际字节，并分别检查数值消费、
最终不等式及独立的完整积分等式。原始编译与内核回执、实际 type/value DAG、
公理报告、导入身份和恢复验证共同决定本轮验收结论。

| 文件 | 字节 | SHA256 |
|---|---:|---|
| `P2OriginalCompactPrimitive2DRow10D95.lean` | 9120 | `12db4e1d7170437680bf6984451d3780cbdf50adfe1080aea9d65cb82fe64be6` |
| `P4AOriginalCompactPrefix11Split.lean` | 6138 | `244e6101fed4ea6bb859b657ef8d3d49bd7c626a91bdcea190bc7b11d41166e5` |
| `Prefix11Acceptance.lean` | 4351 | `bdf89187eeb241586f2792d9e839adb9987f9202894a5eb75f95a1ffff4799c4` |

实际任务 `03a87365fda8473d936d8580aa0c04f5` 对这三个模块的首次提交完成了
全部六个 strict / 独立 kernel 阶段，均为 exit0，无失败重跑或编译后源码修补：

| 模块 | strict 秒 | 独立 kernel 秒 | 实际对象字节 |
|---|---:|---:|---:|
| Row10D95 数值根 | 44.002 | 21.529 | 517928 |
| Prefix11Split 几何与消费者 | 9.749 | 7.195 | 167072 |
| Prefix11Acceptance 诊断根 | 3.556 | 7.069 | 3472 |

六阶段总时间为 **93.100 秒**。该时间仅是本轮受影响模块的实际测量，
不含后续 DAG、归档和恢复，不能外推为全部余项的总工期。
本轮新点值定理为 **0**，旧供应者对象重编为 **0**。
完整 DAG、公理、对象指纹与归档恢复结果继续单独记录如下。

实际主验收为
[VALIDATION.json](VALIDATION.json) 中的
`STRICT_KERNEL_AXIOM_DAG_ACCEPTED_FOR_ROW10_D95_AND_PREFIX11_CONSUMERS`。
编译器为 Lean `4.33.0-rc1@62eed1db4d67327ec8120be05f1a1b0847d74561`，
mathlib 固定在 `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。
三个 strict 阶段都启用 `warningAsError=true`；三个 kernel 阶段实际调用
`leanchecker -v`，完整命令、耗时、内存和原始日志均保留。

[DAG_SUMMARY.json](DAG_SUMMARY.json) 对五个实际根汇总 **1380 个项目声明**。
最终上界可达 **1372 个**，其12个必需供应者全部可达；新 row10 数值根可达
**561 个**，其10个必需供应者全部可达。后者单独核验了
`actual_d95_le`、`row6LogWidth_values`、`row6Inner_literal` 的真实消费，
不会以它们在旧 prefix10 中的间接可达性代替新数值根的消费。
完整原积分等式另外作为独立根检查。
项目公理与禁止依赖均为 **0**；五个根仅依赖
`propext`、`Classical.choice`、`Quot.sound`。
实际 type/value DAG 压缩件为 **168708 B**，SHA256
`80990d004289991e5d31c109256b7e91937e5c05dfec1fd00209da990bee4c40`。

独立 [SCOPE_AUDIT.json](SCOPE_AUDIT.json) 的 **32 项有限检查、8 项源码数学检查**
全部通过，issues 为空。原审计字节及其历史 pending 标记原样保留；随后
[SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json) 将其7个输入指纹、
三个实际源码/对象对以及 strict、kernel、DAG、公理和导入回执逐一绑定。
该绑定文件 SHA256 为
`b4bbf91280fdc570dd6fa9db97e5a3775d2b08a76a5c8dce80d13420bfd0a763`。
它的状态是
`PASS_SOURCE_AUDIT_BOUND_TO_ACTUAL_STRICT_KERNEL_DAG_AXIOM_IMPORT_EVIDENCE`。

本轮实际导入 **82 个项目对象，共85239376 B**；其中80个旧指纹全部匹配。
两个新增证明模块进入项目导入闭包，第三个新对象是验收诊断模块。
三个新普通对象共 **688472 B**，身份为：

| 模块 | 对象字节 | 对象 SHA256 |
|---|---:|---|
| Row10D95 | 517928 | `2b790ecafeab2ecc28729b635333c9ed8a49083fbb303ab57ab677be763179d2` |
| Prefix11Split | 167072 | `6cb22f27aaed0403f4d5ea69bee9abc2fffcc3dfdcc527c5ba91f26b34462e7f` |
| Prefix11Acceptance | 3472 | `4e08ae2cff3328eb92f23db1abfec1a11ef5f274c254eff763693993be0583f5` |

实际归档/恢复任务为 `fa53a5e04bf546eda8348ea536914ce2`。
[ARCHIVE.json](ARCHIVE.json) 记录增量包 **47 个文件、未压缩1247206 B**，
三个资产合计 **552448 B**。manifest SHA256 为
`e3c085c6c663402bcf2b484d76356afa01feb4baaf365ba5941f13229d798aaf`；
对象分片 `objects.tar.gz.part00000` 为 **537551 B**，SHA256
`23c3ee1c3c2c6a7b58bc9ffe14d2a804af6b9423d2bc157adcf022d2993f009e`。

随后在新目录
`/workspace/f031-prefix11-restore-20261208.exylabnl` 实际恢复。
[CHECKPOINT.json](CHECKPOINT.json) 的状态为
`DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS`：
三个新源码/对象身份全部匹配、82个实际导入对象指纹一致，
`import Prefix11Acceptance` 和三个独立 kernel 重放全部 exit0。
旧对象重编仍为 **0**。这是借用80个已固定旧供应者的增量恢复，
`standalone_complete_environment=false`；不是完整自包含环境。

传输包经实际二进制分页取回，共 **808329 B、53 个导出成员**，SHA256
`a385caa712d4ba07f4b8fd8ae746e4d277f74e594555d776927a41aafd78e71a`。
[EXPORT_INDEX.json](EXPORT_INDEX.json) 与
[TRANSPORT_VERIFICATION.json](TRANSPORT_VERIFICATION.json) 记录全部成员的大小与指纹，
并验证三个导出的证明源码等于实际接受字节。
[LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json) 还以固定 manifest
独立复核包内47个文件，状态为 `ARCHIVE_VERIFIED`。
该本地检查中的 `lean_verified=false` / `kernel_verified=false` 表示它仅做字节校验；
实际 Lean 与 kernel 验收分别由上述 VALIDATION 和 CHECKPOINT 回执支持。

源码、对象包、原始日志及各层回执一并纳入本轮 Git 提交。
`github_release_uploaded=false`：本轮没有 GitHub Release 上传。

[PRECHECK.md](PRECHECK.md)、[ROW10_REUSE_SCREEN.json](ROW10_REUSE_SCREEN.json)、
来源记录与 [COST_FRONTIER.md](COST_FRONTIER.md) 保留生成时点的候选/未验收标签。
这些审查记录用于来源、域、取整和成本核对，不能独立替代 strict、独立 kernel、
实际 DAG、公理、源/对象身份或恢复验收。

## 5. 三条路线的成本准入与条件预算

本轮比较范围止于下一实际原叶、其即刻原相邻组，以及已有 primitive 路线的历史成本。

| 具体路线 | 必要工作或已知阻点 | 决定 |
|---|---|---|
| 原 ID10 直接复用公开 D95 | 同一 z/y 算术已付，只新增 x-log、外层取整、该实际叶及固定余项消费 | 选择，仅新增 ID10 |
| 原 ref7 的相邻组[10,11] | 整盒旧参数门为 `41733/5768 < 19/2` | 拒绝本轮扩组，未将 D95 数值界用于该组 |
| 原16384 primitive路线 | 9216积分区间已有验收，尚有154624区间及 reader、累计、外层和实际汇总接线 | 沿用既有 HOLD，不启动批量作业 |

原163840动态点节点/640块的证明已付；当前恢复及消费成本与新的积分覆盖分别记账。
其他历史全域候选和三维森林的成本边界沿用 [COST_FRONTIER.md](COST_FRONTIER.md)，
本轮没有重新扫描、重评全部叶、建立新点表或把历史三维叶数转成当前二维覆盖。
当前一叶的低未付成本结论不能外推为完整剩余域的最优算法，也不能将编译耗时乘以
余项数来声称整体完成时间。

原 ID10 的候选收费为 `37912197227604117/2^80`；本轮所选界较它减少
`21974711270418757/2^80`。仅在其余 trial2 候选收费及原 G1–G4 条件账本全部保持时，
全域**条件试算**变为：

```text
144429607256612065918123 / 2^80
≈ 0.11946937100131758.
```

相应条件裕量为：

```text
678326994623622738307602575995137397481219 /
147591355096220122794678061909935321513984000000
≈ 4.595980531389504e-6.
```

保持严格正裕量时，本叶替换收费允许的最大整数 Q80 分子为
`5572137016800120404`。所选界低于该门槛，也低于原本叶候选收费。
这些精确 Fraction 计算只用于准入；**它们没有提供剩余11297项实际积分的充分总上界，
也没有认证原 G1–G4 的实际端点**。原公式、收益义务和两独立误差未因此改变。
完整有限计算与三路线记录见 [ROW10_REUSE_SCREEN.json](ROW10_REUSE_SCREEN.json)。

## 6. ID11 停止点与仍保留的工程缺口

紧接的 ID11 与原 ref7 整组都有

```text
min proxyOld = 41733/5768,
41733/5768 - 19/2 = -13063/5768 < 0.
```

因此本轮止于 ID10。这个失败只说明当前整盒 D95 论证不适用，不说明 ID11
没有其他已付供应者。下一次推进必须先核对同一原 ID11 或原相邻组的实际供应者、
门控及充分预算；当前没有为它选择新端点、增加数值覆盖或准入任何批量任务。

原四项成本仍为 `U0 = 4/Theta + I1 + I3,c + I3,t`。其真实历史根
`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`
已经有历史验收，且其中的 actualCompactThird 就是本轮的同一个
originalCompactThirdCorrection。历史验收继续保留；当前对应兼容对象及最终消费接线
仍是独立的工程缺口，不以新的抽象假设代替。

精确恢复边界继续引用
[既有 FOUR_COST_RECOVERY.md](../F031Prefix9D10Acceptance20261208/FOUR_COST_RECOVERY.md)
及上一轮验收记录。本轮没有发现改变该恢复判断的新对象入口，因而没有重试旧失效连接、
全工作区扫描、枚举 G19 大归档或重建历史依赖。原 reader 和其他全域路线的兼容恢复
也不因本轮单叶消费自动完成。

GitHub Release 写入口沿用既有不可用记录，本轮未重新探测。实际对象与源码、日志
归档的结果见第4节；Git 中的对象包和 Release 资产分别报告，不能将前者称为后者。

## 7. Terminal delta

| 字段 | 本轮边界 |
|---|---|
| 活动阶段 / 根 | A/F031，S1 `b=3/4`，服务原 F037 实际密度 |
| 唯一具体目标 | 原 ID10 的实际叶积分与 prefix11 消费者 |
| 本轮实际消费路径 | `originalRow10_numeric` → 原实际余项精确拆分 → 同一 originalCompactThirdCorrection 的 prefix11 上界；原四项成本根的兼容对象与下游接线仍待恢复 |
| 轮前缺项 | 11298项实际积分的充分总数值控制；四成本兼容对象、真实增益、两独立误差及密度组装 |
| 直接复用 | 已接受 D95、row6 的 y-log/inner、原核和积分比较、固定分区及 prefix10 |
| 本轮必要新增 | 一个新 x-log/外层取整实例、原 ID10 实际数值根与原前十一项消费；实际验收见第4节 |
| 新增有限覆盖 | 仅固定二维 ID10 一项；原前十项不重计；完整前缀为两份合并证书与两份单叶证书 |
| 新增几何 / 分区 | **0 / 0** |
| 轮后仍保留 | **11297项实际积分**的充分总上界；四成本兼容对象与真实后续组装义务 |
| 原 F / S1 新闭合 | **0 / 0** |
| F031 / F037 | **OPEN / OPEN** |
| 下一不可省动作 | 在原 ID11 重新审查已付供应者、门控与充分预算，或根据新的具体对象入口推进既有恢复；不能自动沿用本轮 D95 模板 |

S2 延后目标及全部历史验收回执继续保留。本轮没有 B/C 或 G19 的证明、缓存或任务改动。
