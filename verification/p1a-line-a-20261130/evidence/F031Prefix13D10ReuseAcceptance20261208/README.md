# 主线 A / F031：原 ID17 复用 D10 与旧算术，接通前十三项

日期：2026-12-08（Asia/Shanghai）。轮前已接受提交为
`76ea2b6b5bf307b35faec26b9499b965afb78b74`，分支
`codex/p1a-line-a-20261130`。本轮证据目录为
`F031Prefix13D10ReuseAcceptance20261208`。

本轮只推进固定 DFS 第十三项的原 source ID17。它的实际参数门可以直接使用已接受 D10，
y 区间和 z 区间又与旧 leaf0 相同，因此选择复用旧 inner 和旧 outer 的解析上界。
新工作限于固定 ID17 的原核比较、一个对数参数比较和完整消费者；
**不新增实际 gap 端点、精确 log 值、innerceil 或 outerceil 证书**。
本轮三个模块首次 strict 编译、独立内核检查与实际公理/type/value DAG 审计均已通过；
具体数据见第4节。增量归档、独立新目录恢复、实际导入和三次内核复验也已通过；
本目录保存源码、实际对象包、原始回执和审查绑定，提交身份以所在 Git commit 为准。

活动阶段仍为 **S1 `b=3/4` / A-F031→F037**。原1106公式、物理 rho、原核、区域、排序、cube、
截点、真实系数与两份独立误差保持原义，S2 `b=0.74816865` 仍为延后目标。
F031/F037 继续 **OPEN**；原 F / S1 新闭合为 **0 / 0**。

## 1. 唯一数值目标与原完整积分消费者

[P2OriginalCompactPrimitive2DRow17D10.lean](P2OriginalCompactPrimitive2DRow17D10.lean)
给出本轮唯一具体数值目标：

```lean
def row17 : Rect :=
  ⟨721/12800, 657/6400, 1/100, 1617/102400, 1/100, 1617/102400⟩

originalRow17_numeric :
  (∫ t in leafRegion row17, compactKernel t) ≤ q80 64502646895657528
```

`q80 n = n / 2^80`，所选界约为 **`5.335533897044164e-8`**。
该目标仍是原 `compactKernel` 在原叶上的实际积分。
新源不调用 `originalLeaf0_numeric` 来转移旧叶覆盖，也没有把旧叶的对角系数2用于本叶实际核。

[P4AOriginalCompactPrefix13Split.lean](P4AOriginalCompactPrefix13Split.lean)
把已接受的 `fixedRows.drop 12` 精确拆为原 ID17 加原 `drop 13`，并提供完整消费者：

```lean
originalCompactThirdCorrection ≤ q80 2177531892725948386 +
  ((fixedRows.drop 13).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

其公开根为
`ImbalancedChen.P4AOriginalCompactPrefix13Split.originalCompactThird_le_prefix13_add_fixed_dfs_drop13`。
分子关系是
`2113029245830290858 + 64502646895657528 = 2177531892725948386`。
独立的 `originalCompactThird_eq_prefix13_add_fixed_dfs_drop13`
保留原完整紧积分的精确等式；`prefix13Integral_eq_fixed_dfs_take13`
把六份实际贡献连接到原固定 DFS 前十三项。

原前十三项的 source IDs 次序为：

```text
0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10, 11, 17
```

六份贡献是两组原合并证书，再加 row6、row10、row11、row17 四份单叶证书。
本轮唯一新增数值覆盖是 **[17]**，旧十二项不重计，新增几何覆盖为 **0**。
实际余项从 **11296** 项变为 **11295** 项，仍全部保留为原实际积分。
下一原 source ID 为 **13**，这里只作为既有 DFS 的交接标记；本轮没有筛查它的门、区域或数值收费。

## 2. 同一个原 ID17：冻结来源与物理区域

原稿锚点继续为
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa` 的
`paper/release-20261106/en/numerical-appendix.tex`，blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
公式锁继续为 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的
`docs/FORMULA_LOCK_1106.md`；本轮没有修改或改名原公式。

原 trial2 来自提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3` 的
`F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz`。
本轮只比对选定原行、其固定树路径和原 producer 对这一叶的分段，没有重新筛算全叶或缓存。

| 冻结材料 | SHA256 |
|---|---|
| 原候选归档 | `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989` |
| 归档内 trial2 | `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf` |
| 原闭合分区树 | `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31` |
| 原 `certify_compact_2d.py`，9444 B | `fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c` |

ID17 原字面行是：

```text
[45361397760, 82669731840, 8053063680, 12716605440,
 "156641437525402804", 1]
```

坐标共同分母是 **805306368000**。第五项是原候选 Q80 收费，尚不能仅凭保存整数认作实际积分验收；
末项1是原 inner-piece 数，不是外层系数。
原路径为 `11306→11049→229→228→20→14→12→-18`。
这一叶最终 raw XY 与 normalized literal XY 完全相同，均为前四个整数。
此前路径中已有的 `y≤x` 正规化继续复用，本轮不增加一个重复 raw 包装定理。
`toRect` 的占位 z 字段仍只通过 XY 区域识别连接，不宣称与完整物理 Rect 字面相等。

原 `zmax row17 = 1617/102400`，`zcore row17 = 1/100` 正好等于原下截点。
原 producer 只有一段：

| 原 z 段 | 原 plane | dispatch | 原参数最小值 |
|---|---|---|---:|
| `[1/100,1617/102400]` | `(153/256,0,0,-3/8)`，basePlane | fringe | `11357/392` |

没有内部 zcore 分割，不需要新的 z 面、XY 切分或分段链。
按实际 `Cap.A0` 定义
`p.a+(p.b-1)*R.x1+(p.c-1)*R.y1`，本叶
`A0=49071/102400`、`C0=-11/8`。
整盒参数门为 **`11357/392≥10`**。basePlane 的盒上界是 `3801/6400≤299/500`，
且 `x1=657/6400≤25/128`，原 `.base` 检查保持完整。

本叶 XY 不对角，`y1≤x0`，所以实际外层系数为 **4**。
同时 `zmax>y0`，完整长方盒含有违反原 `z≤y` 的点，因此实际叶仍是
`compactRegion ∩ Icc (lower row17) (upperPoint row17)`。
源证明通过非负 majorant 才能把上界积分扩大到完整盒；原核的左侧区域没有扩大。

原行、原分段和严格限定的路径调查见
[ROW17_GEOMETRY_PRECHECK.json](ROW17_GEOMETRY_PRECHECK.json) 与
[ROW17_GEOMETRY_SOURCE_IDENTITY.json](ROW17_GEOMETRY_SOURCE_IDENTITY.json)。

## 3. 精确复用链：本叶系数4与旧 outer 标量

令

\[
Q=2^{80},\qquad
G=\frac{1053377669279429}{Q},\qquad
I=38630362268565331,
\]

并记

\[
L_x=\log(1314/721),\qquad
\ell=\log(1617/1024).
\]

本叶 y 区间和 z 区间都与旧 leaf0 的对应区间**完全相同**，所以
`logY row17 = logY leaf0 = logX leaf0 = ℓ`，倒数 z 宽度同为 `59300/1617`。
本叶 x 区间没有与旧 leaf0、row6、row10、row11 相同，也没有被这些旧实际叶覆盖。

### 3.1 现成 D10 支付点态 gap，原核比较保留原域

直接使用公开的
`ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.actual_d10_le`：

\[
\frac{\operatorname{actualSieveGap}(10)}{2e^\gamma}
\le \frac{668681894992131129186433}{2^{112}}
\le G.
\]

最后的较粗 Q80 分子是旧 Leaf0D10 与 Next3D10 已使用的整数，选择它可以直接复用全部旧算术。
本叶旧参数门不小于10，已接受的实际 gap 反单调性及 lower-factor 差比较给出全盒 proxy 的点态界。
原 `actual_kernel_le_proxy` 只在原有排序成立的 `C∩box` 上使用。
结合非负重量与已接受 `integral_boxWeight`，得到

\[
\int_{\text{原 ID17}}K
\le 4L_x\ell\left(\frac{59300}{1617}\right)G.
\]

新源用公开的 `integral_boxWeight`、`boxMass_pos` 和原可积性接口建立这一具体盒的比较，
没有重证连续性、添加私有名称别名或开发公共任意 Rect 接口。

### 3.2 同一个 z 宽度直接复用旧 inner

已接受的
`P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailInner_literal`
给出：

\[
\left\lceil\frac{59300}{1617}\cdot1053377669279429\right\rceil
=38630362268565331=I.
\]

它在本叶的 z 区间原样适用，所以

\[
\int_{\text{原 ID17}}K\le4L_x\ell\frac{I}{Q}.
\]

本轮只消费该已有取整定理，不创建新的 inner 整数值证书。

### 3.3 固定对数参数比较接到旧 outer

本轮唯一新的对数义务是参数之间的解析比较：

\[
\frac{1314}{721}\le\left(\frac{1617}{1024}\right)^2,
\qquad
\left(\frac{1617}{1024}\right)^2-\frac{1314}{721}
=\frac{507361905}{756023296}>0.
\]

由现成 `Real.log_le_log` 与 `Real.log_pow` 得 `Lx≤2ℓ`。
这是同一个具体叶上的不等式，不是新的精确 log 数值认证。
因此保留实际系数4的同时，有

\[
4L_x\ell\frac{I}{Q}
\le8\ell^2\frac{I}{Q}
=4\left(2\ell^2\frac{I}{Q}\right).
\]

旧 `outer_rounding_sound leaf0 true I` 与旧
`P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailLeaf_literal`
已经给出纯解析、取整后的标量上界：

\[
2\ell^2\frac{I}{Q}\le\frac{16125661723914382}{Q}.
\]

相乘得到本轮目标：

\[
\int_{\text{原 ID17}}K
\le\frac{4\cdot16125661723914382}{Q}
=\frac{64502646895657528}{Q}.
\]

这里旧 `true` 分支的2只出现在已接受的**标量 outer 不等式**中。
本叶实际核的系数始终是4；额外的标量乘4恰好把 `8ℓ²` 写成 `4·(2ℓ²)`。
没有套用旧 leaf0 的对角积分覆盖，没有证明或使用两个实际叶之间的包含关系。
新数值根的实际 DAG 必须直接消费旧 D10、旧 inner、旧 outer、原核/盒质量接口和这一固定 log 比较；
第4节记录其真实 type/value 依赖审计，不能仅凭旧 prefix 间接可达供应者替代检查。

### 3.4 已付对象与来源身份

轮前 prefix12 已接受的导入清单有 **84个项目对象**，合计 **86161944 B**。
本轮有限审查读取其已接受身份，不重新探测失效缓存，也不重建旧供应者。
关键旧来源为：

| 供应者 | 源 SHA256 | 已接受对象 SHA256 |
|---|---|---|
| `Part4ActualThirdTailBound`，公开 D10 | `bb7943ebff001e46ca5a61402d6fd3c5c28ca18100520b10446ce053f6140802` | `9bf6dae68ea4a55a95a7cba6b7b5609436c4a8f3d84f431f87a0ca6df47caa7a` |
| `Leaf0TailArithmetic`，旧 log/inner/outer | `c03d899824b29c5e0a7638a0c8b96c82e22717d72ce81676c101530f3b22cd6a` | `400d9c37c9a61d0bf6900c924e852127b18ec50442dfa47caeab3c5408522087` |
| `Leaf0D10`，现成 D10 消费模板 | `0ab4d0486e2b52f9ba538ef7af5ad2e73f22ade65e21c1228d89f6d35f42dcad` | `11b2e6dcc7aa0f60b8814f364bc479703ab33b139643368f871a661c1c75853e` |
| 原 `Outer`，核比较及外层取整 | 见实际来源身份记录 | `287af9b1edaed9cdf8d1667fe84ff2d35308f71293a369004a93565f0da3b55c` |

完整来源、已接受回执、物理域、具体声明及新源 SHA 见
[ROW17_SOURCE_IDENTITY.json](ROW17_SOURCE_IDENTITY.json)。
源码导入旧 Leaf0D10 以复用其已有供应链；导入本身不表示使用其实际叶积分根。

## 4. 实际验收、对象归档与恢复

本轮第一次 Lean 验证任务 `a0d4696a645d48308ba3bcadc1e766f7` 的三个模块全部通过，
源码没有修补，Lean 失败次数为 **0**。实际成功阶段为：

| 模块 | strict 秒 | 独立 kernel 秒 | 新对象字节数 |
|---|---:|---:|---:|
| `P2OriginalCompactPrimitive2DRow17D10` | 17.835 | 11.986 | 591504 |
| `P4AOriginalCompactPrefix13Split` | 2.340 | 7.131 | 175752 |
| `Prefix13Acceptance` | 2.357 | 6.983 | 3472 |
| **合计** | **22.532** | **26.100** | **770728** |

六阶段总计 **48.632秒**。这是本轮实际回执中的阶段耗时，不包含前置设置、排队、
后处理和归档恢复，也不由此推断相对上一轮提速或全余域吞吐。
数值源保持10560 B，SHA256
`e28078c2de711774030350f7ef5c2854237dfccc2cdfa6c744d2c66f68e0ffc6`。

前置 setup 有一次命令层问题：任务 `0f35c0bb6be04b0c84a51a4f0b02f32d`
因环境中不存在 `python` 命令而退出127，setup 脚本和 Lean 当时均未执行。
改用已有的 `python3` 后，任务 `d645a21b79ba4f8e8060c7a6b5c5d23b` 成功；
设置脚本和证明源字节未改，工作目录为
`/workspace/f031-row17-d10-20261208.g_z6d0gh`。
证据见 [SETUP_TRANSPORT.json](SETUP_TRANSPORT.json)。该命令问题不计为 Lean 证明失败。

实际后处理任务 `cefd0fd19db64828bb4519261c11eb55` 已 exit0。
它读取编译后声明的 type/value，结果为：

| 实际审计项目 | 结果 |
|---|---|
| 数值、切片、take13、完整精确等式及完整上界 | **5个根** |
| 项目 DAG | **1447个声明节点** |
| 新 `originalRow17_numeric` 直接闭包 | **561个项目声明节点** |
| 指定必要供应者 | **16个全部可达**，含旧 D10、旧 logWidth、tailInner、tailLeaf、outer 与本轮固定 log 比较 |
| 旧 `originalLeaf0_numeric` | **未被新数值根消费** |
| 项目 axiom / 禁用依赖 edge | **0 / 0**；公理仅为已允许的标准公理 |
| 实际项目 imports | **86个**，其中84个旧对象 pin 全部匹配 |

因此本轮已实际确认新的叶界消费的是旧算术和解析供应者，而不是借旧完整前缀的间接依赖掩盖未接线。
DAG gzip 的 SHA256 为
`612a7b4d4d4b518ff7085f69ec75c608b2abab0ecbb2d5ee5f705443316fdec2`。
上述实际审计继续保持一个原ID17的数值覆盖；没有因供应者节点或 imports 数增加而增加原叶计数。

### 4.1 源审查与实际对象绑定

独立源审查 [SCOPE_AUDIT.json](SCOPE_AUDIT.json) 有7项固定输入、32项有限检查、
8项数学源审查，全部通过，issues为空。任务 `c66ac1c9f1584b90b534b6bf2bf2928a`
把这些字节绑定到实际 strict/kernel、DAG、公理及导入回执，输出
[SCOPE_VALIDATION_BINDING.json](SCOPE_VALIDATION_BINDING.json)：11327 B，SHA256
`a1d28ddd7c089e2b54742cc6cf5dbfd89252c08561ffd21f79f581e2f89b9920`。
原 PRECHECK、COST_FRONTIER、SCOPE_AUDIT 保留审查时的历史状态和字节；后置绑定完成其验收对应，
不通过改写旧审查记录来制造已验证状态。

[NEW_OBJECT_IDENTITIES.json](NEW_OBJECT_IDENTITIES.json) 记录以下三个普通对象：

| 模块 | 源码 SHA256 | 对象 SHA256 |
|---|---|---|
| `Row17D10` | `e28078c2de711774030350f7ef5c2854237dfccc2cdfa6c744d2c66f68e0ffc6` | `cbcf710ff390cb846d910b7c2f95da60c1ebfd7a648f7c0402593f4e5c28fa3d` |
| `Prefix13Split` | `b277e369318e2e468b385c33f15d9f98b64d124939bdac62aee509557c306598` | `7dd0a72c8736528204e724eba0a51f712a9533659157eec29b83cfcd9a1e33d8` |
| `Prefix13Acceptance` | `39a5550f03b7dcc6150a70b962ba7ffd5590678e3d399c17bd9375a745e84c98` | `ed73d0f92c8b2280623138d72ade189fab714f196a2d0256a8e8c5c65969058c` |

五个独立验收根的公理都是 `propext`、`Classical.choice`、`Quot.sound`。
三个字面 take/drop 等式无公理；余项长度声明只有 `propext`。
详见 [AXIOMS.json](AXIOMS.json)、[DAG_SUMMARY.json](DAG_SUMMARY.json)
和 [VALIDATION.json](VALIDATION.json)。实际项目对象总字节数为86929200；
验收诊断文件本身另有3472 B对象，没有把它误计为一个项目导入。
六个编译阶段的最大 RSS 为4637888 KiB。

工具链和已付依赖继续固定：

| 项目 | 固定身份 |
|---|---|
| Lean | `4.33.0-rc1`，`62eed1db4d67327ec8120be05f1a1b0847d74561` |
| mathlib | `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` |
| goldbach | `09b97db5764ade1246bfb77206baa1b124760958` |
| cache tool | `aa43d92eeedb77234f4ab1a4be7aad9dab27341e` |

strict 保留 `-DwarningAsError=true`、`-DmaxRecDepth=20000`、`-DmaxHeartbeats=4000000`，
没有放宽 lint 或改用 native_decide。完整命令、源对象哈希、逐阶段日志及 `/usr/bin/time -v`
指标均在原始 `ROW17_PREFIX13_ACCEPTANCE_1_VALIDATION.json` 与 `metrics/` 中。

### 4.2 实际对象增量归档与新目录恢复

归档恢复任务 `c678a746fcc944bb9eaa393ec3f2ea5f` 成功。
[ARCHIVE.json](ARCHIVE.json) 对应49个缓存成员、解包总计1377731 B，含三份新源码和三份普通对象。
完整 manifest SHA256 为
`5323ec5c8f1ded4f2e7e7e35d430e57f5b77e4f88beee07f6b6d2d4d21fdadce`。
对象分块 `bundle/objects.tar.gz.part00000` 为586752 B，SHA256
`dd2b6fc13c1eae6afe506dcf999d74bb6d14da6051984395e7922c4a5e390a60`。
包括 manifest 与 SHA256SUMS 的三个资产总计602199 B。

恢复目录为 `/workspace/f031-prefix13-restore-20261208.ibr2r4fd`。
[CHECKPOINT.json](CHECKPOINT.json) 的实际状态为
`DELTA_RESTORED_IMPORT_KERNEL_PASS_WITH_EXISTING_IMPORTS`：

| 恢复阶段 | 秒 | 退出码 |
|---|---:|---:|
| 归档校验与恢复 | 0.318 | 0 |
| 实际 import Prefix13Acceptance | 14.410 | 0 |
| Row17D10 独立 kernel | 10.699 | 0 |
| Prefix13Split 独立 kernel | 7.446 | 0 |
| Prefix13Acceptance 独立 kernel | 7.545 | 0 |

三份新对象在恢复目录中均为普通文件，逐源、逐对象字节一致；86个实际导入指纹全部匹配。
84个旧项目对象、七个既有私有名称工具文件继续借用固定环境，旧对象重建数为0。
三份项目控制文件也保持指纹。**本包是有已固定旧依赖的增量包，独立完整环境为 false，
GitHub Release 上传为 false**。不把增量恢复通过改写成从空环境独立重建通过。
完整恢复输出在 [RESTORE_RAW.json](RESTORE_RAW.json)。

[backup_restore.py](backup_restore.py) 与 [export.py](export.py) 保存实际执行脚本。
对应本轮回执的调用为：

```text
python3 backup_restore.py /workspace/f031-row17-d10-20261208.g_z6d0gh b07acd96157e7c274eb63b6fb3cdbced277620ca85920370728969046fa3e4be
python3 export.py /workspace/f031-row17-d10-20261208.g_z6d0gh
```

这些调用需要所记录的旧环境与匹配对象。已有 bundle 的身份检查可独立执行，
但身份检查本身不会运行 Lean 或 kernel，不能替代上面的真实恢复回执。

### 4.3 导出传输与本地字节检查

导出任务 `e21631a7fdf140dca8d1cc974e44d7f7` 生成56个成员的导出包，874663 B，SHA256
`40cff9ce55e328f6e14199ec0c14c859097d451f699d2cc9c51303f403772947`。
传输任务 `1a7da1c9b3674d78a1d3952aba48f1cb` 的14个字节页按偏移重组后，
整体 SHA、长度与所有成员的长度/SHA均已匹配。
[EXPORT_INDEX.json](EXPORT_INDEX.json) 与
[TRANSPORT_VERIFICATION.json](TRANSPORT_VERIFICATION.json) 记录这些身份。

本地工具对49个缓存成员也返回 `ARCHIVE_VERIFIED`，详见
[LOCAL_BUNDLE_INSPECTION.json](LOCAL_BUNDLE_INSPECTION.json)。该本地字节检查如实记录
`lean_verified=false`、`kernel_verified=false`；远程的实际 strict/kernel 和恢复复验在各自回执中，
不能把两种验证类型混写。README、导出索引及本地传输检查是后置说明，随本 Git 证据目录保存，
不声称对象缓存包包含它们自身的后置结果。

## 5. 三条同叶路线与已经累计替换的条件预算

本轮只比较原 ID17 的三条路线；已经足够的复用路线通过后停止筛查。

| 路线 | 本叶 Q80 分子 | 条件剩余裕量 | 未付工作与选择 |
|---|---:|---:|---|
| 旧 D10、旧 inner、固定 log 比较、旧 outer 乘4 | **64502646895657528** | 约 **`3.31282376353e-6`** | **选择**；固定原叶比较与消费者，无新点/log值/ceil证书 |
| 同叶 D10 加新精确 x-log 和新 outer 标量 | 42369994106666920 | 约 `3.33113146482e-6` | 严格充分；多一个精确 x-log 值和新 outer 认证，本轮不需要 |
| 原单 fringe primitive 收费流程 | 原保存候选156641437525402804 | 条件值约 `3.23660834225e-6` | 原解析框架已付，保存整数的实际 reader/query/primitive 绑定尚未支付；本轮不启动 |

第一路线初查曾用旧 prefix6 的较宽 x-log 上界，得到同族收费 `84633928991131377`。
随后找到上述旧 leaf0 outer 的直接复用，界更小且省掉新的外层标量认证，因此不实施前一个写法。
它只是同一 D10/完整盒机制的算术细化过程，没有成为另一个独立证明路线。

第二路线在原精确 log 算法中，仅对 `1314/721` 作一次有限筛算，得到
`[725587680188926717416384,725587680188926717416451]/2^80`。
这一未选筛算未形成 Lean 证书，也没有触发表、网格或积分生成。
旧 y-log 区间已有验收；其较窄数值不能成为在严格预算已经满足后强制新增认证的理由。

第三路线的 `Leaf.box_sound`、fringe 与 outer 解析接口真实存在。
要将原保存候选整数用于实际本叶，还须提供相应的真实数值查询/primitive 收费证明与绑定。
本轮没有找到已付的这一整数绑定，不把保存 JSON 当作 Lean 回执；
也不因选用快捷消费而否定历史点表、递推或 primitive 已有验收。
其完整恢复、适配和验证成本仍未知。

预算从当前已接受 prefix12 开始，**没有退回未替换的原 trial2 账本**：

| 累计项目 | Q80 整数分子 |
|---|---:|
| 原前十二项候选收费和 | 1069109306901364624 |
| 已接受 prefix12 收费和 | 2113029245830290858 |
| 已累计的十二项替换 delta | 1043919938928926234 |
| 轮前条件全域分子 | 144431250636749977075190 |
| 原 ID17 候选收费 | 156641437525402804 |
| 本轮选中替换收费 | 64502646895657528 |
| 本轮替换 delta | −92138790629745276 |
| 替换后条件全域分子 | 144431158497959347329914 |

保持其余 trial2 候选收费及原 G1–G4 条件账本不变，ID17 替换分子允许的严格最大整数为
**4069460830457180781**。
选择的界充分满足该门槛；没有追加其他裕量要求来拒绝严格可行的候选。
替换后的精确条件裕量为：

```text
488944148454010454576957395152891253481219 /
147591355096220122794678061909935321513984000000
≈ 3.312823763527682e-6.
```

这仍是**条件准入账本**。它不证明剩余11295项实际积分的充分总上界，
不认证 G1–G4 实际端点，也不支付真实增益、两份独立误差或最终密度组装。
所有精确整数、三路线及选择边界见
[ROW17_REUSE_SCREEN.json](ROW17_REUSE_SCREEN.json)。

## 6. 实际终端限制与既有恢复边界

本轮减少未付工作的原因，是当前原叶恰好满足旧 D10 参数门、旧 z 区间和旧算术的比较条件。
现成供应者已经足够，所以只证明必要的固定适配。
这项成功条件不能外推为所有后续叶都可沿用同一个参数门、同一个 log 比较或同一个收费。
单叶数值模块、完整前缀消费者和恢复归档仍有真实编译与维护成本，完整剩余域的最低总成本尚未确定。

本轮没有准入任意 Rect 框架、下一叶数值任务或批量积分作业。
下一原 ID13 必须依据自身原条件、真实可复用供应者和剩余严格预算重新比较，
不能由当前 ID17 的充分界直接继承准入。

原四项成本仍为 `U0 = 4/Theta + I1 + I3,c + I3,t`；历史实际根
`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`
继续保留验收，其中 actualCompactThird 就是本轮的同一个 originalCompactThirdCorrection。
原剩余实际积分的充分数值总控、四成本兼容对象、真实增益、双误差与密度消费仍为独立缺口。

以下原全域路线沿用已接受的历史成本边界，不重新扫描或恢复：

| 路线 | 已付证据 | 继续保留的未付部分 |
|---|---|---|
| 原16384 primitive | 原163840动态点节点/640块；9216积分区间 | 兼容 reader、154624积分区间、实际累计/外层/全域消费 |
| 细表加 cross2048 | 原完整点表及条件筛算 | 精确 reader/查询适配、20480积分区间和实际汇总 |
| 细表加 local512 | 原完整点表及条件筛算 | reader、同方向增量积分语义/边界适配、5120积分区间和真实消费 |
| 历史三维 SourceForest | 原实际积分端点与回执 | 精确对象、域并差集、同核及收费连接；不能与二维叶数相加 |
| 原四成本根 | 历史 strict/kernel/公理验收 | 已记录九个兼容模块/对象入口恢复及后续真实消费 |

完整成本判断见 [COST_FRONTIER.md](COST_FRONTIER.md)。
旧兼容恢复边界继续引用
[FOUR_COST_RECOVERY.md](../F031Prefix9D10Acceptance20261208/FOUR_COST_RECOVERY.md)；
该跨轮链接指向 Git evidence 的兄弟目录，不能把当前单个导出包说成独立完整环境。
旧入口没有恢复成功，并不证明其他未枚举环境或归档绝无对象。
本轮没有出现授权重新探测的新入口，不重试九个缺失模块的旧连接、不全缓存扫描、不展开 G19 大归档、
不重建父闭包，也不重新探测旧 Release 写通道。
对象备份、Git 中归档与 Release 资产分别记录，当前不把一个对象包称为 Release 上传。

本轮无 B/C/G19 的证明、缓存或任务改动，全部历史验收和 S2 延后目标保留。

## 7. Terminal delta

| 字段 | 本轮边界 |
|---|---|
| 活动阶段 / 根 | A/F031，S1 `b=3/4`，服务原 F037 实际密度 |
| 唯一具体原叶 | 固定 DFS 第13项，source ID17 |
| 轮前实际缺项 | 11296项实际余积分的充分总控；四成本兼容对象、真实增益、双误差、密度组装 |
| 直接复用 | 公开 D10、原 cap/核/盒质量、旧 leaf0 同 z 的 inner 与旧 outer 标量 |
| 必要新证明 | 固定 row17 的参数门/原实际积分比较、`logX17≤2logY0`、同一完整积分的 prefix13 消费者 |
| 新点 / 精确 log 值 / innerceil / outerceil 证书 | **0 / 0 / 0 / 0** |
| 本叶实际系数与复用边界 | 实际非对角系数4；旧 leaf0 只提供解析 outer 标量，未转移旧叶覆盖 |
| 唯一新增数值覆盖 | **[17]**；旧十二项不重计；六份实际贡献对应原前十三项 |
| 新几何 / 新分区 | **0 / 0** |
| 当前原余项 | **11295项实际积分**；当前充分界未支付它们的总数值控制 |
| 原 F / S1 新闭合 | **0 / 0** |
| F031 / F037 | **OPEN / OPEN** |
| 下一交接 | 原 ID13 只记录身份；须重新有界准入，或依据新具体入口比较既有全域恢复 |
