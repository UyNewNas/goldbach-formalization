# A / F031：仅原 source ID11 的复用准入

日期：2026-12-08（Asia/Shanghai）。已核本地与远端父提交
`3addfa521b5bcd1ea6a1c0df74f93a87f0a86da3`，仓库
`UyNewNas/goldbach-formalization`，分支 `codex/p1a-line-a-20261130`。
本文件记录编译前的具体选择；新数学验收与对象恢复必须另有实际回执。

## 1. 冻结目标与实际消费者

活动阶段为 S1 `b=3/4`。F031 的原四项成本
`U0 = 4/Theta + I1 + I3,c + I3,t` 服务同一物理 rho 的 F037 密度。
保留原1106公式、S2 `b=0.74816865`、原核/域/排序/cube/截点、真实系数、
两份独立误差及全部既有验收；本轮无B/C/G19证明、缓存或任务改动。

原稿锚点复用
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，
`paper/release-20261106/en/numerical-appendix.tex`，blob
`428e5fb4cd92b01b72119d795b8eeb01c67e3ccd`。
公式锁为 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458` 的
`docs/FORMULA_LOCK_1106.md`，没有修改或重新命名原公式。

当前实际根为
`ImbalancedChen.P4AOriginalCompactPrefix11Split.originalCompactThird_le_prefix11_add_fixed_dfs_drop11`：
`originalCompactThirdCorrection ≤ q80 424713039429753032 +`
原 `fixedRows.drop 11` 的 **11297项实际积分和**。
原完整分区几何已验收。本轮只消去这一余项列表的第一项，唯一数值ID为11，
不重计原前11项，不新增几何覆盖。

冻结trial2归档来自提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3` 的
`verification/p1a-line-a-20261130/evidence/F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz`。
archive SHA256 `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989`；
trial2 SHA256 `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf`；
原tree SHA256 `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31`。
本轮几何审查从固定Git字节核对这些来源。

## 2. 同一个原ID11与不可省的几何

原ID11在固定DFS的零基位置11。原字面行是
`[36034314240,45361397760,36034314240,45361397760,"44936068489380759",3]`，
XY共同分母805306368000。具体实际叶为

```lean
def row11 : Rect :=
  ⟨2291/51200,721/12800,2291/51200,721/12800,1/100,721/12800⟩
```

raw路径为 `11306→11049→229→10→9→8→7→-12`。
raw的y上界159383552000/DEN仍为rho，与字面45361397760/DEN不同；
使用已接受的 `region_normalize`、原 `y≤x` 及固定分区身份，不宣称字面相等。
`leafRegion`只用XY；`toRect`的占位z不需要和上述完整Rect字面相等。

原 `zcore row11 = 2291/51200`，`zmax row11=721/12800`。
原producer已有三piece：
`[1/100,2291/51200]`、`[2291/51200,193/3584]`、
`[193/3584,721/12800]`。
本轮只沿原zcore分为两段；后两段统一以已有basePlane给出合法的较粗majorant，
仍须在当前实际盒上证明 `check ... basePlane .base=true`。
不以原hull末段plane相同为假设，不新增XY切分或z切面。

## 3. 三候选与准入决定

整叶 `A0=97/200`、`C0=-11/8`，旧参数门
`41733/5768 < 19/2`；旧D95/D10常数界不能直接延用。

| 本叶具体路线 | 外层Q80候选分子 | 条件预算 | 未付证明与决定 |
|---|---:|---|---|
| D7常数整叶 | 29578701009240792321 | FAIL | 超过充分门槛，拒绝 |
| D7加已接受quadratic衰减，同一整叶 | 5251142481529572007 | PASS，余量约2.89507521573e-7 | 需一个D7端点及具体常数z权重积分桥；保留有效候选，本轮不选 |
| 原zcore两段D9/D7 | 1688316206400537826 | PASS，余量约3.23660834225e-6 | **选择**；两个旧cell端点实例、原slab_split与同型盒质量/半盒积分、一次outerceil |

本叶严格允许最大Q80整数分子为 `5601135599332315803`；
它以其余trial2收费及原G1–G4条件账本不变为前提。
不能用这些条件数值支付实际余积分或真实G端点。

选择第三路基于已接受 `slab_split`、`integral_boxWeight`、
`diagonal_half_proxy_sound`、`outer_rounding_sound` 的同型接口复用，
避免新增一类z权重积分，并保留后续预算。
第二路也是严格可行的候选，不增加额外“安全裕量”门槛；候选完整编译时间均未知，
不按端点个数、源码行数或更锐数字单独判断最优。
本次也实际检查了 `integral_box_tensor`、`box_fubini_z`、`xy_mean_mass`
的已编译类型（SUPPLIER_INTERFACE_PROBE.json），不是因为未找到它们才拒绝第二路。

## 4. 必需的新有限实例及复用边界

旧 `Part4ActualThirdTailBound` 的 `D10DyadicListCertificate.all_cells`
和 `eval_one` 已接受；本轮只局部访问现有private名称，不复制递推或新建表。
cell13右端s=7和cell17右端s=9给出两个必要的具体normalized gap实例：

- D7 Q80分子 `3393575077785067821`。
- D9 Q80分子 `4341968680965807`。

原core段旧参数门 `173455/18328≥9`；fringe段门 `41733/5768≥7`。
两段均直接使用同一原basePlane、反单调性及原核比较。
x/y相同，按已接受对角半盒定理保留系数2；不能删除原 `z≤y≤x` 限制。
两段内层ceil分别为 `337161164707034948` 和 `15594152279177084297`，
合计 `15931313443884119245`；求和后只做一次外层ceil。

x/y对数区间都直接复用已接受的
`P2OriginalCompactPrimitive2DRow10D95.row10LogWidth_values`，
不新增对数算法或重证该有限事实。
最终具体数值目标为

```lean
originalRow11_numeric :
  (∫ t in leafRegion row11, compactKernel t) ≤ q80 1688316206400537826
```

随后仅将 `fixedRows.drop 11` 精确拆成row11加drop12。
目标prefix12分子 `2113029245830290858`，仍保留 **11296项实际余积分**，
下一原ID是 **17**。两个gap端点实例不算两个叶，也不把原11项重新计数。

本轮复用旧一般分析、积分、递推及固定分区已经足够，不开发新的非平凡通用数学。
PaperLib门沿用项目供应者优先的结论，不为这两个固定数据实例重复外部搜库。
现有82个导入对象、3个目标gap源字节和OpenPrivate旧对象已实际核对，
详见SUPPLIER_CURRENT_BINDING.json；不重编旧依赖。

## 5. 验收与停止条件

仅新增 `P2OriginalCompactPrimitive2DRow11D7D9`、
`P4AOriginalCompactPrefix12Split` 和诊断 `Prefix12Acceptance`。
私有共享helper只服务固定row11的两段，不新增公开任意矩形框架。

在隔离overlay中使用固定Lean4.33.0-rc1、固定mathlib/goldbach，
目标模块strict编译、独立leanchecker、公理与实际type/value DAG审计。
新数值根须实际消费D7、D9、原all_cells、row10 log、slab_split、
半盒、盒质量和外层取整；不能只经旧prefix看到供应者。
完整原积分的prefix12精确等式独立验收。
全部源码、失败尝试（如有）、日志和真实对象以现有缓存工具
`aa43d92eeedb77234f4ab1a4be7aad9dab27341e` 归档，
新目录恢复并实际导入/内核验证后再提交。

同一原因两次失败后停止重复尝试并诊断。验证前新增已接受覆盖为0。
不重探既有失效四成本缓存/Release入口，不启动旧primitive/cross/local批量任务。
本轮有限成功不准入无界逐叶复制；原全域最优剩余成本仍未知，
详见COST_FRONTIER.md。下一ID17须按其自身原门与真实供应者重新审查。

## Terminal delta（编译前）

`S1 b=3/4 / A-F031→F037 | 原ID11及prefix12 | 11297实际余项、四成本兼容对象、实际增益/双误差/密度 | 原all_cells13/17、row10 log、slab_split、半盒/盒质量、prefix11 | 候选待验收 | 新覆盖目标仅[11]；gap实例2，几何0 | 若验收余11296 | 原F/S1新闭合0/0，F031/F037 OPEN | 下一原ID17重新核条件或按具体新入口恢复全域供给`

