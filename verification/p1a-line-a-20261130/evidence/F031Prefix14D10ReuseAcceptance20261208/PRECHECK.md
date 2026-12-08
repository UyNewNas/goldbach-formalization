# A/F031 原 ID13：复用准入与验收前界限

日期：2026-12-08（Asia/Shanghai）。仅 S1 b=3/4 / A-F031→F037。
本地与远端实际 head 均为 `fde7400212b22e5c953651682fb343b9c066da7e`，
树为 `c85ee2a89348d1e2cba014851b6e3045215c2dd7`，轮前工作区干净。
原1106公式、S2 b=0.74816865、物理rho/核/C/排序/cube/截点/系数及两份独立误差不变。
本轮只准入原 source ID13，不准入下一叶、批量任务、泛型 Rect 工程或其他主线。

## 原始目标、来源与实际消费者

原稿固定于 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，
`paper/release-20261106/en/numerical-appendix.tex` 的 directed arithmetic、integral enclosure、upper density。
原 F031 由 `short@3d34cbc3cd9982c6664e3666f6edf6299f45a458:docs/FORMULA_LOCK_1106.md` 固定：
`U0=4/Theta+I1+I3,c+I3,t`。紧积分完整域与边界收费不能省略；尾项和独立误差分别保留。
本轮实际读取冻结原文与公式锁，复用已核同版技能的成本、两阶段、终端及 bulk 必要性规则。

当前真实叶级消费者为
`ImbalancedChen.P4AOriginalCompactPrefix13Split.originalCompactThird_le_prefix13_add_fixed_dfs_drop13`。
实际编译后的 type/value DAG 显示它使用原 `originalCompactThirdCorrection`、`compactKernel`、
固定 `fixedRows`、旧 prefix12 和实际 `originalRow17_numeric`。
根仍有11295项原实际积分。历史四成本消费者为
`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`，
最终仍需原 F037 同一物理系数密度，不能以候选标量或自由系数替代。
当前 prefix13 证据为 `F031Prefix13D10ReuseAcceptance20261208`：5根、1447项目DAG节点，
新leaf根561节点；86个实际项目对象、86929200 B。上一轮的6个成功strict/kernel阶段48.632秒。

当前已接受原source IDs为 `0,1,2,3,4,5,7,8,9,6,10,11,17`。
同一原分区已支付几何；下一条原ID13是固定DFS零基位置13，前沿未变。
其原trial2行来自固定归档提交 `0342e015d83ae2f2afbec67770dc90fa1a4e64d3`：

```text
[45361397760,64015564800,12716605440,17380147200,"99859735597100359",2]
```

归档SHA256 `326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989`，
trial2成员SHA256 `32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf`，
原分区树SHA256 `4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31`。
路径 `11306→11049→229→228→20→14→12→11→-14`，raw与normalized字面一致，坐标分母805306368000。
原ID13的具体Rect为
`⟨721/12800,407/5120,1617/102400,221/10240,1/100,221/10240⟩`。
原hull仅basePlane `(153/256,0,0,-3/8)`，原producer按zcore=1617/102400形成core/fringe两段，
zmax=221/10240；此次统一的原叶上界不需要重证这两段的积分拆分。
实际域仍为 `C∩box`；完整box含有z>y的点，不能把实际域换成整个盒。
本叶不对角，物理系数4；前五份旧贡献的x上界≤本叶x0，ID17的y上界=本叶y0，
旧实际叶不覆盖本叶内部。下一原ID53仅记录既有DFS身份，未筛其域或参数门。

## 复用准入：同一原叶的三个有界方案

1. **选择：整叶 D10 + 旧 leaf0 inner/outer 标量。** 原域识别、cap/参数门、两个固定log比较、
   倒数z宽比较和实际积分消费者必要；新增gap/log值/innerceil/outerceil证书均为0。
2. 原两段分别 D10：可保留同一充分标量，但会多支付split、分段可积性及两份实际比较；
   当前全盒basePlane门成立，分段不是取得本轮充分界所必需。
3. 原两段 primitive/查询收费：原保存候选99859735597100359本身不等于实际积分验收；
   尚需精确reader/query/primitive绑定。其已付通用解析接口保留，未付全链成本未知。

根、数值审查和独立预算审查分别用精确Fraction核对以下前提：
`A0=1017/2048`、`C0=-11/8`，整盒参数门`38249/1768≥10`。
原cap有效，实际比较使用已有 `actual_kernel_le_proxy` 并从原C抽取排序。
既有实际 `OriginalThirdTailActualIdealSourceOnly.actual_d10_le` 与实际gap反单调性给出旧整数上界
`G=1053377669279429/2^80`，不新建实际gap端点。

设 `L0=log(1617/1024)`，则：

```text
xratio =2035/1442 <=1617/1024，差123937/738304>0；
yratio =2210/1617 <=1617/1024，差351649/1655808>0；
W13 =11860/221 <=2*(59300/1617)=2*W0，差7032980/357357>0。
```

因此 `Lx13≤L0`、`Ly13≤L0`。旧
`P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailInner_literal`
已给出 `ceil(W0*1053377669279429)=38630362268565331=I0`。
旧 `outer_rounding_sound leaf0 true I0` 与 `tailLeaf_literal` 给出
`2*L0^2*q80(I0)≤q80(16125661723914382)`。
新原叶全系数4的非负盒majorant满足：

```text
actualIntegral13 <=4*Lx13*Ly13*W13*G
                 <=8*L0^2*q80(I0)
                  =4*(2*L0^2*q80(I0))
                 <=q80(64502646895657528).
```

只消费旧标量算术，不使用旧leaf0或row17实际积分界作为几何覆盖，不将diag=true用于本叶实际核。
不额外追求更紧小数；当前充分预算已通过。新源码仅应公开具体row13、原域身份和实际numeric根，
其他固定适配可为private，不扩任意Rect API、不重建旧soundness或工具。

## 累计预算与严格边界

预算从实际prefix13开始，旧十三项替换均计入：

| 项目 | Q80分子 |
|---|---:|
| 原前十三项候选和 |1225750744426767428|
| 已接受prefix13和 |2177531892725948386|
| 已累计替换delta |951781148299180958|
| 当前条件whole |144431158497959347329914|
| 原ID13候选 |99859735597100359|
| 严格允许的最大ID13替换整数 |4104817919158623612|
| 选中ID13替换 |64502646895657528|
| 本轮delta |−35357088701442831|
| 候选prefix14 |2242034539621605914|
| 更新后条件whole |144431123140870645887083|

更新后的条件裕量精确为
`493260708286744176422696386622352757481219/147591355096220122794678061909935321513984000000`
约`3.3420704618178332e-6`。这不认证剩余实际积分、G1–G4实际端点、实际策略密度或最终主定理。
原积分全域/9个兼容模块恢复等仍有效的历史成本边界引用上轮COST及其固定证据；
不重复失效入口探测、不以单叶吞吐外推整个余域、不准入bulk。

## 精确目标、验收与停止条件

本轮唯一新具体数值目标：

```lean
(∫ t in leafRegion row13, compactKernel t) ≤ q80 64502646895657528
```

立即接入同一完整原积分：

```lean
originalCompactThirdCorrection ≤ q80 2242034539621605914 +
  ((fixedRows.drop 14).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

固定DFS的drop13→[row13]+drop14、take14和完整精确等式必须真实保留。
验收根为新numeric、实际slice、take14等式、原完整积分等式、完整上界五根。
新3个模块使用pinned Lean4.33.0-rc1、原strict flags和独立leanchecker；仅新增闭包。
实际DAG从新numeric根追到旧D10、旧log/inner/outer、原核/盒质量与本轮固定比较，
不能仅借完整prefix间接含有旧供应者。新numeric闭包不得调用旧leaf0/row17实际积分端点。
核transitive axioms、源码/对象/导入身份，再用既有cache工具归档并新目录import/kernel复验。
当前prior import identity SHA256 `37a345f277943ace76d4fb22f70fc7590006325c0f11323b5b550f8cec49ae4d`；
prior manifest `5323ec5c8f1ded4f2e7e7e35d430e57f5b77e4f88beee07f6b6d2d4d21fdadce`。
预计实际项目imports88，86旧pins逐个匹配；3新对象均须普通文件，诊断模块不自计项目import。
同根原因失败两次即重评；不靠新增假设、关闭lint、扩大证明范围或修改旧验收消除失败。
禁止new axiom/sorry/admit/native_decide/unsafe。无B/C/G19写入、任务启动/取消或旧对象重建。

本文件是准入记录，写出时本轮新Lean目标尚未编译接受。若完成，唯一新增ID为[13]，
前14项合计七份实际贡献，余11294项原实际积分；新几何0，原F/S1终端闭合0/0，F031/F037仍OPEN。
原审查字节保持，后续实际状态由VALIDATION、SCOPE绑定和CHECKPOINT分别记录。
