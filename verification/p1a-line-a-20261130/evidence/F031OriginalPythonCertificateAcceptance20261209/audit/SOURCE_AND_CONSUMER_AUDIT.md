# F031 ORIGINAL 证书与实际消费者审查

## 结论

**可以用一份完整 `drop18` 证书，一次接入全部 11290 个剩余实际积分，同时原样复用已接受 prefix18。** 最小路线是现有 `Leaf.box_sound`、新的极薄逐行／列表求和连接和现有 prefix18 余项恒等式；不需要经过 block443，不需要重新构建切分树或引入新几何框架。

本审查结论为 **SOURCE/SEMANTICS REVIEW PASS，条件证书边界明确**。Python 包绑定到了真实原数据；新 Lean 消费者仍含 `hSource`、`hGeometry`、`hNumeric`、`hSum` 四类有限前提。它应记录为 `LEAN_CONDITIONAL_CERTIFICATE`，并在使用政策标签 `LEAN_CONDITIONAL_NUMERIC` 时一并列明这些前提。当前新无条件数值叶覆盖仍为 **0**，实际无条件余项仍为 **11290**；本审查不登记 F031/F037 闭合。

审查基线为 `d0d4ac8af1244716b078fac1776f8f7dc5c00cba`。规则是插件 0.1.10 的 `python-numerical-certificate-policy.md`。本审查只读取源码、现有回执和导出数据，做数据身份及少量标量核对；没有编译、数值大表求值、primitive 构造、box 重算或仓库修改。完整源文件哈希、已接受对象哈希和以下声明的完整原类型在同目录 JSON 中。

## 1. 固定 F031 的真实对象

冻结稿来源记录为 2026-11-06 numerical appendix，仓库 `UyNewNas/chen-imbalanced-semiprimes`，提交 `b09e5791235ea2249ebc100db9d728251b276efa`，路径 `paper/release-20261106/en/numerical-appendix.tex`。此来源来自已有 `F031OriginalForestCandidate/README.md`；本轮直接核对的是已接受实际 Lean 域、核和冻结端点，没有声称重新下载稿件。

`OriginalThirdFiniteReserveSourceOnly.originalCompactThirdCorrection` 最初定义为两个原闭序域之差上的原 gated kernel 积分。已接受的
`OriginalThirdCompactEndpointSourceOnly.originalCompactThirdCorrection_eq_literal_closed_compact`
将它精确连接到：

- 域：`1/100 ≤ z ≤ y ≤ x ≤ 19/96` 且 `x+y+3z ≤ 299/500`；
- 核：`4 * (fbar((299/500-x-y-z)/z) - fbar((actualExtendedThirdBufferedCap 0 x y z-x-y-z)/z)) / (x*y*z^2)`；
- `fbar` 是实际 negative-delay lower factor，原来在 2 以下的零延拓保留；
- 原理想 cap、old-cube 门、严格／非严格边界桥和零测度面全部保留。

固定可读 compact 槽为 `11960259849166 / 10^14`，见 `P2StageOneUpperBudget.readableBase`；更强的原 Q80 槽为 `144590669409566793572719 / 2^80`，见 `P2OriginalCertificateBudget.baseUpper`。四个原正成本是 `2000/299`、`7179974843999672947/2^73`、该 compact 项、`Tnew=319683857488126290909150567/2^111`。本轮只处理 compact 项。

## 2. 原 Q80 box 界已经支付什么

| 项目 | 已包含在每行 trial2 Q80 upper 内 | 实际定义依据 |
|---|---|---|
| 原核的系数 4 | 是 | 普通矩形最终倍率 4 |
| 对角格对称半权 | 是 | 同一含系数 4 的实际核，矩形上界用倍率 2；不应再乘／除 2 |
| 全部原 z 子段积分 | 是 | 所有 core/fringe `U` 先累加 |
| reciprocal 变量变换 | 是 | `r=1/z`，区间 `[1/zH,1/zL]`，吸收 `dz/z²` |
| x/y 对数权重 | 是 | 原 `logarithmic_width` 两个有向上界 |
| 外层取整 | 是 | 累加后仅一次 `ceil(total*Lx*Ly*k/Q²)` |
| `Tnew` 的低 z 尾项 | 否 | compact 与 tail 的已接受分拆另加一次 |
| density reserve `u` | 否 | 原 finite functional 近似使用 `u/4`，其余 `3u/4` 仍另行保留 |
| compiler reserve `u` | 否 | 独立 reserve，不能由 compact 数值余量删除 |

两份 reserve 数值相同而用途不同：
`u = 145007961227048312210593427530128000784681 / 11807308407697609823574244952794825721118720000`。
`finiteFunctional_le_compact_add_Tnew_add_original_density_quarter` 的结论仍是实际 finite functional ≤ compact + Tnew + u/4，且带原 buffer/mesh 的存在阈值与后续全称参数。Python compact 界不消除这些阈值、算术密度、同一筛权或独立误差义务。

## 3. 已接受实际消费者的完整参数边界

### 原 Leaf

```lean
box_sound (R : Rect) (ps : List ZPiece)
  (hg : leafGuard R)
  (hc : zmax R > 1/100 → chain R (1/100) (zmax R) ps) :
  (∫ t in leafRegion R, compactKernel t) ≤ q80 (boxCharge R ps)
```

`leafGuard` 需要正 x/y、严格正宽、x1≤19/96、对角或 `y1≤x0`、两份原 `logGuard`。`chain` 对每段要求严格递增、终点不越界、不能跨未分开的 zcore、原 `Cap.check=true`、对角 above 分支的 plane.b=plane.c，最后必须准确结束在 zmax。它没有把完整域覆盖或 cap 有效性藏入数值前提。

`leafRegion R` 只读取 XY，并与原 `compactRegion` 相交。`boxCharge` 使用由 XY 派生的 zmax/zcore、`withZ` 和原整数解释器；父 Rect 的 z0/z1 不参与原链的实际端点。因此当前导出把父 `lean_rect` 规范成 `toRect` 的 `z0=z1=0` 是正确的；全部物理 z 端点保存在 `Row.pieces`。

### 原树与固定列表

```lean
integral_eq_sum_closedLeaves (tree : ClosedCutTree) {s : Set Point}
  (hs : MeasurableSet s) (hsub : s ⊆ compactRegion) :
  (∫ t in s, compactKernel t) =
    ((closedLeaves tree s).map (fun c => ∫ t in c, compactKernel t)).sum

originalCompactThird_eq_fixed_dfs_integrals :
  originalCompactThirdCorrection =
    (fixedRows.map (fun b =>
      ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

`fixedRows.length=11308`，`(fixedRows.drop 18).length=11290`。`toRect` 将四个原整数 XY 坐标除以 `805306368000`，然后补两个零 z 字段。其实际域桥为 `regionBounds_eq_leafRegion_toRect`。切面由现成零测度证明处理；这里无须新证闭盒字面不相交，也无须另建 Nodup 前提。

### 原 prefix18

已接受的前 18 个原 ID 顺序是
`[0,1,2,3,4,5,7,8,9,6,10,11,17,13,53,14,54,15]`。
其完整积分恒等式保留 11 个既有 grouped/single 实际贡献，再加所有 `drop18` 实际积分。精确数值消费者为：

```lean
originalCompactThird_le_prefix18_add_fixed_dfs_drop18 :
  originalCompactThirdCorrection ≤ q80 2725804391339037374 +
    ((fixedRows.drop 18).map (fun b =>
      ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

这正是本轮应复用的整余项入口。不能从“整体 ≤ 某上界”减去另一个“前缀 ≤ 某上界”来推导余项；本路线使用已经证明的实际积分分解，并仅在证书整数数据中去掉原前 18 行。

### block443

已接受 `fixedRows.drop260.take187=rows_443` 和相应实际 187 项积分聚合。它的数值接口仍要求
`hblock : ∫ t in leafRegion (toRect bounds_443), compactKernel t ≤ q80 N`，并保留 `[18,260)` 的 242 项和 `[447,11308)` 的 10861 项。因此它适合原块验证，但本轮完整 drop18 路线不必经过它，也不能把未解除的 hblock 当成 Python 数值证明。

## 4. CAP_WITNESSES 的分段没有改变原整数成本

本轮直接读取并比较了原 `certify_compact_2d.py`、`validate_2d.py`、`extract_cap_witnesses.py` 和当前 Lean 运算定义。

1. 原提取器直接调用同一 `m.pieces(x0,x1,y0,y1,delta,zmax,diag)`。平面只做 `tuple(map(F,q))` 的精确有理表示转换，没有重新选择、替换或优化平面。
2. 原 producer.box 与提取器均仅在 `zl < zcore < zh` 时把 `[zl,zh]` 切成 `[zl,zcore]`、`[zcore,zh]`，条件、端点和次序完全相同。CAP 的 subpiece 不是新增细分。因此不会改变 floor/ceil 被应用的区间或次数。
3. 原 `rpieces` 在旧仿射参数经过 2 时所做的 reciprocal 内部分段仍留在原 `oldCharge`／`pairedUpper` 内，没有被导出器再次展开或额外切分。
4. witness 是 plane 合法性的附加数据。`Leaf.innerTotal`、`pieceCharge`、`boxCharge` 不读取 witness；换成哪个合法 cap witness 不会改变该数值函数。
5. 当前包中全部 **11290** 行及 **91161** 个 CAP 子段，经本审查独立逐项对照其原 CAP 行位置，stop、z_start、plane、witness、core、piece/subpiece ID 和顺序均保持。每行 upper 与同一 original_id 的 trial2 upper 完全相同，源 ID 顺序精确等于 SOURCE_MAP 的 drop18。

数值运算的源码比对也保留：原 16384 网格／最大值 12、primitive 梯形下界及中点上界、partial/tail 分支、正负零斜率、原 logI 舍入、core 的 root split／权重及逐段 floor、fringe 的 raw/paired 最小值、整行仅一次外层 ceil。现成 `tableArray_lookup`、`fastPrimitive_eq`、`fastPoint_eq` 是 Lean 内部原解释器的身份供应者。本轮没有使用 Local256 或 Coarse 数字。

**严格边界：上述结论是来源和运算语义审查，不是全部具体 `NumericOK` 的 Lean 证明。** 历史 REPLAY 记录真实逐行 `box(Primitive(16384), cell)=(upper,parts)`，包括原点表流哈希、11308 行与 91193 子段，足以作为该原 Python 运算的历史外部证据；它没有生成当前 `Row` 的 Lean proof term，也没有证明外部 JSON 与 Lean 常量的全体数值等式。`hNumeric : ∀ row ∈ rows, boxCharge row.rect row.pieces ≤ row.upper` 必须继续显式保留。

历史 REPLAY 没有单独存放进程退出码，不能补写成 0。当前导出则有独立 EXPORT_RECEIPT 记录 exit 0，且当前 point-table/primitive/box 计算次数全为 0。该区别已在数据包中如实记录。

## 5. 精确余项预算与前缀替换

| 量 | Q80 分子 |
|---|---:|
| 原 trial2 全部 11308 行 | 144430206716811048148956 |
| 原 trial2 的前 18 个 DFS 行 | 1637284467372814195 |
| 原余项 11290 行 | 144428569432343675334761 |
| 已接受 prefix18 实际上界 | 2725804391339037374 |
| 本轮混合完整上界 | 144431295236735014372135 |

原前缀整数和仅用于从原证书列表得到余项整数和。实际前缀使用已接受数值定理，故新总界比原 trial2 全和增加 `1088519923966223179/2^80`，约 `9.0040×10^-7`。

本轮混合界约 `0.11947076726574965745`，**超过原 producer 的停止目标 `11947/100000`**。原 `target_met=true` 不能移用于混合总界。它仍严格低于本轮冻结可读 compact 上界 `11960259849166/10^14`，精确差为
`972742754116590582569069099649 / 7378697629483820646400000000000000`。
此外它还严格低于更强的原 Q80 allowance，差为 `159374172831779200584/2^80`。这些只是标量比较；实际积分结论继续依赖四类有限证书前提。

## 6. 最小 Lean 接入与数据绑定

新 `P2OriginalCompactOriginalCertificateAcceptance` 只导入已接受 Leaf；`Row` 只有 `rect`、`pieces`、`upper`。`row_sound` 调用 `Leaf.box_sound`，`batch_sound` 做有限列表求和。原分析结论、积分和域均由现有供应者给出。

根的固定消费者已写成精确源／常数接口：

```lean
(rows : List Row)
(hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect)
(hGeometry : ∀ row ∈ rows, GeometryOK row)
(hNumeric : ∀ row ∈ rows, NumericOK row)
(hSum : (rows.map Row.upper).sum = 144428569432343675334761)
```

结论为原实际 `originalCompactThirdCorrection ≤ q80 144431295236735014372135`，再作小标量比较得到冻结可读 compact 界。hSource 是精确列表等式，保留次序、完整覆盖和重复次数；不需要另外重建无重叠几何。hGeometry 仍是几何／cap 数据义务，不应改名为数值假设。hNumeric 只约束原整数解释器，不接受完整实际积分界或总终点作为假设。hSum 要求精确等式；数据包记录的精确和满足该外部口径，不能以一个无来源的任意预算代替。

最小具体数据绑定使用现有导出即可：`REMAINING11290.json.gz` 逐行给出 original_id、DFS index、原整数坐标／路径、canonical rect、原 CAP 行号、stop／plane／witness、upper；INPUT_PINS 和 MANIFEST 绑定全部原输入及原 validator；EXACT_BUDGET 与 EXPORT_RECEIPT 绑定本轮精确和及实际执行范围。到 Lean Row 的含义是：rect 逐项读精确有理数；pieces 按原顺序取 stop/plane/witness（base、above 或 tent 枚举）；upper 取原整数字符串。不可将显示浮点字段用于证明输入。

**当前消费者仍对 `rows : List Row` 量化；本轮尚未创建并实例化完整具体 Lean Row 常量。** 数据包与固定消费者构成可复查的混合证据交付，但不得把 JSON 哈希描述成 Lean data equality，也不得说四类前提已经由内核解除。避免泛型空包装的关键已经具备：固定实际 drop18、固定真实积分、固定 11290 个来源记录、固定原数值解释器和固定残量分子。若以后需要内核实例化，使用该同一数据序列和现有 checker 逐步解除前提，无须手写 11290 个证明或另造解析框架。

## 7. 状态应分层记录

| 层 | 本轮审查记录 |
|---|---|
| 数据来源与 DFS | 本轮 Python 验证；本审查独立比较全部行和原 CAP 身份 |
| 原 leafGuard／chain／cap／log guards | 导出器本轮复核全部消费范围；Lean hGeometry 仍未解除 |
| 原数值 upper | 复用冻结完整 Python REPLAY；当前未重算；Lean hNumeric 仍未解除 |
| 余项整数和／严格标量界 | 精确 Python 数据和；本审查独立小标量核对；具体 Lean hSum 仍是参数 |
| 条件 Lean 编译／内核／DAG | 由根单独运行并附回执，本只读审查不预报通过 |
| 完整具体 Lean 数据实例 | 尚未提供 |
| 无条件积分数值覆盖 | 本轮新增 0，余项 11290 |

已有 `ClosedLeafStoredChargeAggregation` 的 positional `List.Forall₂` 求和辅助可见，但不在 prefix18 的最小已接受导入集，且会增加不需要的实数 entry 层；新薄桥直接列表归纳成本更小。旧 `RawBox.upperBatchCheck` 属于另一套三维 encloser，不能用于本证书的 `Rect/ZPiece` 成本。没有更小的已接受现成完整 ORIGINAL 批量消费者能消除当前四个有限前提。

## 8. 复用对象与文件身份

当前 handoff IMPORT_IDENTITY 记录 115 个项目 imports、107 个旧对象复用，旧对象重建 0；本路线可复用原 prefix18 的 96 对象子图。关键旧对象：Leaf `a82bbbc8aab9f7eda96d61d459e72f28828f02e2cb81be983387b842f37e491e`；ConcretePartition `3b9173403bb73bdfb73772c7ee47465b82d0471d6a4f1874b0be556c4ba6c00a`；Prefix18Split `eb2c1bf3c6215ba7ab93a6d01e3ede5b83031540db13a72c92c98baa61a13f73`。本轮审查读取回执，没有重新探测远端二进制。

完整 Python 余项包 SHA256：`eb25cdf340e7cd3173638fa5bcbdc24184199bb02436b9d5bca28d9e86dcad55`；解压内容 SHA256：`16b2036b27df9840836b220b57cceefcb8efba1900a6b511af1049acbca938cc`；MANIFEST SHA256：`c907f0d7f34ad47f2fc3109999ee0d2ca1aabf191f77e8f458406c61b8417d19`。

上述结论不改变 frozen F031、S1/S2、两份 reserves、已有数学／稿外输入边界。后续编译与依赖审计结果应另行绑定到本报告所记录的实际源码哈希。
