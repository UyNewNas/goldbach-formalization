# A / F031：仅原 ID17 的复用准入

日期：2026-12-08（Asia/Shanghai）。本轮用户指令为继续主线 A、不扩大证明范围。
当前已核本地和远端分支 `codex/p1a-line-a-20261130` 均为
`76ea2b6b5bf307b35faec26b9499b965afb78b74`；轮前工作区干净。
这是执行前的准入记录，源码、编译、内核、依赖审计及恢复验收分开记录。

## 1. 活动终端与唯一准入缺口

活动目标仍为 S1 `b=3/4` 的真实计数正性；本线当前必要祖先为 F031
原四项基础成本 `U0 = 4/Theta + I1 + I3,c + I3,t`，向 F037 实际同 rho 密度供给上界。
现有直接四项消费者为
`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`。
本轮只向其中原 `originalCompactThirdCorrection` 的紧区实际积分推进一个原叶。

轮前已接受消费者为
`ImbalancedChen.P4AOriginalCompactPrefix12Split.originalCompactThird_le_prefix12_add_fixed_dfs_drop12`：

```lean
originalCompactThirdCorrection ≤ q80 2113029245830290858 +
  ((fixedRows.drop 12).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

前12项 IDs 为 `0,1,2,3,4,5,7,8,9,6,10,11`，由五份真实积分贡献消费。
尚余11296项实际积分。仅准入下一项原 source ID17，位于零基 DFS position12。
其数值界成功后必须立即接入原完整积分的 prefix13 消费者，保留另外11295项实际积分。
不只证明一个独立小量，不使用余项上界相减，不改变原列表次序。

## 2. 冻结来源与实际几何

原稿锚点为 `UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`，
`paper/release-20261106/en/numerical-appendix.tex` 的 directed arithmetic、upper density 和
原紧区不交分区段；本轮重新读取实际冻结文本。F031 原式来自
`short@3d34cbc3cd9982c6664e3666f6edf6299f45a458:docs/FORMULA_LOCK_1106.md`，
公式分期仅作调度，不替换原式。S2 `b=0.74816865`、原1106常数与全部原验收记录保持原义。

原 trial2 数据从固定候选归档继承，文件885631 B，SHA256
`32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf`。
ID17 的不可变源行是：

```text
[45361397760,82669731840,8053063680,12716605440,"156641437525402804",1]
```

XY共同分母为805306368000。原树路径
`11306 → 11049 → 229 → 228 → 20 → 14 → 12 → -18`。
本叶 raw 与 normalized Bounds 已相同；不复制上一叶专为 raw/literal 不同而需要的归一化 wrapper。
其实际矩形为：

```lean
⟨721/12800,657/6400,1/100,1617/102400,1/100,1617/102400⟩
```

`zcore = 1/100` 恰为原下截点，`zmax = 1617/102400`。
原 producer 只有一个 fringe piece，使用原 `basePlane=(153/256,0,0,-3/8)`。
没有内部 zcore 分割、额外节点或新网格。整叶积分域仍为原 `compactRegion ∩ box`；
保留 `z≤y≤x`、cube、cutoff、cap、真实 kernel 和非对角外层系数4。

实际 Cap.A0 定义给出 `A0=49071/102400`、`C0=-11/8`，
整盒参数门为 `11357/392 ≥ 10`。初步消息中的39.28来自误代 A0，
已在准入前纠正；任何编译源和验收记录只允许使用实际定义下的28.9719…门值。
五份旧积分贡献的 x 上界均不超过721/12800，不能将其实际区域算作本叶覆盖。

## 3. 最小复用方案与实际新义务

优先复用已接受的：

- `OriginalThirdTailActualIdealSourceOnly.actual_d10_le`：同一实际 normalized gap。
- `P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailInner_literal`：
  本叶与旧 leaf0 的 z 端点完全相同，旧 D10 整数为1053377669279429，
  倒数宽为59300/1617，旧 inner 整数为38630362268565331。
- `P2OriginalCompactPrimitive2DLeaf0TailArithmetic.tailLeaf_literal`：
  `roundedBoxCharge leaf0 true 38630362268565331 = 16125661723914382`。
- 同一模块的旧 `logWidth_values`、`Outer.outer_rounding_sound`、
  `OriginalThirdBoxMomentsSourceOnly.integral_boxWeight`、`Outer.actual_kernel_le_proxy`，
  原 gap 反单调性、原 factor difference 与可积性供应者。
- 原 `Leaf.leaf_eq_slab` 和已经接受的固定 DFS/原积分精确分区。

旧 Leaf0TailArithmetic 普通对象为29464 B，SHA256
`400d9c37c9a61d0bf6900c924e852127b18ec50442dfa47caeab3c5408522087`。
它在当前84个导入对象中，且有早前源码/内核验收；其具体旧算术声明不必出现在
上一轮六根的可达 DAG 中。本轮必须从新 numeric 根独立检查它们的真实可达性，
不能仅凭旧 import 或旧 prefix 看见同模块就声称已经消费。

本叶 y 对数与旧 leaf0 相同。唯一必要的固定对数比较是

```text
1314/721 ≤ (1617/1024)^2
(1617/1024)^2 − 1314/721 = 507361905/756023296 > 0.
```

因此 `logX row17 ≤ 2*logY leaf0`。先在本叶真实域上证明独立 D10 积分比较，
再将其真实非对角质量上界 `4*logX row17*logY row17*q80 inner`
与四倍旧 leaf0 的解析外层 majorant 比较：

```text
4*logX17*logY0*q80 inner ≤ 4*(2*logY0*logY0*q80 inner)
                           ≤ 4*q80 16125661723914382.
```

只复用旧解析质量与取整结论，不调用 `originalLeaf0_numeric` 来冒充区域包含，
不把旧 leaf0 再算四个叶，不把本叶外层系数改为2。
最终固定整数为 `4*16125661723914382 = 64502646895657528`。
不新增 gap 点、点表、log 求值、inner ceil 或 outer ceil 证书，不重证旧算法，
不参数化旧文件或建任意 Rect 公共框架。必要辅助仅服务固定 row17。

## 4. 执行前的重复任务与成本复评

此前 row6、row10 成功六阶段累计160.371秒；row11成功六阶段35.868秒，
含其被拒 strict 则53.253秒。这些是历史实测，尚不含全部排队、适配、归档与恢复；
不能乘以余项数量预测全域成本，也没有证明逐叶发布是全域最优路线。
本轮准入是消费当前明确缺项和可直接复用的整套算术，不准入批量复制后续叶。

原 primitive 全域路线仍需未恢复的点表/积分对象、真实查询/积分和外层汇总；
已有原数学验收、对象可恢复性与新积分义务分别记账。
先前四成本9模块恢复缺口、cross2048/local512和旧大网格的评估没有新事实失效，
沿用已有成本记录，不重扫旧编译器、Release 或 G19，不启动全量计算。
原更精确积分、用较宽 prefix6 对数给新外层 ceil、改用 D95 的新 inner/outer
均有明确额外适配或算术义务；既有 leaf0 majorant 已足够时不为更紧端点支付它们。
完整替代路线的实际编译/缓存/恢复总成本未知，不伪造排名。

当前前12项原 trial2 候选和1069109306901364624，而已接受 prefix12 为2113029245830290858。
累计替换差为1043919938928926234，必须计入本叶条件预算，不能退回未替换全域候选。
本叶严格允许最大替换 Q80 整数为4069460830457180781。
所选64502646895657528严格小于该门槛，且较原 ID17 候选156641437525402804更小。
替换后的条件 whole 分子为144431158497959347329914，分母2^80；
条件余量为
`488944148454010454576957395152891253481219 / 147591355096220122794678061909935321513984000000`
（约3.312823763527682e-6）。这些只作有限准入，不是剩余实际积分或 G1–G4 实际端点验收。

## 5. 本轮确切目标、验收和停止点

拟实现 `P2OriginalCompactPrimitive2DRow17D10.originalRow17_numeric`：

```lean
(∫ t in leafRegion row17, compactKernel t) ≤ q80 64502646895657528
```

实际消费者为 `P4AOriginalCompactPrefix13Split.originalCompactThird_le_prefix13_add_fixed_dfs_drop13`：

```lean
originalCompactThirdCorrection ≤ q80 2177531892725948386 +
  ((fixedRows.drop 13).map
    (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum
```

两个证明模块加一个实际声明 DAG 诊断模块各做 strict 和独立 kernel。
五个独立根为新数值界、固定 DFS 单叶、take13 精确等式、完整原积分精确等式与上界。
新 numeric 根必须真实依赖 D10、旧 inner/outer/log 证书、原积分/cap 等关键供应者；
类型边与证明值边分别保留，检查全部标准公理、禁用入口、实际源码和普通对象绑定。
旧84个项目对象只核身份并复用，不重编；实际新增导入预计2个项目模块，诊断不自计为导入。
使用已实现缓存工具完成新对象增量归档、新目录恢复、实际导入与 kernel 重放。
保留所有失败尝试，不以源码存在或有限算术 PASS 冒充 Lean 接受。

同一根错误两次即复评；至多三条独立候选；不得因一叶成功启动新网格或后续叶生成。
只读取下一原 ID 作为续跑标识，不给它数值准入。
验收成功后仅新增 `[17]` 数值覆盖、六份贡献覆盖前13项、余11295；新增原 F 与 S1 终端闭合均0。
F031/F037继续OPEN；完整余积分、四成本接线、实际合法增益、独立误差与真实密度剩余义务照旧保留。
B/C/G19及用户运行任务不变。按已授权既有 A 分支普通提交和推送，禁止force或历史重写。
