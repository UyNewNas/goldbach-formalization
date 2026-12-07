# F031 大规模网格必要性与优化复评

基线：UyNewNas/goldbach-formalization，codex/p1a-line-a-20261130，ba17c429d620a2234c72722b4050f9b1222c69bf。目标为第一阶段 b=3/4 的实际密度终端；冻结稿及第二阶段原目标保持原样。完整精确数值、脚本、样块源码与日志见 [EVIDENCE.json](EVIDENCE.json)。

## 决策

**继续暂停旧 16384 primitive 网格的机械续跑。先恢复已验收点值表，再有限验证“点值表 16384＋积分网格 2048＋原 cross-prefix 算法”；“点值表 16384＋局部积分网格 512”作为区间数更少的对照。**

本轮已查明点值节点重复核验，完成六组完整原分区的精确有理数试算及一个既有 128 区间的 Lean 计时样块。新算法尚未通过实际积分的 Lean 验收，因此不启动替代方案的全量任务。此为路线选择结果，不是数值公式完成声明。

## 1. 真正必须证明什么

F031 的实际消费者仍为：

P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact

其结论是实际四项正成本不超过三个已有精确端点加 actualCompactThird。剩余紧区积分必须覆盖完整原域及边界，并与同一物理系数的真实增益、两个独立误差预算组合。公式没有要求固定 16384 网格或固定 11308 个叶片。

冻结数值附录要求原 U0=4/Theta+I1+I3,c+I3,t 的定向上界、完整尾积分和非负节省；不能漏掉负成本的边界盒或用正增益的删盒规则处理负成本。参考[实际四项接口](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/ImbalancedChen/P4AAll22ActualCompactPositiveBinding.lean)与[冻结数值附录](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/numerical-appendix.tex)。

## 2. 原大任务混合了两种工作，其中一种早已验收

| 对象 | 实际状态 | 本次决定 |
|---|---|---|
| 原 Q80 筛函数点值表 | 163840 个动态节点、640 块全部已有验收；加常数前缀共196609节点 | 按精确身份恢复并复用 |
| 新 primitive 积分前缀 | 已验收9216/163840区间；尚余154624 | 保留旧证据，重新选择所需积分网格 |
| 实际外层积分 | 当前 trial2 为11308叶、91193分段；新收费值尚待Lean认证与完整汇总 | 仍是实际必要工作 |
| 同策略完整 G 增益 | 各项证据层级不同，不能把原表端点当已完成收益 | 核对实际供应者与已验收额度 |

[整表验收](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/verification/p1a-line-a-20261130/evidence/F031Q80NumericBlocks/FULL_TABLE_ACCEPTANCE.md)与[certifiedReader收据](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/verification/p1a-line-a-20261130/evidence/F031OriginalForestUpper/certified_reader_manifest.json)分别提供全量节点证据和可执行读表器。精确身份由现成声明给出：

- P2OriginalCompactQ80EncloserSourceOnly.sourceState_eq_historical
- P2OriginalCompactQ80EncloserSourceOnly.sourceTable_eq_historical
- P2OriginalCompactQ80CertifiedReader.certifiedReader_eq
- P2OriginalCompactPrimitive2DFast.tableArray_lookup

Node 是 HistoricNode 的别名；递推身份通过归纳和定义相等建立，覆盖四个字段、Q80尺度、floor/ceil和误差分支。因此复用不是凭名称或端点近似匹配。

[CheckedRows](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/verification/p1a-line-a-20261130/evidence/F031CheckedPrefix20261207/P2OriginalCompactPrimitive2DCheckedRows.lean)每块执行两个有限决策：BlockOK 再验节点更新，runFrom 再验新增积分累计。前者可以由完整已验收 reader 的等式供应；后者仍有实际数值义务。

旧9216区间覆盖[2,2.5625]，不会被删除或冒充粗网格的新证据。旧估算5.02小时是旧“重复节点＋积分累计＋分块启动”调度的外推，不是数学上必须支付的剩余时间。

## 3. 新的混合网格试算

保留原16384点值表，只降低 primitive 积分网格。所有试算保持同一 trial2 完整11308叶、91193分段、Q80、cap、原域和定向取整。分区SHA256为：

32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf

令 A=(668896321070235+76020940667+12313775)/10^14，u 为原两份预算所用的精确有理数。沿用候选K1=6.761766，仅计原G1–G4下端点时，紧区上界需满足：

I3,c上界 < K1−2u−A+Σ(G1至G4下端点)
          = 0.1194739669818019579…

这是条件预算；下述“通过”仅说明给定真实G端点后标量严格不等式成立，未证明这些G端点。

### 主要候选

| 点值表/积分网格/算法 | 待认证积分区间总数 | 完整分区试算上界 | G1–G4条件余量 | 相对旧全积分网格 |
|---|---:|---:|---:|---:|
| 16384/16384，原cross-prefix | 163840，已完成9216 | 0.11946986686317218 | +4.10011862978e-6 | 基线 |
| 16384/2048，原cross-prefix | 20480 | 0.11947315023228125 | +8.16749520713e-7 | 1/8 |
| 16384/512，local interval | 5120 | 0.11946873699540056 | +5.22998640140e-6 | 1/32 |
| 16384/256，local interval | 2560 | 0.11947105975915527 | +2.90722264669e-6 | 1/64 |

上述分子依次为144430206716811048148956、144434176066502328162186、144428840790489194162871、144431648839565123396599，分母全部为2^80。是否严格通过由整数/Fraction比较决定，浮点小数仅供阅读。

另外两组原cross-prefix试算：积分网格512得到0.11952495040114018；1024得到0.11948351258692312。它们未通过G1–G4条件预算。local1024得到0.11946815489850536，已无必要仅为进一步收紧而扩大该方案。

六组试算每组约20–24秒。这是数值筛选时间，不是Lean证明时间。全部候选仍待新查询正确性、完整叶收费和实际积分绑定验收。

### 对精度目标的解释

原trial2求精时曾用0.11947作为停止阈值。cross2048未达到该历史算法阈值，但满足上述实际候选终端严格门槛；local512同时满足两者。两者都比冻结附录I3,c的可读端点0.11960259849166更紧。因此不需要弱化原F031，也无需为它另造一套较弱公式编号。

相对于已经扣除9216已完成区间后的旧剩余量154624，20480、5120、2560分别为约1/7.55、1/30.2、1/60.4。这里只比较新积分区间数，未把点值表、叶片、适配或缓存恢复成本混算成同一加速倍数。

## 4. 两种替代路线的真实适配成本

### A：细表16384＋原cross-prefix＋积分网格2048

优先做这一方案的有限适配，因为它保留现有积分查询规则：

下界=P_lower(t)−P_upper(s)，上界=P_upper(t)−P_lower(s)。

现有 AffineCandidate.sortedIntegral_sound 只消费 query_sound；其后的 integral_sound、Paired、Core、Fringe、Leaf 不直接使用16384。可复用这些证明正文，只调整必要的粗网格查询供应层，并核验受影响实例。

必要改动限于：

1. grid_n(i)=2+i/n 的累计正确性。
2. 粗端点、中点对应旧细表索引。n=2048时端点步长8，中点偏移4；n=512时步长32，中点偏移16。
3. 粗cellIndex、部分格查询与12处10n累计索引。
4. 实际数值求和证书，以及原叶收费、完整覆盖和汇总连接。

已有[primitive_cell_bounds/primitive_rounded_step](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/ImbalancedChen/P2OriginalCompactPrimitive2DSoundness.lean)对任意合法有理端点成立，无需重证实际筛函数的延迟方程、曲率界或固定16384点值表的包围性质。

### B：细表16384＋local interval＋积分网格512

该方案把新区间数再降到5120，且试算上界比旧细网格算法还紧。原因是它只累计查询区间内部的误差，消除了两段无关原函数前缀误差。

但它必须补上一个真实证明层：

下增量之和 ≤ 每格积分之和 = 实际整段积分 ≤ 上增量之和。

同方向整数prefix差表示相应增量的精确和。不能仅从两个原函数下界相减就推出局部积分下界。还需接合两个部分格、2以下零延伸、跨12尾段，以及正/负/零仿射斜率。随后替换 sortedIntegral_sound 中的查询核心。

因此5120比20480少，并不自动代表总剩余成本更低。先比较A的最小适配与样块耗时；只有B增加的数学与接口工作小于其节省的数值认证成本时，才选B。local256已有可行筛选，但不为寻找更小网格继续试探。

旧下游.olean的依赖版本要一致；“证明正文可复用”不等于更改query定义后可以无条件沿用旧对象。

## 5. G增益的重新核对

| 项 | 已核到的实际证据 | 对网格决策的含义 |
|---|---|---|
| G1 | 完整实际来源转移已验收，但可用floor只有前1500行的3342323542555344579/2^80，约2.7647052353e-6 | 不能代入原完整G1=0.03507783546602 |
| G2/G3 | 原完整目标与同历史付款代码存在，本次未找到完整端点相应验收 | 仍需核实真实可用额度 |
| G4 | 632104×11原signed字段读取等价已验收，记录明确实际积分下界仍开放 | 读取全部数据不等于已证收益 |
| G5 | 真实physicalSaving≥640339/15210735000已有解析证明代码及有限策略付款代码 | 应复用现成实现；未找到完整验收记录 |
| G6 | 原见证为Bool×Fin8×Fin8×Fin32，共4096行；已有16个Slice、物理积分与有限策略代码 | 属于现成待核验链，不能按“无实现”另开工程 |

来源：[G1实际转移收据](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/verification/p1a-line-a-20261130/evidence/P1OriginalFourthCompleteSourceGain/README.md)、[G4读取收据](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/verification/p1a-line-a-20261130/evidence/OriginalG4WordAccess20261204/README.md)、[G5物理积分](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/ImbalancedChen/P4AOriginalSecondPhysicalIntegral.lean)、[G6原见证](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/ImbalancedChen/P4AOriginalThirdFallbackArchive.lean)。

G5/G6共同策略合并也已有 [P4AOriginalFiniteFallbackJointGain.gains](https://github.com/UyNewNas/goldbach-formalization/blob/ba17c429d620a2234c72722b4050f9b1222c69bf/ImbalancedChen/P4AOriginalFiniteFallbackJointGain.lean) 和对应Terminal，保留同m/e/q/a/w/N及量词顺序。应核验并复用，不能为缩网格另造替代系数。

因此，即使完成旧16384积分网格，也不会自动解除共同的完整G端点与同策略组合前提。本次两个主要候选都通过相同G1–G4条件门槛，无需为了它们新增G5/G6作为先决条件；这仍不意味着G1–G4已经验收。

## 6. 有限Lean实测与当前缓存情况

仅对已接受Block0071的同一128个区间9088–9215做成本分解，没有新增有限覆盖。

| 样块 | 严格编译秒 | 独立内核秒 | 结果 |
|---|---:|---:|---|
| 导入基线 | 15.931 | 6.115 | 均exit 0 |
| 只重新检查节点BlockOK | 12.794 | 8.699 | 均exit 0 |
| 只重新检查runFrom并用旧prefix接出primitive | 6.916 | 7.233 | 均exit 0 |

计算声明公理为propext；组合的primitive声明仅依赖propext、Classical.choice、Quot.sound。没有新数学公理或不可信计算捷径。

这些都是含导入开销的单次观测，先后缓存热度不同，不能相减得纯算术耗时，也不能直接换算成新全量任务时间。它们确认两种检查可拆分，主要路线收益仍来自避免重复节点证明和减少新primitive区间。

当前Slava对/workspace的只读扫描未找到完整certifiedReader对象，也未找到G5/G6最终模块对象。旧P1的compiler_info和system_info均返回UNAVAILABLE/HTTP429。因此本轮没有实际导入完整reader验证新组合，没有测得该reader下的替代吞吐。恢复匹配旧对象是下一步的环境前提；不要重建缓存工具或因路径缺失而默认重算全表。

## 7. 后续执行限制与成本比较

| 路线 | 尚未支付的主要工作 | 本轮决策 |
|---|---|---|
| 继续旧128行批次 | 1208个剩余模块；重复节点核验、原primitive、外层叶和汇总 | 不恢复 |
| 保持旧积分网格，仅复用全表reader | 恢复缓存；仍有154624原primitive区间和外层义务 | 可作备用，无须先跑全量 |
| 混合cross2048 | 恢复缓存、最小粗查询适配、20480积分区间及外层证明 | 首个有界适配候选 |
| 混合local512 | 恢复缓存、局部增量语义和查询适配、5120积分区间及外层证明 | 减规模对照候选 |
| 继续降低网格/增加G项/加大单块 | 收益、缓存和真实增益前提未明确 | 暂不扩展 |

下一步只需要一个完整的小样本：恢复既有点表对象，接出cross2048的查询界，验证一个有限积分块及一个实际外层叶，记录编译、内核、内存和受影响模块。若这一步暴露实际预算或适配问题，再转local512；不先排满整批。G1–G4的真实端点核验是共同必要工作，应单独按已验收额度和真实消费者推进。

旧G19生产、B/C、冻结数据和所有已有收据保持原状。本轮没有修改它们，也没有二进制缓存上传或恢复成功声明。

## 8. 终端变化

| 字段 | 本轮状态 |
|---|---|
| 活动终端 | F037-S1，b=3/4 |
| 本轮实际子目标 | F031紧区上界的必要规模与最小剩余成本 |
| 直接消费者 | actualPositiveFour_le_certified_costs_add_actual_compact |
| 前置缺口 | 实际紧区积分；完整合法G端点；同系数组合和两份误差 |
| 已消除的路线误判 | 将全量点值节点当新义务；把16384积分网格当必需；把G1–G4完整表端点当已验收 |
| 新数值试验 | 六个混合方案，均保持完整原分区 |
| 新增已验收积分区间 | 0；128区间只作旧证据计时 |
| 新闭合原F公式/第一阶段终端 | 0 / 0 |
| 数学前提变化 | 上述真实前提仍待闭合 |
| 下一必需动作 | 恢复既有表缓存，有限验证cross2048适配与实际叶，再决定全量路线 |
