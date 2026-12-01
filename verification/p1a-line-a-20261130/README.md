# 主线 A 验证存档 · 2026-11-30

本存档保存 1106 稿对应的 Lean 源码和本地验收记录。工具链固定为 Lean `v4.33.0-rc1`、Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`，以及原 `lake-manifest.json` 锁定的依赖。清单以仓库根目录为基准记录文件路径，同时保留源码 SHA-256、声明审计和选用的导入记录。收据中的绝对路径描述原验证环境。大文本记录以 gzip 保存，清单记录解压后的哈希。 [源码与验收清单](MANIFEST.json)

- P1.4 原历史准入已验证 143 个有序源块及 292,633 条原记录。全表分派和三个索引推论位于主源码目录。零缓冲门限另有块 `001` 与 `142` 的原命题证书，共 3,865 条记录。块 `001` 使用已验证的整数等价定理和 128 行分段，块 `142` 保留两个原名辅助模块。 [全表源码](../../ImbalancedChen/P1HistoricalFifthHistoryAdmissionClosure.lean) · [累计块收据](../../automation/p1a/P1AHistoryAdmission000142VerifiedReceipt.json) · [全表验收](history/AGGREGATE_ACCEPTANCE.json) · [门限块 001](evidence/P5HistoricalTypedGateAdmissibilityBlock001/VALIDATION_RESULTS.json) · [门限块 142](evidence/P5HistoricalTypedGateAdmissibilityBlock142/ACCEPTANCE.json)
- P1.5 保存了实际互素消去、primitive 选择器、有理格点桥接、14 源全族下界及共同档案日程。实际胞体所有权、单形 Jensen 下界及 Q96 取整也已验收。仍须把 39,741 个原单形的档案绑定到同一积分，并把 1106 稿的带符号光滑估计接到实际合法系数与锐截断比较。 [14 源验收](evidence/P2OriginalFourteenWholeFamilyLower/VALIDATION_RESULTS.json) · [共同档案日程](evidence/P4AOriginalCommonArchiveSchedule/VALIDATION_RESULTS.json) · [Jensen 和 Q96 验收](evidence/P2OriginalSaving16JensenFloor/VALIDATION_RESULTS.json)
- P2.9 的实际素数子载体、几何与标记源码在主源码目录。三个模块的验证使用已记录的 166 个项目依赖源码。原根胞体的历史、算术接收者以及 P4A.4/5 的实际密度仍在继续。 [子载体验收](evidence/P2EnhancedLowerPrimeChildCarriers/receipt.json.gz) · [几何验收](evidence/P2EnhancedLowerPrimeChildGeometry/receipt.json.gz) · [标记验收](evidence/P2EnhancedLowerPrimeChildMarks/receipt.json.gz)

`sources/` 保留需要定位到指定导入上下文的验收版本。复现这些模块时，按相应收据选择 `ImbalancedChen/` 下的文件和依赖版本。门限块 `142` 的 `CheckGateChunk` 和 `CheckGateNext` 保持在该源码根目录。依赖可从本发布分支、已发布的 P1.4 基线 `1e37fa5d196d85bdfcac8aa62c61709ca1ebbca3` 和 P1.5 基线 `0200275a95f85631b5570a341b80af33c4eb090d` 按哈希复用。变更父项的有理格点上下文另需使用 `contexts/rational-source-overrides/` 中的三个精确源码版本。共同档案日程 `INPUT_PINS.json.gz` 列出 754 个选定项目导入及其实际源文件。 [依赖选择](contexts) · [共同档案日程导入记录](evidence/P4AOriginalCommonArchiveSchedule/INPUT_PINS.json.gz)

本次发布复核了源码和归档收据的哈希。Lean 编译和独立内核结果来自收据中的本地依赖闭包，发布分支的全新检出构建仍待验证。编译缓存由工具链和导入哈希标识。

## P1.5 实际非零模数范围（接续 983eaaae1）

在原有理格点源和已验收共同策略范围的兼容本地导入闭包中，证明旧父策略准入蕴含共同策略准入、粗模数低于 N^(299/500)、实际非零带符号物理系数的模数低于 N^(599/1000)（e ≥ 0, N ≥ 2, ε ≤ 1/1000, L ≤ N^ε）。对非零载体精确重写 primitive 误差和，并复用既有曲边源几何归约，消除整个展示载体的模数范围前提。8 个定理及 1 个定义通过普通编译、leanchecker 和公理审计；公理仅为 propext、Classical.choice、Quot.sound。当前只完成模数范围及锐格点归约，不宣称已证明稿内带符号 PP 估计、实际密度支出或 Full87 signed gain。全新检出构建仍待验证。 [源码](sources/ImbalancedChen/P1HistoricalFifthChangedParentPhysicalRange.lean) · [验收](evidence/P1HistoricalFifthChangedParentPhysicalRange/VALIDATION_RESULTS.json)

## P1.5 带符号 PP 差分与锐源双侧夹逼

复用两套实际附着筛系数及原标记素数载体，精确分解 changed-parent PP 误差；构造内侧光滑权重并证明在四条真实物理边界内的夹逼。借助实际筛和的非负性，锐源误差由两套系数分别在内、外侧光滑权重上的四项带符号 PP 误差，加两套密度绝对值之和乘双侧条带基数和控制。原稿下截断的互素前提已从实际光滑支撑和指数间隔导出。修复已有粗糙性模块两处 tuplePair 展开。两个模块共 27 个公开声明通过普通编译、leanchecker、公理审计；私有辅助定理由内核复核覆盖。解析 PP 许可/供应、双侧条带渐近小量及真实密度支付仍未闭合；不宣称完整 P1.5 或全新检出构建通过。 [带符号源码](sources/ImbalancedChen/P1HistoricalFifthChangedParentSignedPP.lean) · [验收](evidence/P1HistoricalFifthChangedParentSignedPP/VALIDATION_RESULTS.json) · [粗糙性验收](evidence/P4BSmoothOuterRampRoughness/VALIDATION_RESULTS.json)

## P1.5 双侧质量支付与归一化接收

用原半乘积源的收缩上端点 floor(cN)、稍强幂次 b' 及下截断 κ/2 构造内侧光滑权重的一平台。除已验收排序条带外，收紧源的每个真实有序素数元组均映入原标记载体且内权重为 1；收紧源使用同一素数质量渐近，四项预算（外侧条带、收紧源渐近差、下截断、排序条带）任意小。证明对任意 η>0 可先选固定 width>0，再选阈值，使内外光滑源质量差 ≤ η N/log N。复用原有 P4BLogSavingBudget（源码不改），将实际两套附着筛系数的四个光滑带符号 PP 误差及真实密度上界的显式前提接到任意小 H_N 级锐源 primitive 误差。两个模块共 13 个公开声明通过普通编译、leanchecker 及公理审计；不宣称解析 PP 插入、实际密度上界或 P1.5 全闭合。全新检出构建仍待验证。 [源码](sources/ImbalancedChen/P1HistoricalFifthChangedParentSharpMass.lean) · [验收](evidence/P1HistoricalFifthChangedParentSharpMass/VALIDATION_RESULTS.json) · [对数支付](evidence/P4BLogSavingBudget/VALIDATION_RESULTS.json)

## P1.5 真实策略的全平方与冻结端点分配

两套实际 old/common 附着系数的非零项从原始有效保留序列出发，证明粗向量全部前缀平方在 N^0.598 下成立；小块 a<L≤N^epsilon 且 epsilon≤0.001 后同一物理向量覆盖在 N^0.599 下。固定正粗素数指数给出统一 rank bound floor((5/8)/rho)，完整局部尺度 x 下以实际槽位数支付上端点膨胀，并在所列容量条件下复用冻结两容量分配，适用于同一上端点箱内所有取值。6 个公开声明已普通编译、leanchecker、公理审计通过。此为全平方及两容量几何，不是已证明的选中补集、三因子单项式或 PP 解析估计。真实策略许可、实际密度及全新检出构建仍待闭合。 [源码](sources/ImbalancedChen/P1HistoricalFifthChangedParentFullSquares.lean) · [验收](evidence/P1HistoricalFifthChangedParentFullSquares/VALIDATION_RESULTS.json)

## P1.5 changed-parent 回退精确归约与解析缓冲

同一第四、第五行库上的 finiteMax 种子替换满足精确 max 恒等式；common 第五级别等于 old 第五级别和原第四祖先的 fallbackSeed 的最大值。非零真实粗系数差的实际首个不同测试只可能由第二/第三原始回退掩码产生严格增长。当前理想回退 v(s) 饱和原稿两条必要选中区间线；q0≥1, alpha0≥q0, ell≥v(s), zeta>0 时，原掩码无正辅助覆盖许可。这是理想策略尚未有限缓冲的实现缺口，而非原稿结论的反证或所有替代分解的不可能性。另证明任意 0<sigma≤0.001 且 lambda+sigma≤v(s) 的合法缓冲级别，在所列完整局部尺度、选中端点与辅助覆盖扰动条件下，同时满足三条严格解析区间线及 thetaCov<3/5。13 个公开声明已通过普通编译、leanchecker 和公理审计。应复用 P4AFallbackUniformMargins 的既有有限盒源码，接通同一有限策略的系数、密度及 selected complement、三因子 PP；其依赖闭包未在本轮验收，不得直接用缓冲策略冒充理想策略的原系数。

[源码](sources/ImbalancedChen/P1HistoricalFifthChangedParentFallbackReduction.lean) · [验收](evidence/P1HistoricalFifthChangedParentFallbackReduction/VALIDATION_RESULTS.json)

## P1.5 实际有限回退银行与第五层策略接线

复用原 P4A 有理网格、原 table2/table3、good2/good3 与原选中掩码，修复 source-only 证明的显式类型、闭盒坐标和转型问题。在独立备用 P3 编译目录验收实际有限银行和第五层构造；同一有限 base 上保留 old/finite 两个第五级别，有限级别恰是 oldFive 与实际有限读取值的最大值。严格增长必取得原有限表项，且全/选中前缀平方与统一正上端点余量 sigma=min(buffer,0.001) 成立；实际有限策略的批准包含在理想 common 策略中，旧有限批准包含在新有限批准中。定义实际附着 finiteRho/finiteModuli，不将其等同理想系数。两个模块 58 个公开声明通过普通编译、leanchecker、公理审计。备用上下文复用了同版 Mathlib/goldbach，重编 5 个完整必要供应者，并精确抽取 common 构造至 policy5 及上一轮通用 cap 恒等式，不宣称晚期/完整档案依赖或全新根构建已验收。原命名空间声明的所有权需要在根整合时拆分，避免重复定义。有限盒覆盖和理想→有限密度损失、真实后代选中补集及 PP 解析供应仍待证明。 [有限银行](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackBank.lean) · [实际有限策略](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackPolicy.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackPolicy/VALIDATION_RESULTS.json)

## F019、F026–F027：同一有限回退网格与实际紧内区 cap 支付

复用原 P4AFallbackCompactEndpointCover、P4AFallbackOriginalCompactTrims 和 P4AFallbackJointFiniteCover 的几何供应者，沿用原 bank，修复源级 Lean 编译错误。证明两个严格紧内区共同网格的真实 half-open owner 存在，实际读出的 cap 与理想 v 的误差在 3*step+1/(m+1) 内。复用 P4AActualOwnCubeCapPayment 的实际素数三元组 residual supplier，同一预 N 网格的两项绝对带权 cap defect 合计 < eta，特别 < 原 densityReserve/8。该结论仅覆盖紧内区 cap 舍入分量；具体原始 trim 的边界损失、完整 ideal→finite 系数/密度差分、实际 Full87、All22 和 F037 尚未闭合。两项新模块经普通编译、leanchecker、44 公开声明公理审计；上一轮 finite policy 在 P1 完整 overlay 下再次验收，22 声明通过，不再依赖备用环境截取版本。原 source-only 声明仍需在 canonical 整合中避免重复定义。本轮未新建 P3 分布理论，F043 继续由 B 唯一供应。

[覆盖](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackCoverage.lean) · [支付](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackPayment.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackPayment/VALIDATION_RESULTS.json)

## F019、F026–F027、F035：完整正截断 guard 的遗漏壁面与实际残余 cap 支付

对原始 rank-two 与 rank-three 回退的实际 target-deleted prime triples，使用原 5/11 个角点 slack 的仿射壁面；弱比例等号也计入壁面。证明固定 a>0 后存在同一有限网格，在原始完整正截断 guard 内遗漏表项的倒数素数质量小于任意 eta，同时满足指定的 cap 舍入精度。复用实际 residual 的 uniform-level 估计和原始 seed 字母表：命中时级别为 max(oldSeed,c)，未命中保留 oldSeed；理想比较级别为 max(oldSeed,v)。对完整 guard 的两项实际带权归一化 own-cube residual cap defect（含全部未命中项）合计 < eta，特别 < densityReserve/8。此项取代上一轮仅紧内区的同一个 u/8 分量，不重复支出。普通编译、内核复核和公理审计通过。注意：固定正截断的小末素数尾、before-third 真正有符号树与该残余表达的绑定、后续第五层改变的完整密度差分、F037 仍待证明；不将此 cap 比较冒充 full87 或 hdensity。F043 继续由 B 唯一供应。

[边界](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackBoundaryPayment.lean) · [完整正截断支付](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackGuardPayment.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackGuardPayment/VALIDATION_RESULTS.json)

## F026–F027、F035：完整零截断 guard 残余 cap 支付

复用 P4ACatalogFiveSmallThirdMass 和 P4AOriginalFiniteFallbackSmallThird 原有 source-only 供应者，修复 Lean 索引、类型、求和和依赖接线错误，保留原 target-deleted 素数三元组和真实 residual。实际二阶矩 O(h²)、移动微小及中间尾项均已验证；任意两个 >= floorLevel 的实际 cap 在整个小第三素数子集中带权绝对残余差 < D*h。证明实际 oldSeed 在 0<=e<=1/2048 的原参数范围满足 floorLevel，故 finite/ideal max caps 同样成立。原第二 guard 前两坐标 >3/16，第三 guard 全坐标 >=5/96；精确拆出第二 guard 的零端点尾项，其余由上一轮完整正截断定理支付。一个预 N 有限网格和阈值使完整零截断两项 guardedDefect (cap=N) 合计 < eta，特别 < densityReserve/8。此项替代前两轮同一误差分量，不重复支付。三个模块均通过普通编译、独立内核复核及公理审计，34 个公开声明通过。尚未绑定完整 signed before-third/fifth 树差分，尚未支付第五层后代完整密度误差或闭合 All22/F037；F043 仍由 B 供应。

[零截断支付](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackUntruncatedPayment.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackUntruncatedPayment/VALIDATION_RESULTS.json)

## F026–F027、F035：真实 common-third 有符号树与零截断密度支付

在原 finiteBase 和 common3 上证明两策略通过 rank two 相同，rank three 使用第二级别测试，后续冻结第三级别；第三 guard 保留原 rank-three 准入，第二 guard 使用自身新旧门限，包含被旧策略拒绝但恢复的候选。真实 before-third frontier 差分、继承第一立方门限、实际 residual 字典及 target-deleted tuple 重索引全部通过。对实际 raw reciprocal-totient 密度差乘 log N / singularSeries N 的绝对值，以此前两个完整零截断 guardedDefect 支付，故同一预 N 网格使误差 < densityReserve/8（原参数 0<e<3/25600, chi<e/10，cap=N，z=N^(19/96)）。不重复计入预算。34 个公开声明通过普通编译、leanchecker 及标准公理审计。共享缓存曾缺 10 个依赖，已从原 selected-sources 重建并记录源码/对象哈希；未计为新数学成果。仍未证明完整 rank-five 后续增益及 All22/F037；F043 继续由 B 供应。

[源码](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackSignedTree.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackSignedTree/VALIDATION_RESULTS.json)

## F026–F027、F035：实际第四／第五层有符号密度账本

复用现有实际第四 PLUS 与第五双 own-cube 门控 MINUS 字典，在真实有限／理想 common-third 父树上分别证明实际第四节点完整准入及升 cap 后的准入、实际有限／理想 policy5 身份、第四层 charge4 和第五层 charge5 的精确元组重索引，以及 (D3-D5)log N/singularSeries N=charge4+charge5 的联合有限恒等式。无需调用方提供第四前缀准入，且第五候选保留原来被拒绝的节点；不宣称两个 signed gain 的逐项非负性。26 个公开声明通过普通编译、内核复核和标准公理审计。原行库在 mu 以下的完整分离及 finite/ideal gain 相等仍是剩余义务：本轮尝试实际索引档案分离遇 12GB 内存上限，增至22GB 后100秒超时；未验收源码未计入清单。下一步避免全档案定义展开，沿已验收 opaque sourceRow 证明实际行资格；第四真实二进制银行仍需完整绑定。F037/All22 未闭合，F043 继续由 B 供应。

[源码](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackLateLedger.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackLateLedger/VALIDATION_RESULTS.json)

## F026–F027、F035：真实档案分离、第四第五有符号增益保持与第五层有限化密度支付

将上一轮档案定义展开失败的证明分为单行 wire 几何与 opaque 索引边界，不再计算整份 292633 行档案。实际 indexed licensed fifth row 由已验收的原 source index 见证及 cell containment 给出 t1<39/200<mu。证明真实有限／理想策略在 mu 以下的所有续树一致，而 mu 以上第四及第五新增动作分别为零（第四行合法几何由原 integerGeometryAccept 推出，第五行直接由实际档案边界推出）。保留共同 rank-one 准入和真实符号质量，不使用逐行正性，故实际 charge4、charge5 分别完全一致，raw5 ideal-minus-finite 恰等于 raw3 的 ideal-minus-finite。对实际第五索引库及原第四 wire record image/integer admission 构造，原 0<e<3/25600、chi<e/10 下存在预 N 有限网格，完整 raw5 归一化密度差 < densityReserve/8；复用已支付第三层同一预算，不重复扣除。三个模块共35个公开声明经普通编译、leanchecker、标准公理审计通过。仍未认证完整第四 3699127 行原始二进制 payload 的解析绑定，不把任意 records 误报为已绑定实际文件。结论限于 raw reciprocal-totient density（w=0、cap=N、z=N^(19/96)），尚未接通真实 small-prime presieve、rank6/8/Full87、All22/F037；完整新鲜根构建未做。

[档案几何](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackArchiveGeometry.lean) · [增益保持](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackArchivePreservation.lean) · [实际档案支付](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackArchivePayment.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackArchivePayment/VALIDATION_RESULTS.json)

## F035/F037：实际有限第五层小素数附着密度传递

复用已认证的真实 finitePolicy5、raw5 密度支付与实际 sign-sensitive small/rough 附着基本引理。在 cap=N、z=N^(19/96) 上，精确证明 physical5=rough5(0,z)-projection5+attachment5，projection5 非负；同一有限网格先于 epsilon 和 N0 选择，nu*epsilon<.001 且 <sigma(m)/128。任意 eta>0 下 attachment5 非负且归一化 <=eta，实际 physical5 归一化 <=理想 raw5 归一化+u/8+eta，同一 rho 满足整数筛上界。利用真实 finitePolicy5→ideal policy5→ideal policy6→ideal policy8 的准入包含与既有物理范围定理，证明实际有限 rho 非零模数 <N^.599；同时理想 raw5 可用理想 raw3 减真实有限 charge4/charge5 表示。此前 u/8 不重复扣除，eta 为独立可任意缩小的密度附着误差，未指定新增预算比例或使用 compilerReserve。13 个公开声明通过普通编译、leanchecker 及标准公理审计。仍需完整原始第四二进制档案绑定、后续第六第八层及 Full87 的真实 signed gain/密度、selected-tail/PP 和 All22/F037；没有断言两套物理系数密度的绝对差或全新根构建已通过。

[实际物理密度](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackPhysicalDensity.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackPhysicalDensity/VALIDATION_RESULTS.json)

## F035/F037：原第六十一组及后续十九组、87源域的历史增益保持

复用已验收的真实有限第五策略与原始第六、八层源定义。原十一组真实第六动作的 ideal policy 精确一致；有限策略在实际第五祖先下重测原准入条件，低于mu时新旧一致，高于mu时继承原父级，因此有符号增益相同，raw11 的 ideal-minus-finite 精确等于 raw5 的差。后续十九组的每一原始仿射行库确有严格首坐标壁，按实际当前 cap 逐阶段取最大值。原87源域的直接续树保留 literal owner read 与原 newCap，低于mu父树一致、高于mu不执行动作，故增益保持。完整六层含632104个保存行的 source 输入边界仍明确保留为 SavedSixthInput，须认证每个 source 的首坐标≤mu；不宣称保存行已绑定或全部认证。由同一有限 mesh 再选 epsilon、N0，原十一组的 raw/physical 密度支付已证明，完整6+raw87的同一结论则以该保存行边界为前提。附着误差任意 eta，既有 u/8 不重复支付。54公开声明经普通编译、leanchecker及标准公理审计通过。未证明真实保存行数值增益、最终唯一 owner/有限盒 Full87、完整原始第四字节绑定、F043/All22/F037 或完整根构建。

[源码](sources/ImbalancedChen/P1HistoricalFifthFiniteFallbackLaterPreservation.lean) · [验收](evidence/P1HistoricalFifthFiniteFallbackLaterPreservation/VALIDATION_RESULTS.json)

## F035/F037：实际保存六层档案首坐标条件消去

从此前已验收的 c9d46395 原始六层档案六段 Git 证据 zip 恢复 P4AOriginalSavedSixthArchive.olean（591578344 bytes，sha256 与原 OUTPUTS_AFTER_NORMAL.json 完全一致）。直接在原 55625280-byte NPY literal 上认证 136+88*i 的八字节字段，不新建 typed data。检查器正确性、54个原始分段的普通 kernel decide、原长度精确拼接全部通过；forall i:Fin632104, word i 1<=77，因此实际 Source i t 的 denominator=400 与 InBox 推出 t0<78/400<mu。实际 SavedSixthInput = 原 Source/oldUpper/endpoint，消去上一轮完整第六层和原87域直接续树的保存行边界前提，继承同一 u/8 raw defect 与任意 eta 的实际附着单侧物理密度上界。70公开声明 transitive 标准公理审计通过；检查器、最终绑定模块独立 leanchecker 通过，六个计算段普通编译的内核已检查，但本轮未逐段第二遍独立 leanchecker，区别记录于凭证。仍不宣称全部保存行几何/数值收益、原始第四字节认证、Full87 唯一 owner/有限盒 compiled policy、selected-tail、PP、All22/F037 或完整根构建。

[全表绑定](sources/ImbalancedChen/P1SavedSixthFirstKeyBinding.lean) · [验收](evidence/P1SavedSixthFirstKeyBinding/VALIDATION_RESULTS.json)

## F035/F037：Full87 原始严格内区与真实有限第八续树

复用原 StrictActionTrim 与 FiniteEighthCap 证明，在最小依赖环境修复仿射连续性、有限有理字母表的整型强制转换。87 个原始源域各自是原严格内区的递增并；同一预 N 分辨率的 downward cap 舍入误差小于两个步长、保留至少一个步长，保留 comparison/完整平方/选中补集平方正余量及原选中 tent 与终端门限。实际 chosen owner 读取具有原 Source 见证，cap 属固定有理字母表；在已绑定实际 saved-sixth 的父树上冻结第八祖先，有 cap 则执行原普通续树，未读到则继承父树，前八层不变、偶层保留。44 个公开声明经普通编译、leanchecker 和标准公理审计通过。原 ownership 完整证明第一次超时、符号掩码重写后仍有实际源行及 elaboration 错误；未验收、不计为全局互斥或唯一 owner。此处仍缺实际第六父级与 comparison 的联合上界、每源覆盖、有限盒动态 owner 与严格预算支付、All22/F037/PP；未认证完整根构建。

[实际有限第八策略](sources/ImbalancedChen/P1Full87ActualFiniteEighth.lean) · [验收](evidence/P1Full87ActualFiniteEighth/VALIDATION_RESULTS.json) · [唯一 owner 未闭合记录](evidence/P1Full87ActualFiniteEighth/OWNERSHIP_OPEN.json)

## F035/F037：Full87 原始源域全局唯一 owner、真实读取及有限父树差分保持

原 87 个标签的有限签名单射及所有同类不同标签的非 winner 分离掩码已完成普通编译、内核复核及公理审计；62 个原始关键仿射行系数已直接绑定原常量。原完整 Source 的任意实数历史点满足原 winner tent、全部严格非 winner plane 和真实 chronology kind；由共同 winner、共同 comparison、共同 kind 与相反 affine 分支矛盾，证明全局 source_owner_unique 与两两不交。此前候选及失败诊断仅保留历史记录，本轮已消去其唯一 owner 阻塞。实际第八祖先 owner read iff 原 Source；正余量内区互斥，每个严格原始源点在某固定正内区和所有充分细的舍入尺度均能读取。固定内区及有限 cap 尺度下，真实有限第八层在理想／有限回退第六父树上的 signed gain 相同；其 raw density 父树差分精确等于第五层已支付的差分，不新增 u/8 支出。三个模块共50公开声明全部专项普通编译、leanchecker 与标准公理审计通过。此处未证明全域统一有限盒覆盖、trim/第八 cap 舍入本身的密度误差、实际第六级别≤comparison、完整第四原始字节绑定、全部保存六层收益、Full87 最终物理系数及 All22/F037；未运行完整新鲜根构建。

[全局唯一 owner](sources/ImbalancedChen/P4AOriginalFull87Ownership.lean) · [真实读取和父树差分](sources/ImbalancedChen/P1Full87ActualOwnerCoverage.lean) · [验收](evidence/P1Full87ActualOwnerCoverage/VALIDATION_RESULTS.json)

## Actual Full87：同一物理系数的支撑范围

对 `P1Full87ActualPhysicalGain` 使用的实际 saved-sixth／finite-eighth 策略，保留原 `actualSaved`、十一组与后续十九组第六层动作及原第八层 source-owner 读取，覆盖理想／有限 above-mu 回退两种标志。在 `0≤d.e`、`N≥2` 下，真实保留粗模数严格小于 `N^(299/500)`；同一 sign-sensitive small/rough 系数非零且 `L≤N^epsilon` 时，完整模数严格小于 `N^(299/500+epsilon)`，故 `epsilon≤1/1000` 时小于 `N^(599/1000)`。显式保留 epsilon，供后续端点膨胀单独核算剩余支撑余量。4 个新公开引理通过普通编译和传递公理审计，包含 2 个私有辅助证明的完整模块通过独立内核复核。必要依赖 `P5ActualCommonRefinedRange` 修复三处证明接口错误，20 条定理陈述不变，已在同一隔离上下文中重新编译、复核并逐条审计；实际第八策略也重新编译和复核。新增关闭锁定公式 **0 项**，不计入 G19 数值行进度；最终 tagged box-compiled 系数绑定、选中补集与三因子分解、F043 及 F037/All22 仍须各自供应。未运行完整新鲜分支构建。

[源码](sources/ImbalancedChen/P1Full87ActualPhysicalSupport.lean) · [验收](evidence/P1Full87ActualPhysicalSupport/VALIDATION_RESULTS.json) · [验收范围](evidence/P1Full87ActualPhysicalSupport/README.md)

## F030/F035/F037：实际 Full87 的联合参数与任意小物理密度误差

在同一实际 saved-sixth／finite-eighth 策略上，先选 trim、cap 分辨率、e/chi 和原档案分辨率，再选有限回退网格 m，然后选 beta，最后选 N0。复用任意误差的第五层 raw 支付及当前第八层的精确差分恒等式，将原 87 项积分近似、有限回退近似和整套策略的一次小素数附着各分配 eta/3，得到同一实际 rho 的归一化密度严格小于理想第六层父树 raw 密度减原 87 项积分和再加 eta，eta 可任意小。无需固定支出 densityReserve/8。该 beta 同时满足 nu*beta<.001、nu*beta<sigma(m)/128；同一 rho 的全整数筛上界、N^(.598+nu*beta) 及 N^.599 支撑界一并成立。一个新公开定理已通过普通编译、独立 leanchecker 和传递公理审计；源码、依赖上下文及日志哈希均已核对。第四原始记录的整数几何已实例化，其完整字节档案绑定仍是独立边界。最终 tagged ALL/ANY 细网格系数、对应误差支付、因子分解与 signed PP、完整 All22 数值端点仍待接通；新增关闭锁定公式 **0 项**，G19 数值行新增 **0 行**，未做全新完整分支构建。

[联合密度源码](sources/ImbalancedChen/P1Full87ActualJointDensity.lean) · [验收](evidence/P1Full87ActualJointDensity/VALIDATION_RESULTS.json) · [参数和误差说明](evidence/P1Full87ActualJointDensity/README.md)

## F023/F030/F035/F037：真实标签系数、细网格支撑与显式密度缺陷

将当前实际 saved-sixth／finite-eighth、finite=true 策略绑定到自身有限祖先标签：原 Gamma 表、真实第二／第三有限回退 cap、原第八源 owner/cap 和既有有界历史词均在 N、tau 之前固定。逐秩证明真实策略与读取分类一致，native 模式保留实际 complete6 actualSaved 指数；没有编码完整保留判定或添加全部仿射符号标签。命名同一 tagged rho，沿用上一轮 m→beta 的参数顺序，再选 tau0，证明原87积分增益的归一化密度界加上精确的 B/(nu*beta²)*changedMass 缺陷，同时给出该 rho 的全整数筛上界、绝对值≤1、平方自由／与N互素载体和严格 N^.599 支撑。支撑膨胀以 nu*beta+tau*J0(nu*beta²)<.001 显式支付。

三个新模块及必要 Held 几何供应者均通过普通编译和独立 leanchecker；20个公开声明（11个新声明、9个复用声明）的传递公理审计仅含三项基础公理。Held 中12条定理陈述除保留字引用外不变，修复局部语法／证明接口。细网格 changedMass 的任意小量支付仍未证明，不能把显式缺陷项当作零或已扣预算；当前实际 native 指数到经验证有限仿射程序的身份桥仍是下一缺口。完整第四原始字节绑定、All22 数值端点及同系数因子分解／signed PP 保持独立。新增关闭锁定公式 **0项**，G19新增 **0行**，未做全新完整分支构建。

[实际读取](sources/ImbalancedChen/P1Full87ActualCompilerReads.lean) · [细网格支撑](sources/ImbalancedChen/P1Full87ActualTaggedSupport.lean) · [同一标签系数](sources/ImbalancedChen/P1Full87ActualTaggedCoefficient.lean) · [验收](evidence/P1Full87ActualTaggedCoefficient/VALIDATION_RESULTS.json) · [精确范围](evidence/P1Full87ActualTaggedCoefficient/README.md)

## F037 子步骤：实际标签系数的 changedMass 支出已支付

完成实际 native 第六层与有限仿射程序的身份桥，并从真实 changed cell 的首个奇数前缀分歧，构造包含固定 cap、同签名原生行及改变源 guard 的有限墙目录。原平方自由约数删除一个实际素数后由移动素数区间支付；墙目录不随 beta、N 或细宽度增长。沿用上一轮选定的同一 beta、同一 keep/tag 和同一 rho，先取 tau0>0 再取 N0，将 B/(nu*beta²)*changedMass 压至任意 eta/2，与原87源增益的 eta/2 合并。最终 exists_tagged_source_gain 的结论已无 changedMass 项，仍同时保留整数筛上界、绝对值≤1、平方自由／互素及严格 N^.599 支撑。

20模块具备普通编译和独立 leanchecker 成功记录；其中8个本轮重编／复核，12个按源码、直接依赖和对象哈希复用。合并环境重审104个公开声明，并对全部598个所属声明（包括私有和生成声明）核查传递公理及局部依赖图，仅含三项标准基础公理。16个旧 wrapper 经过静态导入／接口检查，未做完整新鲜分支构建。完整第四原始字节绑定、实际理想第六父树的 All22 数值端点及同 rho 的因子分解／signed PP 仍独立待办；新增整条锁定公式关闭 **0项**，G19新增 **0行**。

[最终定理](sources/ImbalancedChen/P1Full87ActualTaggedDensity.lean) · [实际误差支付](sources/ImbalancedChen/P1Full87ActualCompilerPayment.lean) · [验收](evidence/P1Full87ActualTaggedDensity/VALIDATION_RESULTS.json) · [声明审计](evidence/P1Full87ActualTaggedDensity/MODULE_AUDIT_RESULTS.json) · [精确范围](evidence/P1Full87ActualTaggedDensity/README.md)


## F037 子步骤：原始第四档案接通 Full87 标签密度

原始第四档案的 62,885,159 字节由已跟踪二进制文件直接读取。原 17 字节解析器产生 3,699,127 条无符号记录，按原顺序重编码恰得原字节。通过共用行类型的字段恒等式，将实际第四行库与整数准入谓词接到 `exists_original_fourth_tagged_source_gain`，保留同一个标签系数的密度、筛上界和支撑结论。

两个模块通过普通 Lean 编译和独立内核复核。8 个关联声明通过传递公理审计。第四档案逐行几何、盒子不交和 G1 数值下界仍待验收。All22、同系数 signed PP 和 F037 整体尚未闭合，本轮关闭整条锁定公式 0 项。

[原档案解析](../../ImbalancedChen/P1OriginalFourthArchiveWireSource.lean) · [实际密度](sources/ImbalancedChen/P1Full87OriginalFourthTaggedDensity.lean) · [验收](evidence/P1Full87OriginalFourthTaggedDensity/VALIDATION_RESULTS.json)

第四档案几何验收已接通分块解析。原档案前 255 字节的 15 条记录按原顺序进入完整行库，逐条通过整数几何检查。拼接定理以原解析器的精确重编码为依据，可复用到后续完整记录分块。两个新声明通过编译、独立内核复核和传递公理审计。[首块源码](../../ImbalancedChen/P1OriginalFourthGeometryBlocks.lean) · [验收](evidence/P1OriginalFourthGeometryBlocks/VALIDATION_RESULTS.json)

原始清单第 0 段的几何验收扩至前 150 条记录。Lean 已证明任何按 17 字节记录边界切分的字节段，均被原解析器按完整档案中的确切顺序解码为对应行段。几何检查随后在同一行段导出实际准入。第 0 段共 15,000 条记录，本轮验收了前 2,550 字节，整段几何仍待完成。[分段源码](../../ImbalancedChen/P1OriginalFourthManifestSegments.lean) · [验收](evidence/P1OriginalFourthManifestSegments/VALIDATION_RESULTS.json)

原第四档案 150 行的分项计时显示，暖导入 6.049 秒，解码并读取每个字段 7.307 秒，完整整数几何检查 42.332 秒。新的直接仿射角点检查保留原始两条新 tent 线与全部六条旧分支。Lean 证明它接入后的整体几何布尔检查等于原检查。同组 150 行上完整检查由 41.100 秒缩短到 32.660 秒，本轮正式几何覆盖 150 行。[直接检查源码](../../ImbalancedChen/P1OriginalFourthGapCheck.lean) · [验收与计时](evidence/P1OriginalFourthGapCheck/VALIDATION_RESULTS.json)
