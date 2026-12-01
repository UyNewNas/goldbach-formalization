# 主线 C 的 U5 供应与八组固定精度计数

基线为 `878197d4126c0ff05827ac911678cdd610334f5b`。远端 `dev` 的
`477b2a329d47e33a0e38a986e229fecb5cbf68fc` 对本轮涉及的 Lean 源码无差异。
工具链为 Lean `4.33.0-rc1`，Mathlib 固定于
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`。

## 证明出口

- `tendsto_nativeEnhancedHarmonic_adoptedH248` 将真实 U5 素数对的调和求和接到原增强三角域积分。计算保留八个仿射分支、401 个表格原子、严格素数顺序和闭格节点处的相邻最小值。
- `projection_for_every_small_beta` 先依照给定余量确定一个正的 β 上界。每个低于该上界且小于 `1/8` 的正 β 随后各有一个共同的大 (N) 阈值，对整块 U5 三角和所有保留策略有效。结论连接 `fullProjectedMainSum` 与同一个实际下筛系数的 `mainSum`。
- `signedPrimitiveSum_eq_physical` 保持原有符号系数。完整模数 `q = (p₁p₂)k` 唯一确定原素数对和筛除数，且是正的平方自由整数，与 `N` 互素。合并后的系数绝对值至多 1。
- `adopted_floor_le_of_active_right_endpoints` 把 U5 范围内的 H248 比较归约到编号 113 至 199 的 87 个开区间的右端点。节点仍使用相邻表值的最小值。定理接收右端点不等式和下改进函数的单调性。
- `argument_mem_Icc_of_coordinate_box` 用原 max/min 仿射式证明参数在闭盒的两个相对角之间。该区间可用于逐格的 H248 最小值和普通筛函数端点查询。
- `adopted_integral_eq_sum_cells` 将真实 H248 核的积分精确分解为原半开网格上的积分和。对角格保留严格次序。512 分格的实际索引数由 Lean 证明为 131,328。`le_adopted_floor_on_cell` 将与闭参数区间相交的 H248 表格下界用于整格，遇到共享端点时同时处理两侧表值。
- `eventually_originalU5_normalized_count_beyond_classical` 将真实投影主项、经典 BV 截点以上的有号互素均值误差和任意正的归一化余量接到 `currentChenUpsilon5`。短模数估计在完整模数上的 `panModulusCutoff N B` 含端点。中心素数误差通过统计 (N-p) 的正因数支付。模数素数的重定中心代价通过最大素因子与倒欧拉函数总质量支付，适用于同一物理支撑的每个子集。
- `eventual_D12_of_fixed_precision_original_grouped_suppliers` 在一个 δ = `10⁻¹⁰` 上接收 `3U1+U2`、`U3+U4`、`U5`、`U6`、`U7`、`U8`、`U9`、`U10+U11` 八组定向估计。`U6` 与 `U11` 使用同一个 `E N`。
  局部误差合计 `10δ`，平方因子与单位造成的计数损失另扣 `10⁻⁹`，两笔都在原严格系数余量内。因此得出最终精确计数 `currentC * singularNormalization N ≤ D12 N`，并由此得到任意正 ε 的 `hLower` 接口。

## 经典范围与分格核验

14 个直接目标通过 `warningAsError` 严格编译，9 份精确接口检查和 17 个选定项目模块的 `leanchecker` 逐个内核回放通过。18 份出口公理检查的并集为 `propext`、`Classical.choice`、`Quot.sound`。联合导入闭包的 194 个项目源码和对象哈希均已核对。67 个对象从源码编译，127 个复用源码匹配的对象。其余导入使用编译器正常的导入信任。

`.lake/mainline-c/verification.json` 保存该轮精确接口、传递公理与回放记录。`.lake/mainline-c/report.json` 绑定最新目标联合导入闭包的项目源码与对象哈希。

## 逐格解析下界与秩一误差

- `concaveOn_normalized_lower_sieve_factor` 从真实 Suzuki 偶层积分递推与奇层单调性推出归一化下筛函数在 `[2, ∞)` 上的凹性。结论涵盖 `s = 4` 的分段接合点。
- `P5OriginalU5CellMoments` 证明矩形格与严格对角格的质量和两个一阶矩。对角格若端点为 `l,r` 且 `L = log(r/l)`，三个值为 `L^2/2`、`(r-l)-lL`、`rL-(r-l)`。
- `residual_plane_query_on_cell` 用原 max/min 仿射式和格端点比较证明所选平面确为实际筛参数的下界。`cell_integral_ge_of_affine_chord` 将两端点的普通下筛估计、精确仿射矩和同格 H248 修正合成为原核积分的下界。
- `primitiveClassicalComplement_eq_singletonPP` 将经典截点以上的有号尾项精确改写为 Part 3 的秩一素数乘积误差。素数前缀、互素均值和原实际 `physicalRho` 保持在同一等式中。

这五个模块的精确接口检查与逐个内核回放全部通过。11 个出口检查只使用三项标准公理。联合编译中 19 个直接目标启用 `warningAsError`，222 个项目模块的源码与对象哈希已匹配。增量核验记录保存在 `.lake/mainline-c/verification-followup.json`。

## U5 的历史 Q80 查询与逐格下界

`sf_contains_actual` 证明原 `sf 16384 8` 有理查询包住实际下筛函数。`sf_contains_normalized_lower` 在原查询域 `q ≥ 2` 将它接到 U5 使用的归一化下筛函数。历史 `logI` 给出每个真实对数的有向区间。`cellMomentsQ80_contains` 验证矩形格和严格对角格的三项整数区间包住各自实际积分矩，并在 512 分格各抽取一格逐字匹配原作者算法的六个区间端点。

`flatOrdinaryQ80_add_correction_le` 与 `chordOrdinaryQ80_add_correction_le` 用原整数运算顺序给出普通贡献下界，并保留该格可加的 H248 修正。原历史查表银行与现用 H248 的 200 个分子由内核逐项核对，闭格查表下界包含两侧相邻格的节点规则。将原先重复的区间操作复用到同一算术核心，同时保留已存在矩形格算法的定义等式。6 个严格目标、4 份接口检查、6 个独立内核回放与 151 个项目源码和对象匹配均通过，首轮证据在 `.lake/mainline-c/q80/core-verification.json`。

`residual_mem_residualRangeQ` 验证原五个仿射平面及其 min/max 组合给出的有理残差范围。`cellNumerator_le` 把真实筛查询、密度积分矩、所有合格弦择大、同格 H248 查表及两次截零合为原逐格整数下界。`validCell_512` 一次证明 512 分格的全部区间守卫，`totalNumerator_512_le` 对原 131,328 格的整数表达式求和并界到真实积分。精确接口核对了 `(37,111)` 格的历史残差端点及四个弦筛选边界，并包含一格完整下界和总体积分接口。严格编译、接口和回放通过，联合闭包 153 个源码和对象哈希一致。增量记录在 `.lake/mainline-c/q80/geometry-verification.json`。

`table_matches_prefix` 证明逐项通过原递推检查的有限前缀等于历史筛表对应区间。`prefixPoint_eq_point` 只从该前缀读取两个节点，保留原插值及有向舍入。测试在第一个更新区间的半步点 `65537/32768` 上核对了原程序的两个 Q80 整数端点。原程序的 912,930 次筛查询对应 3,478 个不同有理参数，可用同一已核验前缀按参数复用。

本轮联合核验覆盖 8 个严格目标、6 份精确接口和 8 次独立内核回放，154 个项目源码与对象哈希一致。出口仅使用 `propext`、`Classical.choice`、`Quot.sound`。记录在 `.lake/mainline-c/q80/verification.json`。

## P2 的 H248 锚点归约

`P2OriginalU5H248SuffixData` 用原 Q80 表与权重验证 250 个有向后缀比较和 200 个对数权重的有理比较。`archived_endpoints_from_anchors` 将有理权重接到真实对数并作误差压缩，上筛低位区域由 23 个常值段右端点覆盖。`adopted_floor_le_from_anchors` 在指定的上、下筛单调性、非负性、可积性和普通 Wu 交叉积分不等式下，从这 23 个锚点推出原三角域所需的 H248 下界。

整数与实数两个模块均通过严格编译及独立内核回放，接口检查的传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。源码、对象及接口回执保存在 `.lake/mainline-c/p2-suffix/verification.json`。

`wu_adopted_floor_le_from_anchors` 已接入真实 Wu 上、下改进函数。给定 `0 < δ ≤ 1/10`，其余输入为同一 `δ` 的 23 个 `H δ` 锚点比较。实际非负、反单调、可积与两条交叉积分性质全部由固定来源定理提供。补编了 54 个固定研究依赖，复用前轮已绑定的 43 个对象。`P2TableActionSoundness` 与真实锚点归约两个模块通过严格编译、精确接口和独立回放，记录在 `.lake/mainline-c/wu-anchors/verification.json`。

`wu_adopted_floor_le_from_reduced_anchors` 进一步在原第 95 至 99 格的常值平台上使用普通上侧后缀，从其余 22 个锚点推出 `H δ 3` 的比较。归档数值逐项保持，原 23 锚点接口也通过复核。三个严格目标、三个接口及三个回放的当前记录在 `.lake/mainline-c/wu-anchors-22/verification.json`。

首锚点 `s = 103/50` 的原候选是合并 W2 表第 5 行。该行的 `FullHParameters` 条件有严格余量 `355801/33309801`。原生 `SecondFunctionalCoupledFeedback.actual_limit` 使用完整 `Γ5` 普通项，须在同一母盒上证明相应切换成本界。归档节省采用坏区扣除与正替换，须先证明同源分解才能接到原生公式。精确整数复算定位了行数据与缺项，锚点实际不等式仍待证明。

## P1 的选定策略与长模数支撑

`selected_physicalRho_nonzero_modulus_lt_theta` 复用固定源码 `3aafcd2464df9486f98788a657086db9d686b187` 中已审计的实际行上界。原 pair-root 接纳轨迹限制粗筛因子，小 Rosser 因子由 `attachmentNu * β ≤ buffer` 支付。对原 `selectedPolicy`，同一个实际 `physicalRho` 的非零完整模数严格小于 `N^(599/1000)`。`liveClassicalTailModuli_selected_subset_cap` 将这一上界接到秩一误差所用的活跃长模数集合。

两个目标的严格编译、精确接口和独立内核回放均通过。隔离图含 295 个项目模块，所需 `ReboxingSorted` 闭包的 43 份固定 Goldbach 研究源码全部从源码编译，并保留逐项哈希回执。兼容修复采用原审计版本的证明表达式。目标与外部依赖记录位于 `.lake/mainline-c/selected-cap/verification.json` 和 `.lake/mainline-c/selected-cap/research`。

`eventually_selected_primitiveComplement_endpoint_paid` 在原上端薄带给出任意对数阶的有号误差界。`exists_originalU5_singletonLowerTrim_power` 在 `ceil(2*N^(1-κ))` 截口下给出 `O(N^(1-κ/2))`。合并定理 `eventually_selected_primitiveComplement_smooth_paid` 在明示平滑支撑条件下以任意正的归一化余量支付两端，余下是同原活跃尾部和同实际实系数的平滑秩一 PP。两模块、精确接口和回放均通过，回执见 `.lake/mainline-c/selected-endpoint/verification.json`。

## 真实起点组的中心损失

`eventually_actual_grouped_starts_total_pi_lower_paid` 将实际 `3U1+U2` 放在一个共同阈值下，把四份中心素数损失合并为任意正的归一化余量。两项使用各自的实际编译密度与有号 `compiledSharpError`。总素数均值误差定义提取到 `P5OriginalTotalPiError`，保持原限定名称和公式。通过精确接口、独立内核回放与 91 个项目源码和对象绑定核验。见 `.lake/mainline-c/starts-centre/verification.json`。

`exists_original_common_beta_grouped_count` 用实际 Rosser 密度投影为两项选择同一组 `C,K` 和 `N` 阈值。阈值先于两个保留策略与有限分割，舍入损失、小 β 损失和同权有号误差逐项保留。原始密度余量模块与该定理均通过严格编译和内核回放，精确接口及 93 个项目源码和对象的回执见 `.lake/mainline-c/starts-beta/verification.json`。

## 剩余的原始供应

U5 调和极限使用已经指定的 H248 表数据。P2 仍需证明 22 个真实上筛锚点，并把许可后的数值接到原四轮带标记计数的下界。经典 BV 以上的同一有号 ρ 仍需平滑秩一 PP 估计，并须把许可后的计数主项和调和积分、`savedL5` 数值界接起来。HB 分支可对照 Y12 的 `P5OriginalU5SharedAttachment.normalized_count_for_every_small_beta`。

原 512 分格的 `sharp-248-pair-refinement-512.json` 给出 131,328 个 U5 格。以原作者 `certify_sharp_184_baseline.py` 的 `pair_cell`、`Ordinary(16384)` 和原 H248 表重新执行所有整数行，退出码为 0，Q80 总分子恰为 `2870595040977434131076026`。该有理数等于 `savedL5`。输入哈希和复算值记录在 `.lake/mainline-c/savedL5-arithmetic.json`。

`independent-sharp-248-pair512-replay-20261008.json` 的独立下界比 `savedL5` 高 `700446113275003115986871 / 324518553658426726783156020576256`。两份证书所绑定的 H248 表哈希与本地表一致。Lean 已证明所有格的有理守卫与符号整数总和的积分下界，仍需核验整数总和等于历史分子 `2870595040977434131076026`。

八组装配的前提仍是八个实际估计。`U3/U4` 原表增益有独立积分账本证据，实际历史行的完整许可与有号误差仍待供给。同掩码裁剪与 `U10/U11` 的母格替换，以及 `U7/U8/U9` 的实际有号乘积估计，也必须接到各自的组。最终 `hLower` 仍待八组实际估计齐备。

`hstarts` 仍需同策略起始密度的望远镜恒等式、实际积分端点、舍入损失的小量界和有号秩一误差估计。


## 512 分格整数求值桥与分列核验证书（续推）

`ab614a02b983ad96faa352c4078edbd22ef5f1ec` 的 `P2HistoricSieveArrayEval`
证明原历史递推、查表和插值与数组求值完全相等。
`ecc0544d1d461b8360cace8ed26e2e65f884d026` 增加 `cellNumeratorWith_eq`、
`logFromArray_eq`、`arrayNumerator_eq_totalNumerator`，共享同一个历史筛数组
及 512 个格对数，原几何、普通弦候选、修正和双截零保持定义等价。
隔离依赖闭包 154 个项目模块，134 个源字节匹配并复用对象，20 个变化
模块从 `ab614a02` 源码重新编译，目标 Geometry、ArrayEval、新 ArrayEvaluation
均通过独立 `leanchecker`，新增出口公理只有 propext、Classical.choice、Quot.sound。

在上述固定 Lean 4.33.0-rc1 环境运行：

```lean
import ImbalancedChen.P5OriginalU5HistoricalArrayEvaluation
open ImbalancedChen.P5OriginalU5HistoricalArrayEvaluation
set_option maxHeartbeats 0 in
#eval arrayNumerator 512
```

退出码 0，结果恰为 `2870595040977434131076026`（101.39 秒，峰值 RSS
6779297792 字节）。这是全格 Lean 运行时复算，**不是内核证明整数等式**。
直接对 8 分格运行 `decide +kernel` 的试验于 48.90 秒失败（Decidable 归约停滞，
峰值 RSS 12587233280 字节）；不采用加大整张表归约规模或 native_decide 的办法。

`4d1230b380ab5be15e58f57fcc127c1f122cc4b4` 增加
`sum_cells_eq_sum_columns`、`arrayNumerator_eq_sum_columns`、
`totalNumerator_eq_of_column_certificates`，按第二坐标精确分割成 512 列，
第 j 列含 j+1 格，包含对角格。三个定理严格编译和独立回放通过，
传递公理仍为上述三项。下一步使用已有 `P2HistoricSieveCertifiedPrefix`
的递推验收定理核验有限节点块和查询值，再进行列内整数运算认证。
当前仍缺所有列值的实际内核证书；不能据此关闭 savedL5、U5、P5.6 或 hLower。


## 历史 Q80 筛表块证书（续推）

- `93f20fcb9c48c5a7ab498d3e6b7910bfe908b3ab`：`checkedBlock_step`、
  `table_matches_checkedBlocks` 将 64 节点块的逐项验证接到原始历史递推的精确前缀。
- `4df5a5e18b2bdaa4979f01cc4e38ff0b5f2df21a`：`update_eq_step`、
  `checkRows_step`、`blockNode_at`、`checkBlock_of_firstStrip` 证明顺序窗口
  扫描与原始块检查的接口（首条延迟带 i≤3g，两个延迟节点为 initial）。
- `3135fac6e8eca3555c9d65bee4f1f5b7f7407396`：首个非恒定块的 64 个实际
  整数节点已通过 `decide_cbv`、严格编译和独立 `leanchecker`，
  得出 `first_prefix_eq_table`（i≤32832）。公理仅 propext、
  Classical.choice、Quot.sound。验收用时 13.87 秒，峰值 RSS 4002988032 字节。
  `decide_cbv` 不是 native_decide，证明对象独立回放通过。

Lean 运行时枚举得到 U5 网格的 3478 个不同查询，其 queryIndex 最小
32768、最大 81841；因此插值需要至 81842，按 64 对齐为 81856，即 767 个
非恒定块。该覆盖范围是运行时结果，尚待证明。前四块联合核验的原索引
检查器 150 秒超时，顺序窗口的 decide +kernel 120 秒超时；
顺序窗口的四块 decide_cbv 尝试状态为 timed_out（120.14 秒）。
只将单块已经验收的 64 个节点认定为完成，不认定剩余 766 块完成。
下一步应以独立小块、复用已认证的边界节点以及 delayed windows
推进实际证书；尚无 totalNumerator 512 的内核等式。


## 局部续接与压缩检查点：已认证至 34048

P1 环境的四块联合试验（任务 job_c7a74b3c9fac48268ab77622ba2d1396，
3600 秒、18432 MiB、4 核配额）运行 1005.10 秒后主动取消，峰值
4321570816 字节。未取得编译出口，不将该试验计入已核验数量。

- `04e46a2dd28ecaf16e58ca386847d7e767b8e6a1`：
  `table_eq_update`、`table_eq_initial` 暴露原完整历史表的逐节点递推与初始值。
- `0604a54a9bd4a0eab6f384ba66193b14ded896e6`：
  `checkedRows_table`、`firstStripRows_table` 以已认证的前一节点和两个
  延迟窗口直接证明真实表的连续节点；不归约全局候选 bank。
- `a290d27ea88194d43e1ef4710d3a57071da8638a`：
  第 2–4 块共 192 个节点通过严格编译、leanchecker、公理检查。
  新模块编译 6.673 秒、独立回放 6.519 秒，整个任务 22.287 秒；
  峰值 RSS 4066263040 字节。至此已认证 256 个非恒定节点。
- `0de00200c8111f83832b74f6ffb599fbfc87a09a`：
  `run_eq_table`、`checked_step`、`checked_interior`、
  `checked_endpoint` 通过严格编译和独立回放。首条延迟带只保存块端点，
  块内任意节点由原逐步递推恢复，不要求保存 64 个中间字面量。
- `eda5db68b3c5419d32185cdc458e2edab39b932d`：
  第 5–20 块的 16 个真实端点检查及 1024 个中间节点等价性通过严格编译、
  leanchecker 和公理审计。局部 `cbv.maxSteps=5000000`（默认 100000
  步不足），编译 22.851 秒，回放 12.192 秒，总任务 38.949 秒，
  峰值 RSS 4704849920 字节。数值 checked 只依赖 propext；
  interior 与 endpoint 只依赖 propext、Classical.choice、Quot.sound。
  新模块 olean 约 46 MiB；后续需分块控制证明对象体积。
  所有已提交源码 Git blob 与验收源一致。

已认证区间 i=32769..34048 共 1280 个非恒定节点（20 块）。
以运行时枚举给出的 767 块目标计，尚余 747 块。
查询覆盖上界本身仍未完成形式化；后续延迟窗口不再恒为 initial 的条带
必须接入前段真实节点。尚无 totalNumerator 512 等式内核认证，
不将 U5、P5.6、hLower 认定为完成。


## U9 numerical closure and original consumer integration

Following the calibrated A/B/C dependency DAG, prioritize independent P5.6 groups rather than extend the U5 table infrastructure before closing other available obligations.

- `7a25e7283c3a234a52de990fb57b985f284e4723`: `P5OriginalU9IntegralCertificate.lean` proves `integral_enclosure` and `original_integral_endpoints`. The original logarithmic integral is enclosed by finite Taylor/geometric polynomial integration with absolute error at most 1e-13. Exact rational comparisons verify both saved endpoints; no new axioms.
- `36fa60e7be0c36817ff401dfbd3d5945cf0139a6`: `P5zUpsilon9OriginalSlot.lean` consumes the certificate directly. Both `p5z_original_h9_of_fixed_actual_rho` and `p5z_original_h9_of_actual_full_policy` no longer require `hUpper` or `hLower` numerical integral premises. Existing numerical envelope and same-coefficient analytic interface retained.
- Verification: final certificate blob `94791e0949beced239bcd09679b7019bb191022e` strict build 25.07s, independent leanchecker 11.686s; slot blob `dcc5d780d7c4082ef3d7276da369e2bfc22e7604` verified in a 150-project-module closure (134 reused, 16 rebuilt), 103.76s total, independent kernel replay and exact signature inspection passed; direct strict slot recompile 5.606s. Exported declarations depend only on propext, Classical.choice, Quot.sound. Unchanged dependencies may emit existing lint warnings. This is targeted validation, not a full repository CI rebuild.
- Remaining h9 inputs: actual policy licensing, modulus cap/support, same-k density supplier from A, and actual rank-three signed PP for each of the three ordered U9 branches from B (log-power 3). Neither the U9 full mean nor hLower is claimed closed. A/B/dev branches unchanged; U5 work remains at its prior verified boundary.


## U8 numerical closure and original consumer integration

- `5fab12ba982bd6ea2a32cb6ff725d5e5733a41f4`: `P5OriginalU8IntegralCertificate.lean` proves `integral_enclosure` and `original_integral_endpoints`. Reuse the literal U8 Fubini dictionary and U9 inner log primitive. Centered expansion at 6251/30000 over radius 3749/30000, 22 variable-log and 48 geometric terms, gives absolute integral error ≤ 2e-10. Exact rational comparison proves both original endpoints; the integral error is included in the comparison.
- `33aca5c806bcccde11353ae8fb7b2adca497f299`: repair the original marked-family coprime correction inequalities without changing their statements (nonnegative multiplier and signed finite identity).
- `bc1cd3d2894c1e42eee4356ddd38027ece9d774f`, `90f40360ce6bfe12069a5b2e84002c4aa6db604a`: close the existing unnamed sections in original U8 arithmetic source and physical PP modules. Original declarations and hypotheses are preserved.
- `37aef98f6883c78df7bc9d7a9ad5942543fb1ef6`: fix original slot section boundary and inequality orientation; remove both numerical premises of `p5z_original_h8_of_actual_full_policy` by consuming the actual proved endpoints. Its original density coefficient, physical weight and actual signed PP assumptions are unchanged. Repository grep found no other direct callers of the modified slot at baseline.

Verification: P1 pinned Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. 182 project modules in the baseline U8-related target closure, 173 reused, 9 existing modules compiled/repaired, plus new U8 certificate. Certificate strict compilation 42.595s, independent leanchecker 25.425s, both exports audited; slot strict compilation 7.406s, replay 6.693s, signature and transitive axioms audited. Repaired dependencies separately replayed. All pushed source blobs match verified local files. Exports only depend on propext, Classical.choice, Quot.sound. Old dependency lint warnings are not root build failures; targeted validation is not full repository CI.

Remaining h8/h9 obligations are actual same-policy density, scope, licensing, and physical rank-three signed PP at log-power 3, with h9 on its three ordered weights. U7 integral endpoints, U5 full numeric and H248/PP license, starts/table/mask suppliers remain open. The full h8, h9 and hLower are not claimed proved. P1 disk free at last check about 324 MiB; no global cleanup or changes to A/B/dev.


## U7 original scalar integral and numerical closure

- `d0528dc025b5f251537318e84e40927330d54b4c`: exact substitution v=u/(1-t) and Fubini, yielding the literal U7 single-variable Buchstab integral over [59/191,1/2]. `reversed_integral` and `one_dimensional` passed strict compilation and independent kernel replay (12.682s total).
- `ec4d5738256a659070c600980da62948ca09a65a`: `split_integral` reduces the same J7 to the sum of the base integral over [0,73/191] and the actual second-Buchstab correction over [0,28/573]. Both branches and their seam are retained. Strict compile, leanchecker and axiom audit passed (17.375s total).
- `2b7a638329b14471a3616e69c1535f92dab8b0e6`: `P5OriginalU7IntegralCertificate.lean` proves `integral_enclosure` and `original_integral_endpoints`. Finite Taylor/geometric polynomials (71 and 52 coefficients), exact polynomial integration and rational comparisons prove an absolute total error ≤1e-13 and both original independent endpoints. Strict build 46.023s, leanchecker 17.172s; peak RSS 5007953920 bytes. No grid/ordinary-coefficient substitution. Source blob 308c75b94420f80b56906e7fc71aa7ca60cb7592.
- `c58ef3b375127d067d77e0f140c9011942ec1c6a`: original `p5z_original_h7_of_actual_full_policy` now consumes both endpoints directly, with the original mixed rank-3/rank-4 signed PP, same density coefficient and `hmass` unchanged. Existing arithmetic-family finite cardinality proof repaired for decidability instances, and existing PhysicalPP section closed. Direct slot dependency closure 160 project modules (153 reused, 7 built/repaired), strict slot compile, independent replay of all three modified verified modules, signature and axiom audit pass (final task 35.997s). Verified blobs respectively 327dfd98448161f3bead75613d80d6a3e34e194e, cdafe5065481ae259d7bfeca7f261e542a0ac258, 359d802b5c468d3033db3afcd489be1f22cf1682. All numerical and verified consumer exports depend only on propext, Classical.choice, Quot.sound.
- The existing source-supplied caller was adjusted in the same commit to the new signature (blob 601111f68c9da9911112cdda0ec1ad45fe7f25f8); that caller remains SOURCE ONLY / UNCOMPILED. Attempted its actual dependency closure; `P5U7OriginalSourceMass` compiled, but `P5U7OriginalBoundaryMass.lean` failed at the original derivative rewrite, continuity proof, reciprocal prime sum and logarithmic boundary estimate. No full source-mass or root acceptance is claimed. The remaining source route must be verified before eliminating hmass.

All six original numerical U7/U8/U9 endpoint inequalities have been kernel certified and connected to their existing conditional consumers. Remaining h7 inputs include actual source mass and mixed signed PP; h8/h9 retain same-policy density and actual rank-three signed PP. These are not closed h7/h8/h9 or hLower. U5 progress unchanged. P1 isolated target validation only; no full-repository CI, no changes to A/B/dev. Last disk free approximately 3.5 GiB.


## U7 actual arithmetic source-mass closure

- `e17890da693e64d8cc2ee76244dd45ca6e22afed`: original `P5U7OriginalBoundaryMass.lean` strict compile, leanchecker and both boundary exports audited (16.312s total). Repairs preserve mathematical statements, including arbitrary epsilon, uniform eta in [0,1], original 50 eta boundary bound and two-ledger 100 eta bound.
- `d901970eb637613b09290c5cfe9ff60207b31fbd`: repaired six existing source modules. InteriorBandError explicitly sums BOTH prime and semiprime row masses (fixes original Lean sum-body scope/free t); DoublePrimeTest fixes projection type inference; OmegaFubini uses an explicit continuous map and domain proof instead of expensive implicit elaboration; PairWeightCorrection supplies missing nonnegative reciprocal and multiplication order; RawMean fixes normalization and log-coordinate conversion; FullIntegralDictionary uses Measure.ae_prod_iff_ae_ae. No new mathematical assumptions.
- Verified the original downstream `p5U7Original_eventually_arithmetic_mass_le_integral`:
  for every epsilon>0, eventually the actual three-label plus four-label source cardinalities are at most (J7+epsilon)*N/log N. Original `P5U7OriginalSourceSuppliedRoute` (blob 601111f68c9da9911112cdda0ec1ad45fe7f25f8) now strictly compiles and independently replays; signature confirms neither hmass nor numerical hUpper/hLower remains. Both exported axioms are exactly propext, Classical.choice, Quot.sound. Final task job_1fb06a1abf704388b359efc2ce87ad76 succeeded in 27.279s, peak RSS 6869544960 bytes. Six committed source blobs match the built files. Reused the existing 172-project-module source-route dependency inventory and previously built U7 integral certificate; ordinary dependency compiles retain some lint warnings, while the terminal consumer used warningAsError=true. No full repository CI.
- Remaining h7 dependencies: actual cap, policy integral/certificate and gap, actual licensing/support, mixed rank-three/rank-four signed PP at log power 3 on the same rho. These must come from A/B or their genuine proved suppliers. h7 is still conditional; hLower remains open. No changes to A/B/dev. P1 isolated compiler, 3600s/18432 MiB job cap, about 3.5 GiB disk free at last check.


## U3/U4: reuse the H430 numerical certificate and prove actual prime-coordinate means

- `9d23321a12c569aa42ec492ed5b360a023ea2133`: import precisely the 52 missing project source blobs in the transitive closure of `Part5OriginalU34H430LedgerBridge` at the previously verified PR 18 commit `b9b49df42e5b2bcce2434000ce1652fa9cf7529c`. Its targeted CI run 46329624993 succeeded; the full integral certificate at 0230b3607fc6c3d1db9465c283f37a98efddfd67 passed run 46249239651. Comparing 181 project sources in this closure found 129 shared byte-identical sources and no differing shared source. lean-toolchain, lakefile.toml and lake-manifest.json blobs also match. Imported blobs are identical, not new proofs or a newly executed complete CI build. `U34H430_original_saved_cost_typed_tables` proves the strict saving by the two original typed table increments in unquartered units, including the 219 original cell appearances and knot clamp. `U34H430_baselineContinuation_absorbed` gives the corresponding Chen-quarter ledger relation.
- `12984b8d255b660ef532c564b61810cdaf0cfef2`: new `Part5OriginalU34H430HarmonicMean.lean` proves `tendsto_branch_nativeHarmonic`, `tendsto_U3H430_nativeHarmonic`, `tendsto_U4H430_nativeHarmonic`. The native sum uses the original chenSinglePrimeSelector on [N^a,N^U), exact 1/phi(p), and t=log(p)/log(N), with the factor t multiplying the original coefficient to convert dt/t to dt. The inverse image of each closed-knot/open-cell atom under the antitone clamped residual is order-connected; its actual indicator is transported by the existing affine-sandwich PNT theorem, with its original endpoints retained. The positive-width clamp is included, not treated as a null singleton in the prime coordinate. Integrate the resulting exact finite atom sum. U3 uses its ideal half-level tail, U4 the main residual throughout.
- Verification: isolated P1 Lean 4.33.0-rc1 target closure 122 source-matching project objects reused. New module strict build 8.587s, independent leanchecker 7.155s, total task 21.435s, peak RSS 6742732800 bytes; default-heartbeat strict source compile also passed. All three exported axioms exactly propext, Classical.choice, Quot.sound; source blob 09d54f2716739e76e3c1561c3351acd979183abf matches remote. No full repository CI or new check of the 52 already-accepted numerical modules.
- Remaining h34: bound the original H248 base integrals by savedU3+savedU4 (or independently certify the H430 final cost at the same required coefficient); establish actual selected-history W1/W2 count license on the original physical row Q, finite tail reserve and same-rho signed PP; then transfer the actual count to the now-proved harmonic mean. The numeric saving is not a count estimate. The U3 ideal-tail mean alone is not a finite-level tail payment. Neither h34 nor hLower is closed. No changes to A/B/dev.


## U3/U4: actual ordinary upper affine-chord license

- `7811c28fa873f51265c3030586bbf492b0507a7c`: `Part5OriginalU34OrdinaryChord.lean` proves `convexOn_normalized_upper_sieve_factor` on [3,infinity) from the actual coupled Suzuki equations and monotonicity of both factors, not from a piecewise interpolated table. `normalized_upper_sieve_chord` licenses the two actual upper endpoints. `upperAmplitude_eq_H` and `ordinary_eq_normalized_upper` identify the literal source amplitude and 4/a times the normalized Fbar/t integrand. `ordinary_eq_affine_weight_of_le_three` and `ordinary_affine_le_three_integral` handle the complete s<=3 strip, including the positive-width max-two clamp, by the previously verified rational logarithm primitive. `ordinary_affine_chord_integral_le` integrates the actual decreasing affine query's convex endpoint chord exactly: (4/a)*(fLo*((u-l)-l*log(u/l)) + fHi*(u*log(u/l)-(u-l)))/(u-l). This is the author's upper_piece moment formula after the affine change of variables. No endpoint bounds are fabricated.
- Verified pinned P1 target closure 134 existing source-matching objects reused (no rebuilt old dependencies); strict new module build 9.039s, independent leanchecker 7.598s, total task job_1530997c06ac43d3a69b30cc928109f6 23.129s, peak RSS 6760828928 bytes. Three principal exported theorems audited, each only propext, Classical.choice, Quot.sound. Remote blob dd845a45dd76ecc75e4657419f290f053eb0b411 equals compiled source. New source recovered by replaying the recorded edits and verifying the exact Git blob while the P1 queue was occupied.
- Manuscript author source `verification/data/certify_sharp_184_baseline.py` at a988cba584d803ae2856a0de50efb582f4f3dd6a uses the convex normalized upper-factor chord, exact low-strip logarithm, and subtraction of H248 floor integrals. A floating-point diagnostic on the actual original affine regions and table cells gives H248 U3 approximately 20.3124223519568 and U4 approximately 14.0586829058109, leaving about 1.413e-7 and 1.045e-7 respectively below their saved endpoints. This diagnostic uses numerical quadrature, not a certified rational endpoint comparison. The combined slack is only about 2.46e-7, so coarse upper bounds cannot substitute for the original certificate.
- Remaining numeric obligations: actual endpoint bounds for the nonconstant ordinary upper strip (original Q80 or sharper analytic rational enclosure), full H248 floor integral lower sum, and exact rational aggregate comparison to savedU3+savedU4. The U3 entire ideal-tail ordinary part is covered by the new exact low-strip formula; its finite instantiation and corrected numeric endpoint are not yet compiled. P1 was occupied by a separate task; P2 did not have the needed H430 dependency objects. No full repo CI, no changes to A/B/dev. h34 and hLower remain open; in particular historical W1/W2 count license, finite-tail reserve, and actual same-rho signed PP have not been supplied.


## H248: actual U3 ideal-tail numerical certificate

- `4118d5980586f5199097a77cc176733687415ccc`: `Part5OriginalU34H248TailCertificate.lean` proves `U3H248_tail_integral_le` for the literal corrected H248 tail on [57/224,1/3). This entire tail has clamped root argument <=3, hence exact ordinary amplitude one. Partition into the original 48 open table cells (including the first partial cell) and [833/2500,1/3) positive-width clamp. Each original H248 integer is checked against the stored table; the clamp uses the minimum of the two adjacent cells, not an open-cell proxy. The actual affine weight is integrated exactly and the resulting log is bounded by the existing five-term rational series with directed remainder. Each cell cost is rounded up on denominator 10^12; all 49 comparisons and the balanced adjacent-interval sum are kernel checked. The aggregate rational bound is 5145769551508/10^12; exported upper bound 514576956/10^8. No floating-point premise, no ordinary-only substitution. Strict compile 46.167s, leanchecker 13.310s, final task job_133cc527ad0e488a83dcb02a450c7c4e 64.940s total, peak RSS 7325474816 bytes. Source blob 02919492a3a68da95108b568879d07eff7c77f11.
- `99a93a74dbb0824593055b5e3bab600ab60946a3`: same module consumes the certified tail directly in the literal `U3H248Coefficient` via `U3H248_integral_le_main_add_certifiedTail`. Exact indicator domain split, no new analytic hypothesis. Strict compile 47.910s, independent leanchecker 13.496s, final task job_fde95b4d739f4ba78398520c7e6ad0c7 67.024s total, peak RSS 7328468992 bytes; both exports audited only propext, Classical.choice, Quot.sound. Compiled final blob 01a3a36ce60366cb6a5f6eadc744015f3ee51a2a matches remote. Reused previous P1 cache, 143-module tail dependency inventory (139 reused, 4 existing modules rebuilt), plus original ordinary chord module; no full-repository CI.
- Remaining H248 baseline cost: original U3 main [a,57/224) and U4 main [a,59/250). Sufficient combined main bound is savedU3+savedU4-514576956/10^8 (approximately 29.22533594353477); individual U3 main allowance about 15.16665293325403 and U4 allowance about 14.05868301028074. These are exact rational budget calculations, not proofs of the remaining integrals. Need actual nonconstant Fbar endpoint bounds and main H248 correction lower sums; reuse existing source recurrence/chord evidence, not unverified stored query assumptions. Historical W1/W2 count license, finite tail reserve and same-rho signed PP still open. The proved ideal-tail integral does not by itself justify finite counting. h34 and hLower remain unclosed.
- P1 queue contention was respected (no cancellation of other mainline tasks). P2/P3 checked for matching cached objects and not used for duplicative builds. P1 free disk around 2.6 GiB at tail checkpoint. No changes to A/B/dev.


## Actual ordinary upper endpoints on [3,11/2]

- `5ac3086e45da7b3eb3a3b0f552f3d009c9a41bee`: `Part5OriginalU34UpperEndpoint.lean` proves `H_le_HMajor` and `upper_le_ordinaryUpperEndpoint`. The actual normalized Suzuki Fbar(q) is bounded by an explicitly computable rational expression for every rational q in [3,11/2]. The base log(t-2)/(t-1) is bounded by centered Taylor/geometry polynomial majorants at t=17/4 (55 log terms and 38 geometric terms, with 1e-12 directed slack in each factor). For t>5 the genuine L delayed recurrence adds the positive correction: H(3+x)-1 bounded on [0,1/2], integrated with 1/(3+x) to bound L(4+y)-log(3+y), then with 1/(4+y) for the upper numerator. This retains the actual extra strip, not the invalid extension of the first logarithmic strip beyond 4. Exact polynomial primitives and interval integral comparison prove the enclosure. Rational evaluation equals the real polynomial formula by induction. No Q80/P112 stored endpoints, query validity or assumed curvature errors enter this theorem.
- The existing U7 numerical module exposes its already proved polynomial and log/geometric-tail helpers instead of duplicating them. No U7 exported endpoint theorem statement changed. U7 strict recompilation 44.772s, independent leanchecker 17.822s, both original U7 exports audited, job_5123ed8a469d42539ee6a4b16be40850, blob 40d6078992cf52c138caf58d3402399395144892. New U34 module strict compile 14.496s, leanchecker 8.870s, job_3f1f97be8592474eaf481f06c658201c 29.436s total peak 6857064448 bytes, both principal exports audited. Only standard propext, Classical.choice, Quot.sound; source blob 307343c198fae3624fcdb68314079dd310a84b50. Both remote blobs match the accepted files. Reused existing pinned P1 cache; not a full repository CI rebuild.
- Exact Python rational diagnostics give candidate rounded upper endpoints (denominator 10^12): q=4: 286805169241; q=5: 281218326700; q=4583/834 (actual maximum): 280855823546; q=11/2: 280854144817. These are not accepted Lean numeral bounds unless separately checked. Actual numerical probe job_470bcffae2c8454389464874d69a789d (120s, 18432 MiB) status timed_out, runtime 120.20024466514587s, peak 8533348352 bytes. The original certificate uses 2048 subdivisions per upper_piece (sharp-248-baseline-128.json). Recomputing all exact polynomial convolutions inside every endpoint check is inefficient. Next minimize proof cost by certifying shared polynomial coefficients once, or integrate the polynomial upper majorant against the positive affine weight directly, retaining exact rational comparisons. The real endpoint enclosure is complete; the rounded endpoint data and main integrated bound are not certified in this round. H248 table main correction, actual W1/W2 history, finite tail reserve, same-rho signed PP and h34/hLower remain open.


## Exact shared integer upper endpoint cache and complete H248 main corrections

- `5528c134bbe90c2a3c073ce1c1c32241272151ea`: expose previously proved ordinary polynomial definitions without altering their statements; `Part5OriginalU34UpperEndpointCache.lean` proves exact decoding of integer convolution and homogeneous integer Horner evaluation, checks the actual coefficient lists once with directed rational arithmetic, and proves `ordinaryUpperEndpoint_eq_fast` and `upper_le_fastOrdinaryUpperEndpoint`. The actual base and delayed antiderivative lists have 94 and 110 coefficients. There is no extra rounding of coefficients. Cache strict compilation 94.042s, independent leanchecker 78.732s, task job_677ffec099e3480ab507d3e53f0b65b4 178.170s, peak RSS 7351070720 bytes; cache object about 64 MiB. `Part5OriginalU34UpperEndpointNumerals.lean` proves the four actual upper-factor bounds at q=4,5,4583/834,11/2 respectively 286805169241,281218326700,280855823546,280854144817 divided by 10^12. Whole four-point strict build 12.529s and replay 11.431s (job_facf698c2b1c47ebb89acb900c5d77ce, total 30.063s, peak RSS 6891425792 bytes), compared to previous single-point timeout at 120s. This is a four-point demonstration, not a check of every original mesh point. Verified blobs 022da9fbba4dacd969b7627efebde19b2ba429a6, 348af9a3b142a7adb937f9b661e700a6d29603e8, 35b4cd9b66d2e2ce9a1f1faa78148717b26ce2ef.
- `08d5afe3696ce75fc940dbbe148a1d74a9ff0862`: `Part5OriginalU34H248MainCorrection.lean` proves the literal H248 main correction lower integrals, U3 >=91397215407/10^13 and U4 >=28981686185/10^13. Actual zero extension above s=5 is proved. Exactly 100 distinct affine subintervals, including 71 shared U4 cells and 29 additional U3 cells, checked with original table integers and directed five-term log bounds rounded downward at denominator 10^13. No counting hypothesis. Initial generated coefficient cast failure corrected, final task job_bda7d633b45843aea7d52f4f5234ecbf strict build 96.850s, leanchecker 21.618s, total 123.997s, peak RSS 7881437184 bytes, blob e0b8cae7be72536de1cd504fbc1e3274a8800e04. Object about 51 MiB.
- `30af7c4d7e4d77be09c4ffda1a132599c2b6c84b`: `Part5OriginalU34H248OrdinaryBudget.lean` directly consumes both actual correction bounds and the previously certified ideal tail in `U34H248_saved_of_ordinaryMain`. The exact remaining ordinary main targets are savedU3-514576956/10^8+91397215407/10^13 and savedU4+28981686185/10^13, about 15.175792654794735 and 14.061581178899236. These budgets are not yet proved upper bounds on the ordinary integrals. Strict compile 6.706s, leanchecker 6.998s, total job_b76cd4ad060b424e8521b1143cc9267a 19.240s, peak RSS 6772854784 bytes; blob 07840551750c3623942e32229435470090d4f0a0.
- All audited exports depend only on propext, Classical.choice, Quot.sound. Remote source blobs match compiled sources. P1 targeted builds; shared P1 queue contention was respected. P2 source retrieval probe failed with a terminated session, no effect on P1 proofs. Last P1 free disk about 2.5 GiB. No full-repository CI or changes to A/B/dev. Next use the verified polynomial upper bound with analytic integration or a sufficiently precise certified finite sum for the two remaining ordinary main integrals. The H248 baseline still requires those inequalities; W1/W2 actual selected historical licensing, finite tail reserve and same-rho signed PP remain, so h34 and hLower are not closed.


## Complete literal H248 baseline U3/U4 integral inequalities

- `f320d766d9a800afb2a97a8ad17a142f1c7b2171`: expose the verified shared coefficient lists and their equalities in `Part5OriginalU34UpperEndpointCache` (no numerical or analytic statement changed). Recompiled strictly (99.212s) and independently replayed (75.282s); blob 05d756e8edd7bfbd4c43ce43343ae3d3c3f5eb15. New `Part5OriginalU34H248MainDirect.lean` proves exact synthetic polynomial division and both signed linear-denominator integral bounds. The log direction is selected by the sign of the exact synthetic remainder, not by a presumed positive coefficient. Strict build 7.763s, replay 6.474s, blob e39e8edcaac76246c3db1eebb8a53f99065d7e30. `Part5OriginalU34H248MainMajorant.lean` proves the actual ordinary integral substitution s=(alpha+beta*t)/a, with positive partial-fraction weight (4/alpha)*(1/s+1/(alpha/a-s)); then integrates the literal HMajor polynomial, retaining the outer delayed correction on s>5. Strict build 7.768s, replay 6.496s; audited exports weightedCost_sound, mainOrdinary_affine_integral_eq, majorCost_sound only propext, Classical.choice, Quot.sound. Blob 7d03e1ef7fdba5c41b50aa890fb118b4157ae656.
- `085eb488ae083465afa0578fb61e05f16a3a6ec7`: `Part5OriginalU34H248MainCertificate.lean` checks all three actual affine interval costs using the exact rational synthetic primitives and 40-term directed log enclosures, including the entire s>5 correction. A=[417/5000,25/128] <=11470507561981/10^12, C=[25/128,59/250] <=2591073512473/10^12, E=[59/250,57/224] <=1114211447587/10^12. The shared prefix A+C is checked once. U3_mainOrdinary_le <=15175792522041/10^12; U4_mainOrdinary_le <=14061581074454/10^12. Both meet the exact original budgets. The new unconditional theorem `U34H248_original_saved` proves the conjunction of both actual H248 baseline integral inequalities at savedU3 and savedU4; it consumes the verified H248 table corrections and ideal tail from prior rounds. No endpoint, mesh or numerical hypothesis remains. Strict build 159.762s, independent leanchecker 102.730s, total task job_4e3efe333148416f9c33401727973e96 268.135s, peak RSS 8583278592 bytes. All three exports audited only propext, Classical.choice, Quot.sound; source blob 35e8942248bfcd02e44107bfa6f3a0b5724bea68 matches remote. Object about 135 MiB.
- Verification used P1 isolated target cache and pinned toolchain, 3600s/18432 MiB limits. The original 2048 mesh is not reimplemented because the analytic weighted polynomial bound is strictly sufficient. No native proof or additional axiom, no full repository CI. Last free disk about 2.3 GiB. H430 saving theorem and its ledger bridge were previously kernel/CI accepted at identical imported sources, but the H430 ledger and typed source bridge objects are absent in the current P1 target cache. No repeated rebuild of the previously accepted 52-module chain performed in this round. Mathematically the already-proved strict table saving and the new H248 baseline yield I3_430 + I4_430 + 4*(table248to312+table312to430) < savedU3+savedU4. The combined Lean consumer is not independently compiled in this round. The actual W1/W2 historical count license, finite-tail reserve, same-rho signed PP and the final count consumer remain required; neither h34 nor hLower is closed. No changes to A/B/dev.


## F075 / F043 handoff: original grouped starts, rounded beta and physical level

- Calibrated to the frozen `short/docs/FORMULA_LOCK_1106.md`: C owns F052–F102, with shared actual F043 distribution from B and real A density/gain suppliers. The eight P5.6 groups remain independent consumers. The final F102 margin is not spent on unlicensed approximations.
- `a217fd9182e2c7cebdc33c52c1dec49489951c53`: `P5OriginalStartsRoundedBetaReserve.lean` bounds the actual rounded absolute reciprocal-totient mass by the full rough Euler product, then pays its beta attachment loss uniformly up to any fixed D^r. No replacement by the raw retained support. Strict build 8.383s and leanchecker 7.045s; all four exports audited. The final unrelated git-version probe failed because the cache root is not a Git checkout; the proof stages and source hash succeeded. Blob 32b0e12883c855bcc27c0b94b8dc10603cc14898 matched remote.
- `2ecadc3e4c3c74a50c86222c71c310e250577b0b`: actual grouped count consumes the paid-beta density for both starts, one common epsilon, cap and threshold. Strict build 7.434s, leanchecker 7.356s, task job_87de9578cece427b9715df7a26ec0727 exit 0. Signed sharp PP and literal ALL/ANY rounding loss remain.
- `d8a062a1c5bd0e979f4756d74be93873307f4a3e`: strengthen the existing grouped count so epsilon can be chosen below ANY prescribed positive ceiling; the previous theorem is preserved as a direct corollary.
- `782e866c668f6aaf4cd8cd29cac0b8d5fcbd3268`: `P5OriginalStartsRoundedSupport.lean` reuses the actual canonical retained trace and existing accepted-run bound. Every actual compact raw retained modulus is at most N^(153/256); every active rounded coefficient has an actual raw witness in the SAME cell (including negative ANY). A positive presieve exponent alpha bounds the witness rank by topCap/alpha. The same full rho, including the active small Rosser factor, therefore has q < N^(topCap+topCap*tau/alpha+beta). With alpha=ordinaryNu*epsilon^2, beta=ordinaryNu*epsilon, epsilon<1/10000, 0<tau<=alpha/10000, q<N^(299/500). The new terminal declaration `exists_original_starts_count_and_level` consumes the strengthened grouped count with the two actual compact-plan policies and a common epsilon and mesh, giving the count and both active modulus bounds simultaneously.
- Verification: pinned P1 Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1; existing accepted-run module separately strictly compiled and replayed (6.794s/7.514s). Final task job_55b7b26748ab432fb3855b1d3de795ca: strict new support build 8.058s, independent replay of common-count 7.693s and support 7.149s, 28.497s total, exit 0, peak RSS 6839513088 bytes. All eight audited public exports depend only on propext, Classical.choice, Quot.sound. Remote blobs 1c0f43f97bf97c906b0235c05ebc7799a81dbda8 and 31b3061e0f7dd82e045b9cc5cf31ee4898acec8c match compiled files. Targeted cached verification, not a full source-matching transitive rebuild or repo CI.
- Remaining hstarts: actual certified selected branch rows / same policy sharp signed raw density and restoration integral; fixed-mesh gate-strip rounding loss at the singular-series scale, with parameters chosen before N; genuine selected-factorization/PP license for this same rounded rho and its signed sharp error. A bound on q by itself is NOT the coefficient theorem. No assumption that arbitrary branch tables are the original optimal bank and no claim hstarts, F075 in full, F043, F101, P5.6 or hLower is closed. No changes to A/B/dev.


## F075: actual compact-start ALL/ANY rounding-density loss paid

- `fbdde3b22794d5c49b815bffd8610fc78217b11a`: `P5OriginalStartsRoundingWalls.lean` proves the actual rounded coefficient can differ from its raw coefficient only in a mixed fibre of the complete squarefree rough-product divisor carrier. Every such divisor has a same-label witness with opposite original retention status; its absolute coefficient loss is at most one.
- For a fixed compact plan and fixed seed, enumerate the genuine finite coarse-coordinate endpoints and all possible frozen caps (including inheritance). Away from their coordinate/cube affine walls, the complete chronological trace, including each earlier accepted test and subsequent frozen decision, has identical acceptance at any same-label witness. The initial square is automatic by the original cutoff margin. No generic gate-strip smallness assumption is used.
- An actual retained witness bounds the rank of every changed divisor by ceil(topCap/alpha), where alpha is the positive presieve exponent. Reindex each rank of changed divisors injectively by its actual canonical prime tuple; the reciprocal-totient weight is exactly the prime reciprocal product. Consume the existing `AffinePrimeWallReserve.exists_actualPrimeAffineWallStrip_mass_lt` at all finitely many ranks, choose a common fine mesh BEFORE N, and obtain `exists_compact_roundingLoss_lt` uniformly in N and enumeration cap. The threshold depends on the fixed compact policy and presieve; there is no invalid uniform claim over changing coarse policies.
- `exists_compact_roundingLoss_paid` multiplies this loss by the literal small Euler product and pays it by delta*singularSeries(N)/log N using the existing normalization estimate. `exists_original_starts_count_and_level_paid_rounding` consumes the previous actual grouped-count-and-level theorem: choose one epsilon, both fixed compact plans, then one sufficiently fine tau (below any requested positive ceiling), then a common N threshold. The exact raw full-policy density replaces rawRoundedMain; both beta and box losses cost a combined arbitrary 8*delta*singularSeries(N)/log N inside the grouped main term. The actual two signed sharp errors and both strict active physical modulus bounds q<N^(299/500) are unchanged.
- Verification: P1 pinned Lean 4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1; strict compile 11.985s, independent leanchecker 8.748s, final job_fdbe86f5d31e4b1abeb94d57002640d9 exit 0, total 26.603s, peak RSS 6908772352 bytes. Four public exports audited; only propext, Classical.choice, Quot.sound. Source blob 3da05ac18717bd98461f025212e23e40b36a5149 matches remote. Earlier elaboration attempts corrected, not counted as passes. Existing dependency cache reused; no full repository rebuild or independent complete transitive source audit.
- Remaining hstarts: instantiate the original selected branch bank, prove its literal signed raw start density and restoration integrals at the saved coefficients, and connect the genuine selected-factorization/PP license for the SAME rounded physical rho. The new theorem is uniform over fixed compact tables but does not certify an arbitrary table as the optimal manuscript bank. No full F075, F043, F101, hstarts, P5.6 or hLower mathematical closure claimed. No changes to A/B/dev. Next prioritize the actual raw density and original branch/restoration supplier, and reuse B's eventual signed PP rather than build a new distribution theory.


## F075: exact old-fourth-exit restoration on the literal lower-start density

- Source commit `bb00d1995bfd9bbae1cd23a276297804a387b6bf`, module `ImbalancedChen/P5OriginalStartsOwnCubeRestore.lean`. The original post-admission cap-update policy excludes the selected old-fourth-exit slab irrespective of subsequent cap enlargement. `old_fourth_exit_not_retained` proves this mismatch; `original_restore_box_cube` verifies the original rational box's gate and residual range, conditional on the stated third-envelope upper bound (not a certificate of that bound).
- `restoredStartRetain` changes only selected old fourth exits and uses their frozen actual fourth ancestor with the ordinary lower residual continuation. `restoredStart_policy_eq` identifies this with the common rank-three splice. `rawFullStart_restoration_eq` proves the exact finite reciprocal-totient density difference: the old selected-exit term is zero and the restored term is the actual prime reciprocal product times the gated ordinary residual lower density. Unselected contributions, including old fifth gains, cancel. Inherited-prefix admissibility at the restored level remains an explicit premise; arbitrary picked masks are not licensed by this identity.
- Verification: strict Lean compilation 8.343 s; independent leanchecker replay 8.265 s; task `job_773d2a34f3f348c6a9249870c3c9a894`, exit 0, total 22.237 s. Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. All four theorem axiom audits report only propext, Classical.choice, Quot.sound. Compiled source blob `82d6c28fcbb162dc72e04f5b0aefa911f4d43a94` matches remote. Cached dependencies reused; no full repository CI or complete transitive source audit.
- Remaining: instantiate the real restored-box bank and verify inherited cap, full/selected-square gates and exact mask; turn the actual residual sum into the certified restoration integral; propagate the corrected policy through the F075 wall/rounding and physical-level proofs (existing compact-plan-specific rounding applies only to the old policy); connect the same-rho signed F043 permission from B. This does not close hstarts, P5.6, F101 or hLower. No A/B/dev changes.


## F072/F073: literal slanted restoration gates, actual prime-tuple reindexing, and source integral

- Frozen source: release/20261106-aixiv@b09e5791235ea2249ebc100db9d728251b276efa, sieve-appendix.tex labels sv:restore-gates and sv:restoration-density. The m800 certificate has 98668 boxes and 789344 layers; this round does NOT claim that these rows have been replayed in Lean.
- `286d9f22346efe30c1cebd09369480fb70a9c73e`: `P5OriginalStartsSlantedRestore.lean` proves all pointwise F072 implications of the literal endpoint/slab checks, including the three lower tent planes and full/selected squares. Derives cap <=153/256 from the first and third tent planes, not as a new assumption. Uses the old envelope bound C3<=U3 and exact clipped margins. Proves residual 2<s<2+84375/90452<3. `restore_history_admissible` derives the complete actual lower Rosser admission from the two original cube inequalities via `cube_test_integer_iff` and `ordinaryRosserPrefixAdmissible_lower_four_iff`. `restore_parent_valid` proves real rank-three parent membership from the buffered square and second cube, with odd tests bypassed. Strict compilation 9.416s, independent leanchecker 7.792s, task job_f4568cd09e2b430aabedcca5407ed803 exit 0 total 22.788s; three exports audited. Blob 8924d7b167874d3026b4d688e542bb5dcb03613b matches remote.
- `2cf0bcd29c52a685387fc662cd52bbd7b24b511f`, strengthened at `87dec74d0890e11ef5a582a169200c2b09f963f2`: `P5OriginalStartsSlantedIntegral.lean` uses the literal rawFullStart restoration identity, actual rank-three frontier history/tuple reindexing, and the already verified affine prime-box residual limit. `rawFullStart_restored_slab_eq` proves exact equality of normalized same-policy restored-minus-old raw density and the actual four-prime residual sum on a fixed legal region. No caller-supplied parent-frontier matching or residual convergence assumption. `tendsto_rawFullStart_restored_slab` derives the genuine fixed-slab limit under the actual inherited third-cap bound eventually and the listed source geometry. `slanted_integral_source_formula` identifies the limiting integral with the literal 4*log(s-1)/[s*t1*t2*t3*t4^2] integral over the affine slab, cancelling the Euler and Rosser amplitudes without a factorial or fictitious old residual. Final strict compilation 8.123s, independent leanchecker 7.695s, task job_a0f8ce2fc4d94f69addc20c6b7ff6cbd exit 0 total 21.239s peak RSS 6856880128 bytes. Three exports audited; blob 28c326c902ce606d05ea0feb10226dbf2b70bc76 matches remote update. Earlier failed elaborations not counted as passes.
- All six audited theorems depend only on propext, Classical.choice, Quot.sound; pinned Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Targeted cached build/replay only, no full repository CI or complete transitive source audit. No changes to A/B/dev.
- Locked formula closure count this round: 0 whole-formula closures. F072/F073 fixed-region analytic mechanism proved, but the actual bank, its inherited C3 envelope bound for the original third policy, common positive history buffer, finite disjoint complete selected-mask assembly, and certified 98668-box/789344-layer numeric floor still require instantiation/verification. F075 needs corrected same-policy rounding/physical levels; F043 is a shared B supplier. Do not mark hstarts/P5.6/F101/hLower closed. Next focus on actual bank and C3 bound, rather than duplicate residual/prime-box theory.


## F072/F073: regenerate the original m800 restoration archive, exact U3 envelope and common history slack

- Source locked at manuscript b09e5791235ea2249ebc100db9d728251b276efa, sieve-appendix.tex sv:lower-endpoint / sv:restore-gates / sv:restoration-density / sv:slab-volume and proof-library/source/lower-fourth-restoration-slanted-20261009.tex. The middle lower tent plane (32-34b)/39 is everywhere above the minimum of the other two. Split at b=25/128: for b below the peak the gap from the left line is (25-107b)/78 >=175/3328, and for b above the peak the gap from the right line is increasing from the same positive value. Hence the exact interval maximum on [L,U] is min(153/256,(1+U)/2,57/64-3L/2). Taking the maximum of nu, these upper values for the seven nonempty first-three masks, and Lambda-3*l3/8 dominates every licensed ideal third endpoint. A finite third cap is either nu-rho or a whole-box branch infimum minus a positive buffer, so it is bounded by the same U3 on the actual point, even if the old policy's coarse cells do not align with the restoration mesh. Arbitrary scalar BranchTable values are not covered.
- `62199c6bdff8803d9c158c2986870f2ecaacc4ec`: docs/dev/replay_f072_f073.py independently reconstructs the complete selected m800 region from the rational source definitions (not from the archived witness gzip). Local Python exact integer replay twice, 20.956s and 20.499s; final script checks all 16 reflected-corner coefficients and the two exact CDF checkpoints, scans 1,832,585 history-legal boxes, retains 98,668 selected restoration boxes and computes 789,344 layers. The selected floor sum is exactly 5900940623085383187303/2^80; the 41,764 eligible old whole boxes sum to 2766233353657160051203/2^80. Both match the manuscript's saved author totals; each reconstructed slab sum dominates its own old whole-box alternative (old_preferred=0). This is a new exact-arithmetic replay, not a formal proof of the source volume identity or a Lean evaluation. Tie-mask identity against the original gzip has not been checked. Script remote blob d814b901052e2911419477183892f1c291ea0e2a matches local, SHA256 5b7486664973c279fcd3cb3401d80421bb989fedfa10a224d3731444c8556adf. Result JSON committed at `da5f34a4ba6d4b1ebfb17a5a8b788ec0f392b29d`.
- At D=13977600 the minimum second-cube history margin is 11232/D=9/11200, min full-square slack 768767/D, min selected-square and parent slack 8735/D. Choose one common root buffer rho=1/2500 (<9/11200), and a fixed positive cutoff epsilon<=1/25 (all restoration coordinates >=36/800). The exact reconstructed residual interval is [2725633/1362816,1284191/515424], inside (2,3). These checked margins fix legal choices before N; no adaptive target-dependent policy.
- `1178a6c372f1480df3f25ded1a1715c18451533e`: docs/dev/candidates/P5OriginalRestoreThirdEnvelope.lean is staged SOURCE_ONLY, outside the imported Lean modules. It attempts to discharge the old third-cap bound on the actual boxed tent selector by reusing select_some_source, sideCheck_sound, buffered_infimum_below_affine, compact_step_three_cap, inBox_of_exponentCodes and exponentCode_membership, with the true rank-three logarithmic word. The W upper-plane bound is also explicit, but the existing whole-box selector excludes W and is not yet the complete original bank. Candidate source blob 98ab02fcefee0429399c6d1e346dfb4967fc791e; no forbidden placeholder tokens in text scan; NO compiler or axiom evidence. The source-only selector's own dependencies still need validation.
- Compiler blocker: P1/P2/P3 MCP sessions terminated; backup Cloud Compile returned 429 for system/compiler info; local environment has no Lean/lake. No repeated rebuild or CI dispatch. Zero new whole-formula closures; F072/F073 actual certificate proof and actual bank still need Lean verification, including the separate W supplier and finite union on one restored policy. Then F075 must be paid for the corrected physical coefficient, and F043 same-rho PP is a shared B supplier. Do not spend F102 slack on unchecked approximations. No A/B/dev or dashboard state changes.


## F072/F073: verified actual boxed third-cap envelope and restored integral consumer

- P1 32GB environment recovered; Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Existing source dependencies P2OriginalLowerWholeBoxBranchSelect and P2OriginalLowerCompactTraceBinding strictly compiled (5.816s, 4.954s) and independently replayed (6.808s, 5.456s). The former local copy differs in blob from the remote source (2470c305d358ac3d0b6161bf2646e6137880c586 versus 28a52ff01e4f5a44f375717b96f868cbe2dbb51f); fetched text was written with trimmed final whitespace, so exact remote byte matching is not claimed for this dependency. The latter blob matches 6bd3401b512fc392b4d99519c24789509772c10e. No full transitive source audit.
- `97da202d1ca7252684aab678ff4ffcf138df78ef`: P5OriginalRestoreThirdEnvelope.lean promotes the former source-only candidate after correcting rational casts, finite-mask sum and rank coercion. Proves lowerTent_eq_two, tent_le_upper, third_tent_le_boxUpper, third_W_le_boxUpper, boxed_cap3_le, actual_boxed_third_trace_le. The actual checked rank-three cap of the existing boxed tent selector is bounded by the literal source box envelope U3, including inherited and rejected row cases, using the actual chronological prime coordinates. No arbitrary BranchTable is certified. The W plane bound does not prove its separate factorization permission. All six exports audited: only propext, Classical.choice, Quot.sound. Strict compile 7.372s, independent replay 5.734s in task job_088daa12a7a249b097f6600d63505bd9 exit 0, total 29.678s. Comment-only update strictly recompiled in job_5f1215323db34b10a06be07f1f5de0bf (6.800s; next module failed elaboration in that job). Final source blob 36014198ef7b4084d3dfe774409471c9979ccf1d matches remote.
- `507db13c98c70da869bedd812e27ab91609b0e99`: P5OriginalRestoreBoxedIntegral.lean theorem tendsto_boxed_restored_slab consumes the real boxed third trace and already proved actual slab limit, replacing the former target-dependent third-cap premise with the fixed source box inequalities. Limit is the literal F073 first-interval integral. Fixed legal affine slab and its geometric history, residual range and envelope checks remain premises; no claim of complete original bank or all-region assembly. Final job job_50e1751fac3e437cbabb4137b64ef622 exit 0; strict compile 5.649s, independent replay 5.959s, total 16.357s, peak RSS 6833180672 bytes; only propext, Classical.choice, Quot.sound. Remote source blob 991da243937e128a9cb25edfd29f8518fce543a6 matches compiled. No new forbidden proof shortcuts.
- New whole locked formula closures this round: 0. F070 algebraic simplification is verified, but not a new whole formula closure. F072/F073 actual tentative-policy envelope and fixed-slab analytic consumer verified. Remaining: instantiate the complete original lower bank including W license, prove disjoint complete m800 selected-region union with same old policy, kernel-check the numerical floors (previous exact integer replay is not Lean evidence), then corrected physical coefficient F075 and same-rho F043. A/B/dev unchanged; targeted cache build only, not full CI.


## F073: one restored physical raw policy on the finite m800 union

- Frozen source: manuscript b09e5791235ea2249ebc100db9d728251b276efa, proof-library/source/lower-fourth-restoration-slanted-20261009.tex, disjoint clipped slabs, fixed caps, and replacement rather than addition of the older whole-box component.
- `8c239d6829c05d80cdd0544b50d2e8eb23c1c06d`: extends P5OriginalStartsOwnCubeRestore.lean in place (no old theorem removed or changed). `restoreFamilyPick` selects the finite union and `restoreFamilyLevel` returns the unique active region's level. `rawFullStart_restoration_finset` proves exact equality of one joint restored-minus-old raw density with the finite sum of individually restored-minus-the-SAME-old densities, assuming disjoint rank-four picks only. Uses firstExitRetainedPolynomial_ownCubeSplice_root_sub_eq, restored_continuation_polynomial and firstExitRetainedPolynomial_frozenParityRosser_eq, so all previously retained fourth/fifth descendants cancel and no inherited ordinary-density or asymptotic hypothesis is needed for this finite identity. Strict compilation 7.245s and independent replay 6.399s, job_32c426266bf84b99ad39876cbe780843 exit 0 total 18.199s, peak RSS 6840410112 bytes; source blob c1ee985cd7e3c2e06ec8d7e9841795027a2176a5 matches remote. Axiom audit only propext, Classical.choice, Quot.sound.
- `961c3b69689212125148844cfcaf74322e44abb2`: P5OriginalRestoreM800Union.lean. Uses existing primeIcoBoxGateForms / primeIcoBoxGateBounds / mem_primeIcoBoxStrictGateRegion, with the literal n=800 grid and D=13977600. The five exported theorems prove nonzero affine forms, exact strict clipped-box membership, pairwise disjointness automatically for distinct integer grid indices, all required single-region analytic geometry from the finite row endpoint checks (common cutoff r=1/25 and 0<=rho<=1/2500), and tendsto_m800_restored_union. The final theorem applies tendsto_boxed_restored_slab to each checked row then the verified finite additivity and tendsto_finsetSum; the normalized actual joint restored-minus-old raw density converges to the SUM of the literal F073 first-interval integrals, without separate disjointness/limit assumptions. Every chosen box uses one cap on its entire clipped region. The internal eight layers are only numerical integration subdivisions. They have not yet been integrated in Lean. Strict compilation 7.837s, independent leanchecker replay 5.701s, job_786d15570455493bbee7e3d7144e0dd9 exit 0 total 18.286s peak RSS 6850519040 bytes. Five exports' axiom audits only propext, Classical.choice, Quot.sound. Compiled source blob bc4b301a4f6f84418417d0867089d1004f55e734 matches remote. The three affected existing consumers (P5OriginalStartsSlantedRestore, P5OriginalStartsSlantedIntegral, P5OriginalRestoreBoxedIntegral) strictly rebuilt in job_87d098250f31426cb09b91cfcac77a5f, 8.666s/6.309s/5.655s; that initial job failed at new module syntax, corrected later. Pinned Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Targeted cached builds/replay, not complete transitive source audit or full CI.
- New whole locked formula closures: 0. Finite actual union analytic mechanism now verified; hrows remains the literal finite source checks and J/c/I/a0/a1 are not yet instantiated with the complete reconstructed archive. The earlier Python exact replay (98668 boxes, 789344 layers, numerator 5900940623085383187303 over 2^80) is not a Lean proof of those checks or the layer volume/floor bound. Next kernel-certify actual selected rows and slab volume/integrand lower bounds, including null coordinate/internal walls, and complete original W branch license / density. Then F075 corrected physical rounding, level and signed F043 same-rho PP. No A/B/dev/dashboard changes.


## F072/F073: exact rational source-bank instantiation, no free hrows

- `02d29bf54e67e7bdd653368b0f62a2ba14bbef75`: ImbalancedChen/P5OriginalRestoreSourceBank.lean fixes the source grid ceil(800*r0)=36, floor(800*h)=121, strict descending integer indices, unbuffered second-cube history, all eight masks containing slot four, the exact three-plane cap infimum minus 1/13977600, the exact rational U3 (cast identity with the verified real m800U3), full and selected square checks, the maximum eligible cap with smallest original mask code for ties, and the clipped interval. sourceGrid_mem_iff proves the exact grid, masks_source_exact proves the finite mask enumeration by kernel decide, winningCode_mem/max prove the actual maximum, sourceBank_row discharges every real endpoint check for each selected row by construction. sourceBank_common_history proves a single positive common root buffer <=1/2500 exists for the whole finite source library, without trusting the previously replayed minimum history margin. tendsto_sourceBank_restore instantiates tendsto_m800_restored_union with this fixed sourceBank; no free J/I/c/a0/a1 or hrows remains. The old compact tent policy is still parameterized; the complete original old policy and W factorization license remain outside this result.
- Final task job_311b0c49976b4856a4c9dc36b1317e22 exit 0, strict lean -j1 -M10000 -DwarningAsError=true compilation 6.539s, independent leanchecker 6.324s, total 17.719s, peak RSS 6857068544 bytes; Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Seven listed exports audited: masks_source_exact, winningCode_max, sourceGrid_mem_iff, qU3_cast, sourceBank_row, sourceBank_common_history, tendsto_sourceBank_restore, only propext, Classical.choice, Quot.sound. Final source blob 9498139b5d7f2d68fc5c6345e690f37f37649c42 matches remote. Earlier attempt increasing recursion depth caused expensive definitional unfolding and was canceled (own task only); final solution uses irreducible concrete enumerations and a private variable-range grid membership proof, plus explicit rational coercions. No full CI/transitive source audit.
- New whole locked formula closures: 0. This is an actual formula-generated restoration family with proved per-row geometry and same-policy analytic limit, not yet a proof that the Lean generator evaluates to 98668 rows / exact 789344-layer floor sum. No huge finite enumeration was evaluated in Lean, no new claim of original gzip mask-by-mask equality. The independent Python exact replay remains distinct evidence. The outstanding numerical obligation is the source slab-volume identity (weighted widths 1,1,1,3), eight-layer lower integral and directed log floor, and an efficient kernel-verified aggregate for the actual generator; then complete old policy including W, corrected physical F075 and same-rho signed F043. No changes to A/B/dev/dashboard.
