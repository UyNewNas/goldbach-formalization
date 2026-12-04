# 主线 C 的 U5 供应与八组固定精度计数

## 2026-12-04 F086：真实后代层级七窗质量与加权计数传递

- 原地推广 `P5U6ManuscriptFeedbackQuadrature` 的既有求积证明至固定正残余下界 amin，保留旧 `eventually_pair_feedback_mass_ge_of_carrier`、`eventually_singleton_feedback_mass_ge_of_carrier` 类型，复用同原积分、原窗口、原 Theta；旧三前缀 F084 消费者重新编译和回放通过。四轮种子可取原几何给出的 a/5^k，不要求后代仍满足初始 a。真实七窗 `eventually_seed_feedback_mass_ge_of_residual_floor` 保留系数 13/100；原四前缀出口直接复用。
- `eventually_seed_literal_feedback_and_mass` 消费原二十一项比较、精确拆分、同一实际子计数和推广质量证明；`eventually_seed_descendant_feedback_average` 将它们按实际七窗出现标签传到下一代，保持同 Q、真实子积、原新旧素因子下限和全部重数，不将加权缺陷偷换成点态缺陷。原带符号补集及下一代子计数全部保留。仅完成递归加权传递与质量，未证明实际 J0 或 Jk 的后代族解析平均缺陷。
- 严格编译：求积 68c75ec063384a59a0256c48debd5535 exit 0 (41.2 s)，实际七窗 4bafb0d348dd45ee8e65a28d7e1beff7 exit 0 (9.255 s)，真实后代平均 c1faab1c39064bd4857b784284938aee exit 0 (43.752 s)；F084 直接旧消费者在 d541469587b84702a9775ffa1efe9b02 中严格编译 PASS。四模块独立内核回放、六声明传递公理审计 afc81d565c8f4f64afaaa5b78fb4fe0d exit 0 (55.638 s)，仅 propext、Classical.choice、Quot.sound。未执行全仓 CI 或最终根 DAG 审计。
- 实际四个 olean、源码、锁、验收及恢复说明归档于 P3 `/workspace/scratch/f086-recursive-mass-verified-20261204.tar.gz`，SHA256 `a2f6810263bfd48b13790a44166db6129a69fb4e49ef2f39027507b251f5084d`，逐文件校验。依赖前序已验收 overlay 和基础缓存；独立恢复未验证，保留此前对象。
- F086 与 hLower 仍 OPEN。下一必要阻塞：真实后代族原带符号解析余项与同层级平均主项，依赖 A/B 同实际系数、分布许可；完成后方可给出 J0 及四轮实际 J4、H248 许可。新增原冻结公式 0，S1 终端 0，数值格 0。未改原系数/积分/范围。


## 2026-12-04 F086：真实四前缀递归几何许可

- 在原 `P5ZU1011OriginalSameQSeedFeedbackCounts` 模块内，既有三个私有子层比较证明的残余下界改为当前父层下界 aPrev，保留原调用和同 Q；没有重做旧积分/计数证明。`seed_feedback_child_admission` 使用真实七窗成员及原整数 `append_unselected_same_cap`，保持选中旧标签，按降序追加两枚未选中素数，得到同一有理总层级的 full/selected 两套平方条件、真实子积和互素性、aPrev/5 剩余指数下界及子 cutoff(Q/d,11/5) 严格低于新最小素数。严格端点由目标互素性和 Q=N^有理数 排除相等，而非附加人为截点。
- `cell_short_seed_root_admission` 在真实 ordinaryTuples 与原格、策略标签上给出上述递归的初始几何前提：原四素数积、原选择积、两套整数平方、实际 a 下界、严格初始稳定顶限，复用 whole_box_nearcap_margins 和 cell_row_bounds。没有扩大负域或更改参数。下一必要消费者是实际有限递归子族上的平均短种子缺陷及其真实有符号分布供应，而非重复几何。
- 子层严格编译 db084026494b48729fa0192ef9e3c39c exit 0 (34.642 s)；真实根严格编译 7e36dcd719c041c3b875291309895cc3 exit 0 (39.813 s)；最终清理尾随空格后的确切源码严格编译、四声明公理审计、独立内核回放 8178004a50154f8cb8cda1174f002ff8 exit 0 (57.044 s)。仅 propext、Classical.choice、Quot.sound。源码 SHA256 f19607c4a6b9b5ead155561ba78676eca6dfed6f76d1b294842088f7a1aacac5，olean SHA256 5f84bbb46d5cb962196401a1dc5dde31acd01c169671d8f0997bdb8ca1c767c4。
- 实际增量编译资产 `/workspace/scratch/f086-descendant-admission-verified-20261204.tar.gz`，SHA256 `29b893936f2c63a368d783cfc068e3fd1e6d67faab143b940d6d446b97a8ee74`。源码、实际 olean、工具链锁、验收和恢复说明逐项校验；依赖前序已验收 overlay 与基础缓存，Release 认证仍不可用，独立恢复未验证，保留旧对象。
- F086、hLower 仍 OPEN。递归稳定顶限与 full/selected 平方的逐步许可已验收；尚未闭合真实子族的平均缺陷、其真实长模分布以及其他增强族解析许可、四轮实际计数递推与 H248。没有运行全仓 CI 或终端 DAG 验收。新增完整冻结公式 0，S1 终端 0，数值格 0。


## 2026-12-04 F086：真实四前缀一步标量反馈递推

- `seedFeedbackSeedCount` 保留原七窗 occurrence 标签、真实子积与同一总 Q，使用原短种子 cutoff(Q/D,11/5) 的字面粗糙商计数。`cell_feedback_count_le_seed_count` 复用原实际子截点许可及 cleanCount_le_literalCount_of_cutoff_le；`cell_feedback_extracted_mass_ge` 对真实四前缀汇总七窗质量并与联合补集的三组提取质量精确对应。
- `exists_cell_short_seed_feedback_step` 消费已验收的 exists_cell_feedback_remainder_upper、eventually_cell_short_seed_feedback_split、eventually_cell_feedback_mass_ge，证明实际 F086 短格计数的 J_next=20249/1000000+(13/100)*J 一步传递。保留真实七窗子族平均前一轮缺陷假设、A 线同策略物理密度条件、六组带符号长模 AP 和独立 reserve。此非四轮递推的算术许可；不能把数值 J4 证书当作真实子族 J4 估计。没有改变原筛权重或原负域。
- 严格编译 86e9cbdffbd44b76ba6119d1e2cbcf87 exit 0 (41.409 s)；独立内核回放及四出口公理审计 ada49d3678294afaab939c016fe4863d exit 0 (24.817 s)，仅 propext、Classical.choice、Quot.sound。源码 SHA256 9fdf59df9a52128cfe274c718cb45d21c71ecb50534464e816165014f79bfb4d，实际 olean SHA256 6587cf9a5754fd3cf49eb90ee34ba024bd7b6f89bd15928b07a77e7366a0e89f。未执行全仓 CI 或最终根 DAG 审计。
- 编译增量资产 `/workspace/scratch/f086-feedback-step-verified-20261204.tar.gz`，SHA256 `fe26ecdeadc005ab706effc8a7972fef491109e1a031b6c64f9cdcf67f094eb7`。实际 olean、源码、锁、验收与恢复说明逐项校验通过，依赖前序已验收 overlay 与基础缓存。Release 上传认证不可用，独立完整恢复未验证，旧缓存保留。
- F086 与 hLower 仍 OPEN；下一必要阻塞是实际递归子族的稳定顶限/全与选择平方条件及前一轮平均缺陷（含原真实长模余项支付），随后四轮至 J4 和 H248 许可、原 U10/U11 联合上包络消费者。S1 终端新增闭合 0，冻结公式新增闭合 0，新增数值格 0。未扩大证明范围。


## 2026-12-04 F086：原起点、转角、尾项及完整七窗带符号补集预算

- 原 `exists_cell_gammaOne_long` 接入两个清理起点；原 Γ5 独立转角、Γ9–Γ21 十三组完整闭端点域计数经 `eventually_cell_clean_corner_tail_le_native` 接入已有原生计数。原半开颜色字典与闭盒差集、非互素标记例外由原 trimExceptions 和有序标签重数支付 epsilon*Theta_Q；保留单位余因子及原生切换系数。
- `exists_cell_feedback_remainder_upper` 合并原起点、真实负单子与正配对补集、独立转角和完整尾项，在相同四前缀、Q、原 A 线 K0 密度条件下，得到 R_Q <= [5*(1-20249/1000000)+epsilon]*Theta_Q - 全七窗真实提取质量 + 六组带符号长模 AP + reserve*singularNormalization。复用原 manuscriptWSeedOrdinaryCost_le_certified 和 frozenSwitchNonunitMass_cost_le，以及原切换非单位、单位和 compact upper 供应者。未将 A 线密度或长模余项视为已证支付，未改原数值预算；下一必要消费者是 already compiled eventually_cell_short_seed_feedback_substitute 及真实增强递推/H248 许可。
- 严格编译：清理起点及闭盒字典 ea8cdde5c33d44e5b1fdac9622c032b8 exit 0 (30.38 s)；有限比较 58ba6c8d2842473b936d566cae7a670d exit 0 (32.323 s)；转角尾项误差汇总 2d9e19b047584bf79a272e1964d871dc exit 0 (32.89 s)；完整联合出口 c50ef8f56b9f4acabab52544113801fb exit 0 (34.016 s)。独立内核回放及四出口公理审计 5fe86e403a7e4b1894ba8505567de414 exit 0 (22.423 s)，仅 propext、Classical.choice、Quot.sound。源码 SHA256 5fe58e69e84ffebe261732b887d2b6e8c26e9f1d3203cde397fdcecb66061926。未执行全项目 CI 或最终根 DAG 验收。
- 实际 olean、源码、工具链锁、验收与恢复说明归档于 P3 `/workspace/scratch/f086-remainder-assembly-verified-20261204.tar.gz`，SHA256 `e61d299adaa0acb1fe8c88dc8d2c915fe53b430353ef362942b0faddfdcf98f9`。逐文件校验通过；增量包依赖前序已验收 overlay 与基础缓存。Release 上传认证不可用，独立恢复未验证。保留历史缓存。
- F086 全部实际带符号补集联合预算完成局部验收；真实子计数的后续反馈递推、H248 实际许可、跨线真实分布与密度及最终 U10/U11 积分消费者仍 OPEN。S1 终端新增闭合 0，原冻结公式新增闭合 0，数值格新增 0。未扩大证明范围。


## 2026-12-04 F086：负单子补集解析预算接合

- 在原实际四前缀上，`exists_cell_negative_feedback_remainders_upper` 给出三个 Γ2–Γ4 带负号补集上界：-(原三项 singletonBase 之和-epsilon)*Theta_Q - 实际提取单子内窗质量 - 原变截点 common-beta 长模 AP + reserve*singularNormalization。原提取域和实际计数定义保持不变。原固定截点及选中外素数的 16/5 截点具有 [2,4] 物理参数许可，内窗精确等于原互素 primeWindow，未遗漏有限端点。复用原 `primeCoefficient_source_log_uniform`、`exists_singleton_common_beta_log_child_lower`、`singleton_prime_multiplier`、`native_singleton_le_clean_at_cutoffs`、`exists_singleton_trim_theta_budget`、`common_beta_short_marked_singleton_log_saving_on_windows` 和 `prime_prefix_count_le`。短模与中心例外分别用 reserve/2，清理误差用 epsilon 预算。
- 严格编译任务 `700f342bcf614c24851ca5d43d4ba9ad` exit 0 (18.944 s)，独立内核回放及三出口传递公理审计 `846bdc6e66b847b0a6d46116d8f9a92c` exit 0 (22.62 s)，仅 propext、Classical.choice、Quot.sound。源码 SHA256 7eeb967c2a76a1056f989b2b6069146c54d8d39d5d1b23ff7f5e1e78bcf9e75c。未执行全项目 CI；未发现该文件其他直接 import。
- 增量编译资产 `/workspace/scratch/f086-negative-complement-verified-20261204.tar.gz`，SHA256 `1effd1401c0709642ab339eb50f2d92ab3418b5f09d9cd886b48044be12a6e4f`。实际 olean、源码、工具链锁、验收和恢复说明逐项校验，依赖原 F086/F084 overlay 与基础缓存；Release 上传认证不可用，独立恢复未验证，保留此前对象。
- F086 的七窗实际正负补集、子比较均已局部验收。下一必要任务为两个清理起点、Γ5 清理转角和 Γ9–Γ21 原尾项实际计数估计接合，再合并原反馈递推。F086 与 hLower 仍 OPEN；新增完整冻结公式 0、S1 终端闭合 0、新数值格 0，F041/F043 和 A 线真实分布/密度供应仍保持原义务。未扩大证明范围。


## 2026-12-04 F086：正配对补集解析估计接合

- 在原四前缀实际七窗计数上，`exists_cell_retainedPair_remainder_upper` 复用六标记原生上筛、短模支付和原全窗质量界，给出保留普通/移动配对域的上界；通过精确的有限和分解扣除提取质量，而非从全窗计数上界直接扣减估计值。
- `exists_cell_positive_feedback_remainders_upper` 将原严格 Γ5–Γ8 补集计数接到该估计。上界可使用包含原严格端点域的原生窗口，原提取计数完全相同；Γ5 转角项独立保留，目标素因子的中心例外和短模误差分别支付 reserve/2。长模 AP 余项为实际保留互素子集上的原有系数。
- 严格编译 17.752 秒（f962751edb3f419d8e6ea97c96f1be1c）；独立 leanchecker 回放及两个新出口、上一轮短种子替换出口的传递公理审计通过，22.81 秒（294e8914812a4fff90f888b0b97f7696）；仅 propext、Classical.choice、Quot.sound。源码 SHA256 81a8257fe7ab4d449e9caf1f1b1a8b27aeb51739f905c2d5502d445cc5b0e261。
- 增量编译资产 `/workspace/scratch/f086-positive-complement-verified-20261204.tar.gz`，SHA256 `2ae090b0a02d1c9e5e40e9fec088090dca579681ebe640bc41084ccbef27f1e8`；源码、实际 olean、恢复说明、验收证据、依赖锁均已逐项校验。依赖前序已验收 overlay；Release 上传认证不可用，独立恢复未做，保留原缓存。
- 尚未完成 Γ2–Γ4 负单子补集解析预算、Γ5 清理转角项和 Γ9–Γ21 尾项的真实估计接合、全反馈递推及 F086 最终闭合。F041/F043 等真实分布供应不得由此视作完成。新增完整冻结公式 0，新增数值格 0；没有扩大证明范围，未执行全仓 CI。


## F086-S1：实际七窗子计数统一比较（2026-12-04）

在原 `P5ZU1011OriginalSameQSeedFeedbackCounts` 模块内完成原七窗的实际子层短种子比较，不改旧供应者。由原 `pairResidualLog`、三负单子嵌套窗、四正配对支持域及其物理层级，证明真实六素数子积的剩余层级下界、子比较截点不超过原实际截点及父/子素因子下限。直接实例化已证明的 `twentyOne_manuscript_comparison_on_labels` 与 `cleanCount_le_literalCount_of_cutoff_le`；保留每个 occurrence、同一 Q、原因子与独立 trim 误差。`eventually_cell_feedback_child_comparison` 证明 5 倍真实七窗子计数不超过实际子二十一项与子 trim 预算。`eventually_cell_short_seed_feedback_substitute` 消费上一轮实际四前缀拆分，把此比较代回真实计数；父层 epsilon*Theta 与子层 childError*Theta 的预算保持分开。

严格目标编译任务 `fee0e6f7c17d41608ed29275b810ad60` exit 0 (15.642 s)；五出口传递公理审计及修改模块独立内核回放 `d9520bcc2b574325828313c38f9bf711` exit 0 (22.766 s)，只依赖 propext、Classical.choice、Quot.sound。精确直接 import 检索未发现其他模块消费该文件；尚未执行全项目 CI 或最终根 DAG 验收。未改七窗质量、冻结数值证书或其他主线。实际有符号补集解析预算、原增强递推与 H248 许可仍 OPEN；下一工作只接入原补集估计。新增完整冻结公式闭合 0，新增数值格 0。

本轮实际 .olean 对象、源码、锁、验收与恢复说明保存于 P3 `/workspace/scratch/f086-child-substitution-verified-20261204.tar.gz`，SHA-256 `de7fcb35cc4cdf6dd7d603ebf867284ba31334c7d94e0124887595f24508652e`。增量包依赖此前已验收 F086 overlay 和同源基础缓存；Release 上传认证不可用，独立恢复未验证，保留旧缓存。


## F086-S1：七窗进入实际二十一项计数（2026-12-04）

复用原私有 `cleanCount_buchstab` 的证明，通过 `cleanCount_buchstab_of_le` 暴露同一恒等式，不改旧证明体或计数类型。新模块 `P5ZU1011OriginalSameQSeedFeedbackCounts` 在已经验收的七窗载体上证明 `seed_twentyOne_feedback_split`：冻结稿清理后的二十一项计数等于实际带符号补集与七项正子计数之和。保留三负单子的原 Buchstab 展开、四正配对的实际固定或移动截点、严格开边界、完整补集、两起点和 Γ9–Γ21 原尾项。没有改变清理除数，也没有重复核算积分。

`eventually_cell_short_seed_feedback_split` 直接使用真实 F086 `ordinaryTuples`、`fullPrefix`、`U11Adaptive.weight`、同一 Q、原短种子格条件。利用实际字面粗糙商计数包含关系与原 `twentyOne_manuscript_comparison_on_labels`，得到 5 倍真实原计数不超过上述精确拆分之和加 epsilon*Theta_Q；不把旧掩码计数和清理计数误认作相等。旧四前缀七窗质量证书保持原样。尚未给出下一轮实际子计数的统一短种子比较、带符号补集的解析预算或 H248 许可。

SeedCount 严格编译 `eb764c5a8b9d49f7ad4f1bac5a5b99eb` exit 0 (37.252 s)。原两个直接消费者 FeedbackComparison、SingletonAnalytic 在 `02e30e1731034a4b98a9a718272cb142` 中严格编译通过，后续新模块失败的部分不计。精确拆分 `f5289a173e0341ebbb9d274f93e8d0ac` exit 0 (9.809 s)；实际格终端最终编译 `55c22aafa79e41c68bb67142b88844d9` exit 0 (11.587 s)。四模块独立内核回放、五声明传递公理审计 `3097d62e228e42f0aa12b67220186988` exit 0 (66.675 s)；只依赖 propext、Classical.choice、Quot.sound。无新增禁止项；未执行全项目 CI 或全根依赖闭包验收。

四个实际 .olean 对象、源码、工具链锁、验收与恢复说明已保存 P3 `/workspace/scratch/f086-count-split-verified-20261204.tar.gz`（增量包，依赖前两个 F086 验收包和同源基础缓存），SHA-256 `d5c9997d5157e35d6bec8eba9b8b1c0d78c18d7fb8aa30f02d0b4d91cdea7178`。Release 上传认证仍不可用，独立恢复未验证，保留旧缓存。新增闭合完整冻结公式 0、新数值格 0；F086、hLower OPEN。下一必要工作仅是把实际七窗子计数代入既有短种子比较，并接通原有符号补集估计与原增强递推；不扩大证明范围。


## F086-S1：原四前缀七窗反馈质量（2026-12-04）

复用 F084 已验收的原三负单子嵌套积分与精确权重，保留原正配对窗口和两套旧声明的类型。实际 `seedFeedbackSingles_mem_windows` 证明原 Γ2–Γ4 的外层素数窗与移动内层窗（下端含、上端不含），`eventually_cell_singleton_feedback_mass_ge` 证明其三项真实质量下界。与原四正配对质量合用同一实际父积、Q、截点、系数，`eventually_cell_feedback_mass_ge` 由原严格 lambda 数值证书得到总子质量除以5至少为 13/100 倍父质量。保留七个 occurrence 标签，不假设各域互斥。本结论是原增强递推的必要质量供应，不是实际有符号计数替换、H248 许可或 F086 闭合。

共享积分模块严格编译任务 `578102d1fc794cfe8a30d88e52c76367` exit 0（33.062 s）；实际七窗模块严格编译任务 `04e2289b204e40d581787b86607e6e8a` exit 0（9.539 s）。验收任务 `2a645a889aec40c4a6e66fab960f1afb` exit 0（67.583 s）完成两改动模块及原直接消费者 FeedbackStep 独立内核回放（FeedbackStep 同时严格重编译），六出口传递公理仅 propext、Classical.choice、Quot.sound。未做全项目 CI 或终端完整 DAG 验收。

三个实际 .olean 对象、源码、锁、验收说明和恢复说明已归档至 P3 `/workspace/scratch/f086-seven-feedback-verified-20261204.tar.gz`，SHA-256 `7c073ad1e42f13f3973bcfcfd33ba793022ef9b6c11148e0794430cb02bdcc75`；增量包依赖此前验收包和同源基础缓存，Release 上传与独立恢复仍未验证。原缓存保留。新增完整闭合冻结公式 0、新数值格 0。F086 与 hLower OPEN；下一必要事项：七窗反馈对原二十一项实际有符号计数的替换（包括补集、原错误项和子截点许可），而后接入原增强递推，不另造积分、参数或数值预算。


## F086-S1：原四前缀正配对反馈质量（2026-12-04）

复用 F084 的原积分与精确权重，保持旧声明的类型不变。 `eventually_pair_feedback_mass_ge_of_carrier` 使用同一真实父积、总层级与原支持；`seedFeedbackPairs_mem_window` 将四个正配对载体分别归入原 Γ5–Γ8 的普通/移动窗口；`eventually_cell_pair_feedback_mass_ge` 将原四个积分下界接到已选普通四前缀格的实际 `Theta`。原数值证书、策略及参数未改。这是原增强递推的必要供应，不是 H248 许可或 F086 终端闭合。

严格编译：上一轮共享模块 Mass/Quadrature 通过，本轮核对其源码与保留包逐字节相同；新目标任务 `f9fb2c487d3743178a5562bff9ba49b1` exit 0（31.368 s）。任务 `e742fbb997d04593a216b18d9b27039c` exit 0（34.486 s）完成三改动模块独立内核回放，五个出口公理仅 propext、Classical.choice、Quot.sound。原直接消费者 Counts、Step 严格编译及内核回放任务 `4725d2f8c0f94821b7f9cb25c38d35be` exit 0（39.709 s）。未执行全项目 CI 或全根声明闭包验收。

五份实际 .olean、相应源码、工具链锁、校验清单与恢复说明已保存于 P3 `/workspace/scratch/f086-feedback-verified-20261204.tar.gz`（增量包，需同源基础缓存），SHA-256 `7acc4bf60cd12ba9752996c312fc5beaec11b965bf63302b15189aa486a15a63`。GitHub Release 上传及独立恢复尚未验证；保留旧缓存。新闭合完整冻结公式 0、新数值格 0；F086 与 hLower OPEN。下一必要事项：将原三个负单子嵌套反馈和这四个正配对窗口代回同一实际计数，再完成原增强递推；保持 F041/F043 的真实有符号余项与 A 线密度供应。


## F089-S1 起点密度与第一阶段最终转接（2026-12-03）

`eventually_grouped_starts_lower_with_tailPP` 把 `3 D_a + D_h` 的物理密度下界
接到实际 `3 U1 + U2`。素数前缀渐近、中心费用、经典短模数与模数素数均值
修正均已支付。长端仍是同两份舍入系数上的 singleton PP，保留 `3:1` 和有符号
和。输入的支撑界由实际起点的 `q < N^(299/500)` 提供。
[起点实际计数](../../ImbalancedChen/P5OriginalStartsClassicalTail.lean)

`exists_S1_grouped_starts_count_with_tailPP` 将原普通起点、第二起点的
`I₃(h_s) ≥ 3/32` 和 F073 恢复下界接到这两个实际计数。共同完整历史、
`rho`、网格与 beta 参数保留原有次序。下界系数为
`3*savedL1 + savedL2 + ordinaryStartChange - removedH248 + 3/32 + slantedRestoration - δ`。
长端交接保留同一对物理系数上 `3*compiledTailPP(ra) + compiledTailPP(rh)`
的下界。这个带符号下界到位后，起点组可接入八组 S1 计数消费者。
[S1 起点出口](../../ImbalancedChen/P5OriginalS1StartCount.lean)

第三层 cap 定理按原全名、类型和证明移到物理表模块，使共同物理系数
可直接导入该引理。实际起点依赖链的 12 个模块通过本地编译及独立内核
回放，四项受审查出口只使用 `propext`、`Classical.choice`、`Quot.sound`。
起点定理的精确类型和现有计数消费者的接口均已核对。完整冻结 F089 的
六项数值端点仍有未完成项。

本地恢复已严格编译原 `I₃(h_s) ≥ 3/32` 的 210 页和积分出口。第 170 页起
编译使用 `maxRecDepth=20000`。第 170、188、
200 页只把 Lean 心跳上限从 200 万调到 800 万，三页的行数据和证明表达式与原
归档一致。原积分出口源码、精确类型和 Q160 分子均保持原样。本地端点
`.olean` 的 SHA-256 为
`51d54817e9b4eed8e3b8879feb8a09fa6322e782afd7c456e7e0e5fd0f2a15d8`，
该哈希对应本地重建的对象，原归档的对象哈希记录在先前验收回执中。端点和三页
调整均通过独立内核回放。F073 的 119 个归档对象已在本地恢复，逐一核对 SHA-256。
重新使用的 `Final.olean` 与已验收归档完全相同，哈希为
`a51438ad2863a43175832c53e9f733cbfa48462d130d369ac07556f57670c179`。
[实际积分出口](../../ImbalancedChen/Certificates/F089Third/Endpoint.lean)

`eventually_S1_count_and_representation` 消费八组估计给出的 `D12 ≥ 1.946 H_N`
和 `b=3/4` 下按 `K₁ = 6.761766` 的实际坏接收者上界。它保留一半已认证的
严格余量，得到实际 `RealDb` 的正下界和 `N = p + r*q` 的素性、大小见证。
已核对八组计数出口可在 Lean 中直接接入此处。完整冻结 F089 和实际 `hLower`
仍待供应。
[第一阶段最终转接](../../ImbalancedChen/P5OriginalS1SixthBudget.lean)

两个改动模块和现有八组计数模块均通过严格编译及独立内核回放。四个受审查
出口仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

## F086 原 U10 与 U11 的共同谐和极限（2026-12-03）

`tendsto_nativeJoint_unmasked` 将原 U10 的完整低第四素数带和原 U11 的完整高带接到
同一个十六策略核的积分。固定删行版本也保留低带的全部计数，仅在 U11 高带按原
半开行作精确扣除。原 E0、E1 及合并掩码的接口均已恢复编译。
[实际共同谐和极限](../../ImbalancedChen/P5ZU1011OriginalJointHarmonic.lean)

七个改动模块均通过编译及独立内核回放。六个受审查的出口仅依赖
`propext`、`Classical.choice`、`Quot.sound`。截点降低模块保留了一处已有的
未使用形参，本地编译仅对该模块关闭了未使用形参警告。

依赖修正保留了原策略、分区、核和定理命题。实际普通计数从 `p₂` 降到
不超过 `p₁` 的截点后使用互素筛的有限引理也已恢复。F086 的实际计数与该积分
仍需通过同一物理系数的普通分支与实际正切换分支接合，并核对 `K₀` 的数值上端点。
真实余项保留在相应的 F041/F043 输入边。

### 实际系数所用的几何和 beta 截点

原十六策略的全平方与选中平方门、\(W\) 分支和高结点墙保留原仿射式，
各策略的核在原分区内沿用已有变化上界。普通分支在 \(L\le 2w\) 区域使用带缓冲的实际查询，
变量截点的 beta 预筛误差按原物理密度归一化。实际紧致上筛系数的非零项也可
读出原保留历史及其因子。以上模块已恢复编译，F086 的实际计数归约继续沿用
同一系数上的 signed PP 输入。
[仿射墙](../../ImbalancedChen/P5ZU1011OriginalSixteenWalls.lean) ·
[变量截点余量](../../ImbalancedChen/P5OriginalCommonBetaVariableCutoffReserve.lean)

五个修正模块均完成独立内核回放。五个代表性出口只依赖
`propext`、`Classical.choice`、`Quot.sound`。普通截断区模块保留原定理的
未使用形参，编译时仅对该模块关闭了相应的警告。

### 原十六策略的整盒取舍

`wholeBoxEligibleTest_sound` 和 `wholeBoxIneligibleTest_sound` 分别把有理检验
转成闭盒内逐点的许可和排除。检验保留原 cap 的两个分支、全平方与选中平方条件，
以及 `W` 的附加门。F086 使用原第四层生产器共用的仿射取界，导入链现已可以
绕过该生产器。仿射模块与整盒证书均通过严格编译、独立内核回放，两项证书出口
的类型与传递公理也已核对。实际计数接合、共同数值上端点和 signed PP 供应仍待完成。
[整盒证书](../../ImbalancedChen/P5ZU1011OriginalSixteenBoxCertificates.lean)

### 正切换 W16 的实际有限分解

`actual_W16_complete_factors` 保留四个原标记素数和附着粗词的顺序。
直接分配和首个溢出后的补全都给出同一原乘积的三个正整数因子。
`actual_W16_factorization_monomials` 在这三个因子上支付成功分支和溢出
分支的原乘积上界。整盒版本用共同 cap、余量和上端点，给出固定盒上筛
估计所需的前缀与后续槽位平方界。该有限算术不调用分布估计。
十二个模块通过严格编译及独立内核回放。实际模数支撑、附着平方、
三组补全和原乘积上界的公理依赖均为
`propext`、`Classical.choice`、`Quot.sound`。
[实际三因子分配](../../ImbalancedChen/P5ZU1011OriginalW16NativeCompletion.lean) ·
[原乘积上界](../../ImbalancedChen/P5ZU1011OriginalW16FactorMonomials.lean)

### F086 原 U10 与 U11 的实际十六策略计数

固定网格及近 cap 精度后，原 U10 的低带保留全部行，U11 的高带保留原
删行掩码。十六策略在原闭盒上取得许可，实际普通行把筛截点降到不超过
`p₁` 后使用原商序列。原 W16 分支把实际小 beta 因子放入第三因子，
在共同参数范围内逐项支付三条乘积预算。

`original_count_upper_same_sigma` 将全体普通行推到同一个物理模数系数
`sigma`。这个系数同时承载倒 totient 主项、带符号 AP 项和中心删除项，
具有平方自由、与 `N` 互素、绝对值不超过一及严格的
`q < N^(153/256)` 支撑。零标签分支仍保留实际计数。
[实际联合行](../../ImbalancedChen/P5ZU1011OriginalSixteenJointNearCapCompiler.lean) ·
[原物理系数](../../ImbalancedChen/P5ZU1011OriginalSixteenJointNearCapModulusConvolution.lean)

41 个源码修正模块全部通过本地编译和独立内核回放。另核对了计数归约与
系数支撑的精确类型，11 个出口只使用 `propext`、`Classical.choice`、
`Quot.sound`。本地验收覆盖此依赖链。

共同 beta 版本的 `exists_original_joint_presieved_reduction` 分别支付
附着误差和中心项，每项使用一半给定余量。实际计数上界保留零标签计数、
`Li(N) * nativeMean` 及同一预筛系数的带符号 `jointAP`。对这份预筛
系数也已核对严格支撑 `q < N^(153/256)`、平方自由、与 `N` 互素及单位幅度。

`nativeMean_eq_physicalDensity` 把比较主项接到原生系数的倒 totient 平均。
固定网格和精度后，原生行密度与真实固定格极限的误差对外层掩码一致趋零。
`tendsto_regional_ordinaryStep` 给出固定混合线性门区域上该阶梯函数的
素数箱调和极限。
[共同 beta 归约](../../ImbalancedChen/P5OriginalJointPresievedNativeReduction.lean) ·
[固定格积分](../../ImbalancedChen/P5ZU1011SameRhoFixedCellPolyhedralIntegral.lean)

这段依赖链的 14 个源码修正模块均通过本地编译和独立内核回放。
共同 beta 归约和比较主项恒等式通过精确类型检查，九个受审查出口只使用
`propext`、`Classical.choice`、`Quot.sound`。

`tendsto_actual_same_sigma_density_integral` 将上述固定格极限装配到原
U10 无删行低带及 U11 固定删行高带。在 `S = ∅` 时，已用 Lean 核对 S1
计数归约中的实际 `nativeMean` 经 `log(N)/𝔖(N)` 归一化后直接收敛到同一
无删行联合积分。实际 E0/E1 合并掩码也有对应出口。该模块通过严格编译和
独立内核回放，两项极限出口只依赖 `propext`、`Classical.choice`、
`Quot.sound`。
[实际联合积分极限](../../ImbalancedChen/P5ZU1011SameRhoActualMaskDensityIntegral.lean)

`tendsto_unmasked_fallback_harmonic` 给出 S1 实际零标签行的正切换调和
极限。权重保留完整物理前缀的倒 totient，原 U10 低带和 U11 高带分别
在各自的原域上与同一批零标签格相交。出口通过严格编译和独立内核回放，
只依赖 `propext`、`Classical.choice`、`Quot.sound`。

`eventually_count_le_compact_upper` 将实际零标签计数按完整物理乘积分组。
每个标签保留四个原素数位置和实际粗余因子的有序分解。小输出和互素修正
由同一误差预算支付，主项与正切换 signed PP 使用同一实际紧致上筛系数。
`eventually_unmasked_mass_le_harmonicIntegral` 复用 Buchstab 一致上界和原
调和极限。两带的 Buchstab 自变量均至少为 2，估计直接覆盖含单位元的粗余
因子计数。归一化后得到原零标签格的 `K₀ ω((1−S₄)/z)/z` 积分。
[实际零标签计数](../../ImbalancedChen/P5ZU1011OriginalFallbackPositive.lean) ·
[正切换积分上界](../../ImbalancedChen/P5ZU1011OriginalFallbackMass.lean)

`exists_S1_joint_count_le_saved` 将原普通分支的 `Li(N) * nativeMean` 与
正切换积分装配成 S1 联合计数。它先选普通分支的 beta 预筛精度，再接入该
实际系数的 `jointAP`。剩余输入为两份实际系数各自的 signed PP、A 线紧致
上筛系数在 `K₀ = 6.7619` 的密度上界，以及同一固定格和精度下普通积分与
正切换积分之和不超过 `savedU1011` 的数值端点。数值端点可独立于 F041/F043
核验。五个改动模块通过严格编译与内核回放，七个出口的传递公理均为
`propext`、`Classical.choice`、`Quot.sound`。
[S1 联合计数出口](../../ImbalancedChen/P5ZU1011OriginalCountIntegral.lean)

### F086-S1 普通分支与冻结稿 H248 端点的接合

上面的 `fixedJointIntegral` 积分使用实际共同 beta 归约中的普通 Rosser
系数，其逐格极限为 Suzuki 上筛因子。冻稿积分的普通分支则使用
`4 * (1 - H248(max(2,L/w))) / L`。原 `n=48` 的 `savedU1011` 证书回执
记录了使用 `H248` 的 1,190,700 个原行，优先细分另外计入原 `P`。

Lean 在原编译器的 `n=1023`、格编号 `(315,212,113,49)`、精度 `1/100000`
上核实这个差距。该格位于原 U10 低带，且编译器实际选中普通策略。令 `R`
为该选中策略的实际缓冲余量。该格的真实普通极限高于同一固定参数下
`H248` 模型，差至少为 `4 * (37051106177624312459104 / 2^80) / R > 0`。
这确定了逐格比较缺少的正筛缺陷。差距证据未涉及对整个联合积分的下界。
[固定格差距验收](F086OrdinaryGapAudit.lean)

`compiled_short_seed_cutoff` 在原实际普通行上证明了短种子的截点条件。
当实际对数比值至多 `11/5` 时，原 `D^(5/11)` 比较截点至多为实际 `Z`，
且 `Z < N^(box.lo 3) ≤ p₁`。固定的最小素数墙因此可以作为原稳定上界。
[实际短种子许可](../../ImbalancedChen/P5ZU1011OriginalSixteenJointNearCapCompiler.lean)

`eventually_cell_short_seed` 在满足整盒最坏余量检验的普通格上，固定
`Q = N^(ν−20δ)`。每个实际前缀 `d` 在 `Q/d` 下的短种子截点都不超过
该格的实际 `Z`。复用原四素数分解的唯一性后，实际前缀权重均为一。
实际 `U10/U11` 计数由原 `Φ_S` 控制，再用既有二十一项公式及一致误差定理
支付平方碰撞和负窗口的中心素数删项。所得上界为同一 `Q` 上的
`weightedQuotient + ε Θ_Q`。上述 U10 见证格的整盒检验也已通过 Lean。
[共同 Q 的实际短种子计数](../../ImbalancedChen/P5ZU1011OriginalSameQSeed.lean)

`exists_cell_gammaOne_long` 给出二十一项主和中 `Γ₁` 的实际界。使用同一
`Q/d` 和原 `227/50`、`353/100` 两个截点，保留 `4:1` 权重；主项为
`(4 A₊(227/50) + A₊(353/100) + ε) Θ_Q`。短余项由经典 BV 支付。
在每个截点上，原四个较大素数唯一确定全模数的前缀，因而短模数求和可按
全模数直接使用分布界。长余项 `gammaOneLongAP` 保留两份原生 Rosser
系数及其符号。非零系数的全模数平方自由、与 `N` 互素，且严格小于
`N^(153/256)`。两份系数分别具有单位幅度。
[Γ₁ 主项与实际余项](../../ImbalancedChen/P5ZU1011OriginalSameQSeed.lean)

`exists_cell_gammaTwoFour_long` 支付同一 `Q` 上 `Γ₂`、`Γ₃`、`Γ₄` 的普通
下筛主项。三个上端点为 `11/5`、`29/10`、`61/25`，共用一个 beta 预筛精度
及原 `227/50` 下端点。下界使用与 `dN` 互素的实际子窗口。它包含于
二十一项主和中与 `N` 互素的负窗口，因而可按原负号使用。经典 BV 支付三项
短模数余项。附着 beta 后，非零全模数仍平方自由、与 `N` 互素、严格小于
`N^(153/256)`，长端保留同一实际下筛系数及其符号。

`exists_cell_short_seed_with_first_four` 在原四素数计数中同时消费这三项
下界及 `Γ₁` 上界。长余项以 `gammaOneLongAP − gammaTwoFourLongAP`
进入上界。分布供应可直接控制这个有符号差的上界，也可分别供给
`gammaOneLongAP` 的上界和 `gammaTwoFourLongAP` 的下界。
`Γ₅` 至 `Γ₂₁` 保留原计数、权重和端点。
[前三个负窗口及有符号合并](../../ImbalancedChen/P5ZU1011OriginalSameQSeed.lean)

`exists_cell_short_seed_with_ordinary_pairs` 继续在同一实际 `Q` 上消费
`Γ₅` 的普通部分和完整 `Γ₆`。两组有限窗口保留原下端点含等号、上端点不含
等号的约定。切换等号面 `p²q = Q/d` 留在 `Γ₅` 的角区。实际子项以
`min(z₀, (Q/(dpq))^(1/2))` 作原生 Rosser 上筛，并复用原 `D5+`、`D6`
开域积分控制子主项。仿射门的上逼近纳入有限窗口的端点，积分仍使用原开域。

经典 BV 按完整物理模数 `dpqk` 支付普通双素数的短余项。六个素数标记及
窗口编号给出一致重数界。非零长余项系数的完整模数平方自由、与 `N` 互素，
且严格小于 `N^(153/256)`，各原生系数的绝对值至多为一。原计数合并后，
剩余的长项为
`gammaOneLongAP − gammaTwoFourLongAP + gammaFiveSixLongAP`。
`Γ₅` 角区及 `Γ₇` 至 `Γ₂₁` 仍以原有限计数进入上界。
[实际双素数窗口、主项与长余项](../../ImbalancedChen/P5ZU1011OriginalSameQSeedPairs.lean)

`exists_cell_short_seed_with_gammaFiveCorner` 将同一 `Q` 上的实际 `Γ₅`
角区接入上式。有限载体保留 `p²q ≥ Q/d`、原窗口端点和余因子一。
六个标记素数和余因子的素数分解给出实际正乘积的按秩重排。素数输出整除
`N` 的例外由六素数前缀重数界支付。其余初等费用使用既有紧致上筛的
小输出与互素修正预算。

角区未筛质量在原 `Θ_Q` 单位下使用系数
`omegaCap * (227/50) / 4 * badMassLog`。该界复用原 Buchstab 包络和
开域 D5- 积分，并纳入有限载体的下端点和切换等号面。合并计数时，A 线
供应是同一实际紧致上筛系数的 `K₀ = 6.7619` 归一化密度上界，余项是同一系数和同一角区
标签上的有符号 `gammaFiveCornerSignedAP`，按正号计入原上界。
[角区实际计数、质量与供应接口](../../ImbalancedChen/P5ZU1011OriginalSameQSeedCorner.lean)

`exists_cell_short_seed_with_gammaSevenEight` 在同一短种子上继续接入
`Γ₇` 与 `Γ₈`。有限商载体分别使用原颜色字 `[0,0]`、`[0,1]`，保留
原半开窗口、严格素数顺序和较小素数截点。上筛只在实际子论元需要时把
截点降到 `(Q/(dpq))^(1/2)`。子主项以原 D7、D8 开域积分控制，有限窗口
含等号的端点由原仿射上逼近处理。合并出口直接使用冻结稿的
`ordinaryTriangle a1 + ordinaryRectangle a1 a2`。

短模数余项复用六素数重数和经典 BV 支付。实际长余项
`gammaSevenEightLongAP` 以正号进入同一计数上界；各非零系数的绝对值
至多为一，完整物理模数平方自由、与 `N` 互素，且严格小于
`N^(153/256)`。`Γ₉` 至 `Γ₂₁` 的原颜色字和出现次数由精确有限分解保留。
[实际移动截点、主项与长余项](../../ImbalancedChen/P5ZU1011OriginalSameQSeedMovingPairs.lean)

`exists_cell_short_seed_with_all_gamma` 将 `Γ₉` 至 `Γ₂₁` 接入同一实际
短种子上界。十三个出现项按原颜色字分开重排，半开有限窗口嵌入原稿闭盒，
重叠颜色字保留各自的出现次数。真实商计数按完整物理乘积重排，整除目标的
素数输出、小输出和互素修正均已支付。紧致上筛仍使用同一 `K₀ = 6.7619`
密度供应与同一系数上的 `gammaNineTwentyOneSignedAP`。

单位余因子按原条件保留在每项有限载体中。实际短种子格的最小前缀素数墙
结合 `Q < N^(153/256)`，使所有十三项的单位乘积至多为 `N^(49/50)`。
固定重数界把这些单位项一并支付到原容差。合并出口的剩余质量因此只含
非单位余因子。逐项已复用原移动截点的 Buchstab 界，保留 `X = z` 过渡点。
[全二十一项实际出口及非单位质量](../../ImbalancedChen/P5ZU1011OriginalSameQSeedSwitched.lean)

`eventually_cell_gammaNineTwentyOne_nonunit_le_frozen` 支付同一实际 `Q`
下 `Γ₉` 至 `Γ₂₁` 的全部非单位质量。四个前缀素数的下界和 `Q` 的物理上限
推出 `log(N/d)/log(Q/d) ≥ 2`，七个三素数格因而可直接使用原标量包络及中间
素数权重的积分。后六格使用原阶乘系数。两个冻结单位面已由前一出口的
有限重数付款覆盖。全过程以同一 `Θ_Q` 归一化。

`exists_cell_short_seed_with_certified_gain` 将原 `20249/10^6` 短种子证书
用于满足整盒截点条件的实际四素数格。二十一项按原 `1/5` 换算前的主项为
`(5 × (1 − 20249/10^6) + ε) Θ_Q`。原 `K₀` 紧致上筛密度、六项实际
有符号余项及独立容差保留在原出口。七个改动模块通过严格编译与内核回放，
十项传递公理检查只涉及 `propext`、`Classical.choice`、`Quot.sound`。
[实际原短种子证书出口](../../ImbalancedChen/P5ZU1011OriginalSameQSeedSwitchedBulk.lean)

接合原端点仍需将原增强递推及适用格覆盖应用于同一实际四素数计数，保留共同
总层级、原四条平方门和选中策略。短种子证书的增益为 `0.020249`，而
`H248(2) = 37051106177624312459104 / 2^80` 约为 `0.030648`。
普通 `jointAP` 对应已有共同 beta 系数，增强分支须按实际子计数保留 F041/F043
的供应边。零标签正切换仍使用其实际系数的 signed PP 和 A 线密度。
本轮新增完整冻稿公式闭合数为 0，新增数值积分格覆盖数为 0。

## F085-S1 原 U7、U8、U9 共用实际 A 线上筛系数（2026-12-03）

S1 三项正成本现在用同一紧致上筛策略、同一 beta 附着和自然数枚举上限
`cap N = N`。紧致策略预留的 `2e` 支付附着精度，实际非零模数严格小于
`N^(299/500)`。原三个消费者的枚举上限及支撑条件已由此提供。

`eventually_S1_U789_le_of_compact_upper` 采用固定 `K₀ = 6.7619`，复用已验收的
实际源质量、边界与单位项支付和三个原积分上端点。在同一充分大的偶数阈值下
输出 `savedU7`、`savedU8`、`savedU9` 所需的三个上界，保留 U7 的混合秩
带符号余项、U8 的实际三因子权重和 U9 的三个原有序权重。
[同系数计数入口](../../ImbalancedChen/P5OriginalS1PositiveCosts.lean)

两个变更模块通过严格编译与独立内核回放。六个受审查的定理仅依赖
`propext`、`Classical.choice`、`Quot.sound`。A 线支撑证明中调整了一处布尔
化简的中间表达式，公开接口保持原样。

剩余输入为 A 线上同一个物理系数的 `K₀` 密度界，以及 B 线对应于这些权重的
真实带符号 PP 界。F085 的完整分析输入仍待供应。

## F084-S1 原第六项的实际二步种子计数（2026-12-03）

冻结稿的短种子使用同一总层级 `Q` 和带标记的素数计数。令 `b=p₁p₂`、
`D=Q/b`，`manuscriptWSeedPrimes_eq_primeWindow` 证明实际种子集合正是
`[min(N^a,D^(5/16)),N^a)` 内与 `bN` 互素的素数。这把原第六项接到
真实 Buchstab 计数分解。子项保留 `bq` 与原 `Q`，并使用已验收的原二步
二十一项有限比较。外层行掩码保持相同。

三处坏素数窗的费用为零，因为旧标记素数都在短种子的最高严格截点以上。
最早附加素数截点的统一下界是 `N^(a/(227/50))`。复用已有碰撞预算，将碰撞
费用支付为任意正倍数的原 `Theta_Q`。中心素数费用也已按实际行数支付为任意
正倍数的 `singularNormalization N`。
[实际计数出口](../../ImbalancedChen/P5U6ManuscriptSeedCount.lean)

新增模块通过严格编译与独立内核回放，六个受审查的定理仅依赖
`propext`、`Classical.choice`、`Quot.sound`。

原短种子的真实标记素数与目标互素。`manuscriptSeedChild_argument_lt`
在原两段层级公式下分别排除短种子参数等于 `11/5`，因此 W2 沿用第三
素数截点时有严格余量。对原 W2 表首行，四个支持内双子项和三个单子项
的嵌套 Buchstab 子项均接回实际整数词。新槽的全平方和去掉原选中素数
后的平方界在同一总层级内成立，实际子余量保持正，子参数 `alpha ≥ 2`。
[实际 W2 子项](../../ImbalancedChen/P5U6ManuscriptSeedCount.lean)

两个变更模块通过严格编译和独立内核回放。三个新出口与既有实际计数出口
只依赖 `propext`、`Classical.choice`、`Quot.sound`。

对 `0 < 2e ≤ a/50`，原 W2 表首行三个嵌套单子项与后三个双子片的新槽
平方界具有共同的 `2e` 余量。第一双子片沿用原层级的两条仿射平面。
`exists_manuscriptWSeed_first_pair_wall_mass_lt` 证明，对任意正误差，先固定
一个 `e`，再统一选取大 `N` 阈值，未留足余量的第一片实际五素数项在原
`1/φ(p₂ p₁ q r_large r_small)` 权重下的总和小于该误差。结论对原行的任意
删除掩码成立。平方余量和墙带质量的三个出口通过严格编译及独立内核回放，
公理检查仅含 `propext`、`Classical.choice`、`Quot.sound`。

`exists_manuscriptWSeedD5_trim_mean` 已将第一片的墙带损失接入原同层级主项。
对实际五素数模数 `m`，权重保留 `C(mN)/(φ(m) log(Q/m))`。原严格平方界给出
`log(Q/m) ≥ (a/5) log N`，五个互异奇素数的局部因子给出 `C(mN) ≤ 32 C(N)`。
原 unpaired 行集包含 `[a,1/10) × [h,1/5)` 的实际素数子矩形，其倒欧拉函数
质量最终具有固定正下界。因此可以先选统一的 `2e`，把删去边界的损失直接
计入 `eta * manuscriptMass N * C(N)/log N`，即 H248 消费者的误差单位。
该结论适用于任意原行删除掩码。两个变更模块通过严格编译和独立内核回放，
两个新出口与 `eventually_manuscript_Upsilon6_ge_S1` 的公理检查仅含
`propext`、`Classical.choice`、`Quot.sound`。

`eventually_manuscriptRows_lower_of_clean_seed` 把原开放端点和实际余因子测试的
二十一项直接接入第六行有限下界。每个短种子沿用原前缀 `p₁p₂q`、同一 `Q`
和 `11/5` 比较。二十一项原比较与从实际筛计数转到余因子的有限误差各支付
一半 `epsilon * Theta_Q`。除以五仍只发生一次，父项的目标素数费用仍由
`delta * singularNormalization N` 支付。

`manuscriptWSeed_gamma56_split` 将实际 D5、D6 模数分别嵌回正项 `Γ5`、`Γ6`。
任意选出的子族均按原截点和余因子计数，原正项恰好等于所选子族与补集的
成本之和。这使缓冲后的 D5 子族可以单独用于反馈，同时保留补集的原成本。
两个出口通过严格编译、类型检查和独立内核回放，公理仅含
`propext`、`Classical.choice`、`Quot.sound`。

`manuscriptWSeed_gamma78_split` 将实际 D7、D8 分别接回正切换项 `Γ7`、`Γ8`。
原稿词按 `[较小素数, 较大素数]` 排列，余因子切换截点是该项的较小素数。
选取的实际子族与其补集精确分摊完整正项成本。
`manuscriptWSeed_gamma234_buchstab` 将三个受支持的实际单子项接回负项
`Γ2`–`Γ4`。展开保留同一平方自由和互素清理条件，补集仍计负成本，内层
Buchstab 子项以正号进入。内层素数窗口在归一化后严格高于父参数减一，
且不超过 `11/5`。因此原 W2 首行七项均有对应的有限计数分解。
本轮四个新出口通过严格编译和独立内核回放，连同两个既有接口的公理核对
均仅含 `propext`、`Classical.choice`、`Quot.sound`。

三个负窗口的普通下界已通过 `exists_manuscriptRows_lower_of_negative_singleton_means`
接入实际第六行。每个 `(p₁,p₂,q)` 采用自己的原 `Q`，共同选取 beta。
同一物理模数上的有限重数界允许对全部行作一次经典 BV 支付，因此总短端
误差为 `O(N/log³ N)`，并吸收到原 `singularNormalization` 预算。有限项的
`epsilon/2` 和负窗口主项的 `epsilon/2` 在 `Theta_Q` 档内合并。短端预算
经过原 `1/5` 因子后，与父项费用各支付总预算的一半。
三个目标模块均通过严格编译和独立内核回放，五个出口的公理核对仅含
`propext`、`Classical.choice`、`Quot.sound`。

三个负窗口的分布缺口明确保留为 `manuscriptWSeedSingletonLong` 的有符号下界，
使用同一 beta 附着系数和物理模数 `m > panModulusCutoff N D`。这个余项与
实际下筛策略的 `manuscriptLongPrimeSum` 分别保留各自的系数。

原 `Γ1` 两个正基底的实际上界采用原 `Q` 上的原生 Rosser 上筛。
`exists_manuscriptWSeedBase_upper_with_long_remainder` 保留
`(4 * F(227/50) + F(353/100) + epsilon) * Theta_Q`。主项和 AP 余项共用
同一套原生上筛系数和完整物理模数 `m = p₁p₂qk`。固定短模数时，按三个大素数槽及
两个截点标签控制重数，对全部行作一次经典 BV 支付，将总 `O(N/log³ N)` 误差吸收入
原 `singularNormalization`。剩余分布输入是实际 `manuscriptWSeedBaseLong` 的
有符号上界。`exists_manuscriptRows_lower_of_ordinary_seed_means` 将其与三个负窗口
接入同一个实际第六计数，保留原 `1/5` 因子及两个余项的相反符号。
[原 `Γ1` 上界与实际第六计数](../../ImbalancedChen/P5U6ManuscriptPositiveBase.lean)

四个改动模块通过严格编译与独立内核回放。两条新出口已核对声明类型，六项传递
公理检查仅含 `propext`、`Classical.choice`、`Quot.sound`。

`manuscriptWSeed_pair_terms_split` 在实际原 `Γ5`、`Γ6` 的开端点载体上核对
分割。`Γ5` 的普通部分严格满足 `p₁²p₂ < Q/B`，即 `v + 2u < 1`，其补集包含
墙面等号。`Γ6` 全部属于普通部分。`manuscriptWSeed_fifth_roughArgument_lower`
复用原父参数 `α ≥ 2` 及已证明的 `4313/725`，直接下界原角区
`log(N/(Bp₁p₂)) / log((Q/B)^(50/227))`。角区继续使用原正乘积估计所需的
粗糙参数，保留整项正费用。

`eventually_manuscriptWSeedOrdinaryPairs_upper` 在原 `Q` 下，对 `D5+` 与 `D6`
采用子层 `Q/(Bp₁p₂)`。当原子层参数小于二时，按原稿缩小筛截点到参数二；
这两域的比较参数均在 `[2,3]`，故普通主系数为 `1`。主项和 AP 余项共用同一个
实际原生上筛权，余项使用完整模数 `Bp₁p₂k`。
`exists_manuscriptRows_lower_of_ordinary_seed_and_pair_means` 把该上界代回实际
第六计数，保留 `D5-` 和 `Γ7`–`Γ21` 的字面计数以及普通双子项的完整 AP 余项。
[实际双子项与第六计数](../../ImbalancedChen/P5U6ManuscriptPairAnalytic.lean)

双子项模块及其三个直接工程依赖通过本地严格编译和独立内核回放，五项声明
类型已核对，八项传递公理检查仅含 `propext`、`Classical.choice`、`Quot.sound`。

`exists_manuscriptWSeedOrdinaryPairs_upper_with_long_remainder` 在两个普通双子
域的所有实际行上支付短端和中心费用。不互素的完整标记只能计到 `N` 的素因子。
固定输出 `r` 时，五个素数槽均为 `N-r` 的大素因子，域标签最多两种，因此中心费用
为 `O(log N)`。在互素部分，固定完整物理模数同样限制五个素数槽，确定标记后原生
筛余因子唯一。因此一次经典 BV 支付覆盖全部短端，总费用为 `O(N/log³ N)`。
两项各用局部预算的一半，并在原 `1/5` 处与父项预算合并。
`exists_manuscriptRows_lower_of_ordinary_seed_with_long_remainders` 将结果接入
实际第六计数。普通双子项的主项与 `manuscriptWSeedPairLong` 共用目标互素标记，
长端保留实际 `Bp₁p₂k > panModulusCutoff N Dpair` 和原生上筛权。
[短端、中心与第六计数](../../ImbalancedChen/P5U6ManuscriptPairShort.lean)

两个改动模块通过本地严格编译和独立内核回放。三项出口类型已核对，四项
传递公理检查仅含 `propext`、`Classical.choice`、`Quot.sound`。

`eventually_manuscriptWSeedCoprimePairTheta_le` 将实际互素双子主项统一上界为
原 `D5+` 与 `D6` 上 `1/[uv(1-u-v)]` 的积分和，另加任意小的父行 `Theta_Q` 误差。
每行使用自己的真实 `U = Q/B`。算术权重复用 `wu_inserted_arithmetic_weight_le`
两次，完整保留 `C(Bp₁p₂N)/φ(Bp₁p₂)` 与 `log(Q/(Bp₁p₂))` 的原归一化。
取二的整数幂 `n` 使 `n ≤ U < 2n`，再使用已有素数箱平均。固定连续上截函数支付对数坐标
变化及仿射边界，且枚举尺度 `n` 的唯一素因子二已排除在两个大素数槽之外。
`exists_manuscriptRows_lower_of_ordinary_seed_integrals_with_long_remainders`
在同一实际第六计数中替换普通双子主项，保留原 `1/5` 及三条实际长端。
[原普通双子积分与实际第六计数](../../ImbalancedChen/P5U6ManuscriptPairMean.lean)

普通双子平均模块通过本地严格编译和独立内核回放。三项声明的类型已核对，
传递公理仅含 `propext`、`Classical.choice`、`Quot.sound`。

三个实际长端分别保留其有符号需求，普通正基底及正双子项需要上界，负窗口需要下界。

`D5-` 的正乘积已绑定实际载体。`manuscriptWSeed_corner_count_eq_prime_complements`
把每个原清理计数与 `N-Bp₁p₂r` 的素数判定双向对应。粗糙余因子 `r` 保留原截点、
无平方条件、原前缀互素条件以及 `r = 1` 的可能性。`manuscriptWSeedCornerRankWeight`
保留前五个素数槽、余因子的实际素因子顺序和重复性。固定秩的重排适用于任意完整乘积
测试，因此可以用于 `primeProductSignedError` 内的同余与互素中心两项。
`manuscriptWSeed_corner_positive_count_eq` 和 `manuscriptWSeed_corner_positive_mass_eq`
分别核对原素数补数计数与无筛质量。所有非零秩权重等于一，完整乘积严格小于 `N`，
素因子都有统一正幂下界，秩有统一上限。

`eventually_manuscriptWSeedCornerMass_le` 对实际 (x=N/(Bp₁p₂))、
`z = (Q/B)^(50/227)` 应用已有均匀 Buchstab 渐近和原全局常数 `70893/125000`。
所得无筛质量上界为 `(70893/125000 + epsilon) * (N/B/log z)` 乘以原角区的
`∑ 1/(p₁p₂)`。闭墙条件 `v + 2u ≥ 1` 已在原 `Q/B` 坐标核对。
[实际角区正乘积与无筛质量](../../ImbalancedChen/P5U6ManuscriptCornerMass.lean)

角区模块通过本地严格编译。该模块及两个本轮新编译的依赖均通过独立内核回放，
八项声明类型和传递公理已核对，公理限于 `propext`、`Classical.choice`、`Quot.sound`。

`eventually_manuscriptWSeedCornerHarmonic_le` 复用两个普通双子域的二进尺度
素数平均，在同一 `U = Q/B` 上对实际角区证明
`∑ 1/(p₁p₂) ≤ badMassLog + epsilon`。有限计数保留 `v + 2u = 1`，
积分中该仿射墙面测度为零。`manuscriptWSeedCornerIntegral_eq_badMassLog`
将二元积分精确识别为原证书中按 `u = 1/3` 分段的一维对数积分。
[原角区积分与平均](../../ImbalancedChen/P5U6ManuscriptPairMean.lean)

`eventually_manuscriptWSeedCornerMass_le_theta` 对同一个实际无筛角区质量证明
`C(N)/log N * mass ≤ (omegaCap * (227/50) / 4 * badMassLog + epsilon) * Theta_Q(B)`。
这里的父行仍使用 `φ(B)`、`C(BN)` 和真对数积分。原 `227/50` 来自截点
`log z = (50/227) * log(Q/B)`，`1/4` 来自父行归一化。该界在乘原正乘积
常数之前成立。[实际角区质量与父行归一化](../../ImbalancedChen/P5U6ManuscriptCornerMass.lean)

两个改动模块通过本地严格编译及独立内核回放，复用的算术单调性模块也已回放。
六项接口通过类型断言，七项传递公理检查仅含 `propext`、`Classical.choice`、`Quot.sound`。

`manuscriptWSeedCornerRankWeight_eq_log_gates` 给出实际无配对角区逐标记的
双向对应。先按两个原仿射余量平面的大小确定分支，在统一的 `log N` 坐标中保留
三条原种子窗口、角区闭墙、粗余因子截点和完整乘积墙。清理条件等价于标签互异，
余因子按原规范排序，仍允许空后缀。前三个标记对 `N` 的整除排除单独保留。

`manuscriptWSeedCornerGeometricCarrier` 移去这一整除排除，给出原权重的几何
上包。其完整乘积仍小于 `N`，每个素数仍至少为 `N^(a/(227/50))`，
秩仍有同一绝对上限。每个新增乘积都含有一个至少为 `N^(a/2)` 的 `N` 的素因子。
以完整乘积计数并支付标记的有限重数，固定秩新增无筛质量至多
`k^k * floor(1/(a/2)) * N/N^(a/2)`，最终可由任意小的
`epsilon * singularNormalization N` 支付。
[实际权重的对数几何与上包费用](../../ImbalancedChen/P5U6ManuscriptCornerGeometry.lean)

新模块通过严格编译和独立内核回放。六项公开出口通过类型断言，传递公理仅有
`propext`、`Classical.choice`、`Quot.sound`。

`manuscriptWSeedCornerSmoothProfile` 对两支原仿射余量使用非负光滑上包，
交叠处权重仍在 `[0,1]`。完整乘积低端依原稿在 `Y=N^(1-kappa_0)` 与
`2Y` 之间过渡，上端在物理乘积 `N` 处设过渡带。原角区在完整乘积
`2Y ≤ m < N` 时权重等于一。`eventually_manuscriptWSeedCorner_count_le_smooth`
把实际角区的素数补数计数交给该光滑权重，低端截去的全部秩合用任意小的
`epsilon * singularNormalization N` 预算。

`manuscriptWSeedCornerSmoothPP_eq_charts` 在同一个模数集合和物理系数上，
把光滑 signed PP 精确展开为原有非负二进图表和。非空 (k) 槽图表的完整尺度
介于 `Y/2^k` 与 `2^k*(N+collar)` 之间。
[光滑上包、低端费用和完整乘积尺度](../../ImbalancedChen/P5U6ManuscriptCornerSmooth.lean)

新模块通过严格编译，连同两个本轮编译的依赖通过独立内核回放。十一项公开定理通过类型
断言，传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。

`exists_manuscriptCorner_completeWall_mass_le` 对固定秩的有限组仿射墙证明
任意小的 `epsilon*N/log N` 无筛质量界。先支付远低于 `N` 的完整乘积与
含 `N` 的大素因子的标记，再消去末槽对数坐标。只要墙面在完整乘积平面上的
限制非常数，其余槽可复用已有倒素数墙带估计。末槽的实际素数个数以已有
素数计数上界支付。宽度先于统一的大 `N` 阈值选定。

`eventually_manuscriptCorner_smooth_upper_collar_mass_le` 已支付同一光滑权重
在 `m ≥ N` 的附加质量，包含 `m=N`。过渡带宽度至多 `N/(log N)^2` 时，
完整乘积整数个数乘固定秩重数给出任意小的 `epsilon*N/log N` 费用。
[完整乘积的墙带与上端费用](../../ImbalancedChen/P5U6ManuscriptCornerWallMass.lean)

三个改动模块通过严格编译及独立内核回放。八项公开出口通过类型断言，传递公理
仅有 `propext`、`Classical.choice`、`Quot.sound`。原角区整除排除及
低端截除复用同一个完整乘积重数计数。

`manuscriptWSeedCornerSmoothProfile_wall_of_extra` 将 `m<N` 上的新增正权重
逐点送入实际墙带。两支仿射余量的分支门、原窗口、粗尾槽门、排序门和重复
素数对均有明确的仿射式。每条式子至少有两个不同的槽系数，所以完整乘积平面
上的投影仍为真墙。原严格端点的等号进入同一墙带预算。

`exists_manuscriptWSeedCornerSmooth_mass_le_theta` 为所有有效秩选定同一个
光滑宽度上限。光滑无筛质量经 `C(N)/log N` 归一化后，上界保留原
`omegaCap*(227/50)/4*badMassLog` 父行常数，另有任意小的
`epsilon*sum Theta_Q` 和 `epsilon*singularNormalization N`。物理上端过渡带
仍可取任意正宽度至多 `N/(log N)^2`，低端截点仍可取原 `N^(1-kappa_0)`。
[实际差集与父行无筛质量](../../ImbalancedChen/P5U6ManuscriptCornerWallMass.lean)

两个变更模块通过严格编译及独立内核回放。四项公开定理通过类型断言，传递公理
仅有 `propext`、`Classical.choice`、`Quot.sound`。

`exists_manuscriptWSeedCorner_count_le_of_compact_upper` 将光滑质量上界接到
F085 的同一实际 compact upper 策略、完整物理模数集和系数。有限除数和使用
`Nat.dist m N`，因此 `m = N` 及上端过渡带 `m > N` 保留 `m ≡ N (mod q)`
的贡献。正计数比较在整个光滑载体上使用非负上筛和。小素数补数费用及互素
中心费用各自趋于相对于 `singularNormalization N` 可忽略。原 `m ≤ N` 的
正计数和有限求和接口保持原类型。

当 A 线给出该系数的 `K0` 密度界，并且 B 线给出同一系数、同一光滑宽度下
所有有效秩的一个 signed PP 和的 `O(N/(log N)^3)` 界时，实际角区正计数
上界为 `(K0*omegaCap*(227/50)/4*badMassLog + epsilon)*sum Theta_Q`
加 `epsilon*singularNormalization N`。光滑宽度在大 `N` 阈值之前选定。
[实际角区正计数交接](../../ImbalancedChen/P5U6ManuscriptCornerPositive.lean)

七个目标模块通过严格编译，四个模块通过独立内核回放，其中包含既有 F085
正计数消费者。五项接口类型断言通过，传递公理只有 `propext`、
`Classical.choice`、`Quot.sound`。

`exists_manuscriptWSeedCornerSmoothChart_euler_bound` 对同一个角区光滑权重及
原逐槽二进窗口证明任意阶全混合 Euler 导数界 `C_n*(log N)^(2*n)`。常数在
`N`、下端截点、各窗编号及正坐标之前选定。下端截断、归一化对数墙及二进窗
贡献固定阶常数，只有 `N/(log N)^2` 的上端过渡带消耗对数幂。正正交域内超出
`[1,N]` 的坐标使图窗权重局部为零。正计数定理现显式给出同一光滑宽度的
原预留上界，以便对这条 signed PP 输入直接使用混合导数界。
[实际角区混合 Euler 导数](../../ImbalancedChen/P5U6ManuscriptCornerEuler.lean)

四个相关模块通过严格编译和独立内核回放。六项接口类型及图窗在零点与实际
signed PP 权重相同的等式均通过核对。传递公理只有 `propext`、
`Classical.choice`、`Quot.sound`。

角区正计数仍需上述 A 线密度界和 B 线 signed PP 输入。
F084 与 S1 `hLower` 仍为 OPEN。

## F084-S1 原切换尾项的有限正计数（2026-12-03）

`manuscriptWSeed_switched_frozen_split` 依照冻稿的普通基底公式，将实际
`manuscriptSwitched` 分成普通双子 `Γ7,Γ8` 和正乘积费用 `Γ9`–`Γ21`。
对每个原编号，`manuscriptWSeed_switch_product_sum` 给出任意完整乘积测试的
精确重排。标记仍为原三前缀素数、指定有序素数槽和粗余因子的有序素因子。
余因子截点仍为指定槽的倒数第二个素数。重叠的原编号分别求和，原清理条件
包含无平方及与前缀互素。`manuscriptWSeed_switch_count_eq_unit_add_nonunit`
精确分出商一的素数补数判定，`Γ20,Γ21` 的商一项保留在实际费用中。
[原编号、单位余因子与乘积重排](../../ImbalancedChen/P5U6ManuscriptSwitchedProduct.lean)

`eventually_manuscriptWSeed_switched_tail_count_le_compact_upper` 将十三项接到
`D5-` 使用的同一实际 compact upper 系数和完整模数集。小素数补数和互素中心的
总损失吸收到任给的 `epsilon*singularNormalization N`。保留实际无筛质量乘物理
密度，以及跨原编号和秩的一个原符号 signed PP 和。该定理仍需实际无筛质量的
冻稿 `M̂₉`–`M̂₂₁` 上界、A 线同系数 `K0 = 6.7619` 密度和 B 线同系数
signed PP 供应。原种子证书使用 `Kseed = 6.81`，再与普通 `Γ7,Γ8` 及四轮反馈
接入 H248。F084 与 `hLower` 仍为 OPEN。
[切换尾项的正计数](../../ImbalancedChen/P5U6ManuscriptSwitchedPositive.lean)

四个变更模块通过严格编译，连同既有角区导数模块共五个模块通过独立内核回放。
十四项接口类型检查及传递公理检查通过，公理仅有 `propext`、
`Classical.choice`、`Quot.sound`。

## F084-S1 原切换尾项的粗余因子总质量（2026-12-03）

`manuscriptWSeed_parent_rough_geometry` 复用同一保留行和种子素数的物理层级，
给出原 `U = Q/B > N^a` 及 `α = log(N/B)/log U ≥ 2`。`Γ9`–`Γ19` 的指定
槽至多四个且每个不超过 `U^(5/11)`，因此商一的完整物理乘积至多
`N^(1-2a/11)`。固定秩的实际乘积重数界将这十一项的全部商一质量吸收到任给的
`epsilon*singularNormalization N`，阈值统一于原行删除掩码。

`eventually_manuscriptWSeed_switched_mass_le_bulk_add_high_units` 上界正计数定理
中的同一个无筛质量。非单位部分保留每个原编号、实际 `X = N/(B·l.prod)`、
倒数第二素数 `z`、闭门 `z ≤ X` 和 `ω(log X/log z)`。在临界点附近使用已有的
素数计数界，其余范围用钉定的 `u ≤ 100` 一致 Buchstab 定理；`Γ20,Γ21` 的
商一质量仍为原清理条件下的字面计数。剩余无筛工作是把实际 bulk 和这两条单位
曲面分别接到冻稿 `M̂₉`–`M̂₂₁`；同系数密度和 signed PP 的依赖边照旧。
[实际无筛质量上界](../../ImbalancedChen/P5U6ManuscriptSwitchedMass.lean)

四个工程模块通过严格编译，五个模块通过独立内核回放，八项公开接口类型已
核对。传递公理限定为 `propext`、`Classical.choice`、`Quot.sound`。

## F084-S1 原三素数切换项的父行几何上界（2026-12-03）

对 `Γ9`–`Γ15` 的每个实际有序素数三元组，
`manuscriptWSeed_switch_triple_rough_geometry` 核对冻稿闭盒、原中间素数截点
及参数 `(alpha-u-v-w)/v`。原七项角点下界直接给出闭门 `z ≤ X`，同一个实际
非单位 Buchstab 计数可以使用 `omegaCap`。这个界保留 `1/v` 和完整指定乘积。
[实际三素数盒和 Buchstab 参数](../../ImbalancedChen/P5U6ManuscriptSwitchedTriples.lean)

`exists_affine_switch_harmonic_upper` 使用原二进尺度和已证明的仿射墙零测度，
处理实数残余尺度上的所选槽倒数。`eventually_manuscriptWSeed_switch_triple_bulk_le_theta`
对七个盒同时给出原父行 `Theta_Q` 单位下的上界
`(omegaCap*G_j/4 + epsilon)*Theta_Q`。`G_j` 是闭原盒上
`1/(u*v^2*w)` 的实际积分。
[父行三素数几何上界](../../ImbalancedChen/P5U6ManuscriptSwitchedTripleMean.lean)

五个变更模块通过严格编译，连同上一轮切换质量模块共六个模块通过独立内核
回放。八项接口类型核对通过，传递公理仅有 `propext`、`Classical.choice`、
`Quot.sound`。

`manuscriptWSeedSwitchTripleIntegral_eq_fibre` 沿原中间槽 `v` 切片，将闭盒积分
化为两端槽对数积分之积，再以 `1/v^2` 积分。`manuscriptWSeedSwitchTripleIntegral_eq_frozen`
逐项计算七个一维积分，证明 `omegaCap*G_j` 精确等于冻稿对应的 `switchedMass`。
`eventually_manuscriptWSeed_switch_triple_bulk_le_frozen` 由此把冻稿系数直接用于
`Γ9`–`Γ15` 的实际非单位计数，保留原父行 `Theta_Q`、`1/4` 和任意正误差预算。
[冻稿闭式及实际计数接口](../../ImbalancedChen/P5U6ManuscriptSwitchedTripleIntegral.lean)

本轮两个变更模块通过严格编译，连同原三素数盒模块共三个模块通过独立内核回放。
四项接口类型核对通过，传递公理仅有 `propext`、`Classical.choice`、`Quot.sound`。

## F084-S1 后六个切换盒的非单位项与单位面（2026-12-03）

`eventually_manuscriptWSeed_switch_late_bulk_le_frozen` 在每个实际父行中证明
`Γ16`–`Γ21` 的非单位余因子计数上界。原倒数素数闭区间和同带严格次序给出
各自的阶乘分母。实际倒数对数取原倒数第二槽，使用 `Γ16,Γ17` 的 `phi2`
及 `Γ18`–`Γ21` 的 `phi3`，在原 `Theta_Q` 归一化中保留 `1/4`。

`eventually_manuscriptWSeed_switch_high_unit_le_frozen` 保留实际余因子一的筛选，
按剩余素数分组。对 `Γ20` 的首素数，使用 `phi2*l3b^4/24`。对 `Γ21` 的末素数，
使用 `phi3*l3b^5/120`。有补全素数的每组都达到统一素数定理所需的原正幂下限。
`switchedMass_eq_late_bulk_add_unit` 核对六个冻稿费用，最后两项精确包含各自单位系数。
[后六个原盒的 Lean 证明](../../ImbalancedChen/P5U6ManuscriptSwitchedLateMass.lean)

新模块通过严格编译，连同复用的有限阶乘界模块通过两次独立内核回放。
四项接口核对通过，三个定理的传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。

## F084-S1 正切换尾项进入冻稿种子费用（2026-12-03）

`eventually_manuscriptWSeed_switched_mass_le_frozen` 将实际秩权的无筛质量
精确拆成十三个非单位部分和两组单位部分。父行求和使用
`(sum switchedMass / 4 + epsilon) * sum Theta_Q`，两个高单位面已在最后
两个 `switchedMass` 中各计一次。原低单位计数的次幂界在乘
`C(N)/log N` 后仍由 `epsilon * singularNormalization N` 支付。
[低单位支付](../../ImbalancedChen/P5U6ManuscriptSwitchedMass.lean)

`eventually_manuscriptWSeed_switched_tail_count_le_frozen` 将该总质量代入
原 `Γ9`–`Γ21` 的实际正计数。A 线输入为同一物理上筛系数的 `K0` 密度界，
B 线输入为原编号和秩上同系数的一个 signed PP 和。冻结尾项的系数为
`switchCost = (6.81/4) * sum switchedMass`。原小素数和互素中心费用、
低单位费用及 signed PP 界的耗损共同支付进 `epsilon * singularNormalization N`。

`exists_manuscriptWSeed_corner_and_switched_le_frozen` 将角区和切换尾项接进
实际 `manuscriptWSeedCornerAndSwitched`，共用 A 线系数，保留角区光滑宽度
及各自的 signed PP 输入。两项几何费用分别为
`K0*omegaCap*(227/50)/4*badMassLog` 和 `switchCost`。
原 `Γ7,Γ8` 及其移动截点以字面计数留在普通双子费用。F084 整体、H248 四轮
反馈和 `hLower` 仍为 OPEN。
[原父行总质量与实际正种子接口](../../ImbalancedChen/P5U6ManuscriptSwitchedBudget.lean)

七个相关模块通过严格编译，五个模块通过独立内核回放。五项公开接口类型核对通过，
传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。

## F084-S1 原 Γ7、Γ8 的移动截点与普通主项（2026-12-03）

`manuscriptWSeed_moving_pair_mem_domain` 直接在两个原字面素数词上核对
严格次序和原开区间，较小素数 `p` 仍是实际余因子的筛截点。普通上筛在完整
物理前缀 `d = p₁p₂qpr` 和同一子层级 `R = Q/d` 上采用
`y = min(p, sqrt R)`。实际几何给出 `y ≤ p`、`y ≤ N` 和
`2 ≤ log R / log y ≤ 3`，因此该上筛的普通主项系数为一。带符号余项使用同一个
原生上筛系数与完整物理模数。

两个实际父行主项复用已有倒数素数平均和子层级算术权重比较。
`manuscriptWSeedMovingPairIntegral_eq_frozen` 把两个开域的积分精确化为
`ordinaryTriangle a1` 与 `ordinaryRectangle a1 a2`。非互素中心的实际补数
必须是 `N` 的素因子，固定秩乘积重数界将其全部支付进原奇异归一化预算。

`eventually_manuscriptWSeed_moving_pair_count_le_frozen` 对任意保留行给出
两项实际正计数的上界，保留上述两个普通费用和准确的带符号
`manuscriptWSeedMovingPairRemainder`。这个接口保留完整模数范围。
[移动截点与实际普通计数](../../ImbalancedChen/P5U6ManuscriptMovingPairs.lean)

六个相关模块通过严格编译，三个模块通过独立内核回放。六项公开接口类型核对通过，
传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。

## F084-S1 移动双子的短段支付与普通种子装配（2026-12-03）

两组普通双子复用同一个经典 BV 支付证明。固定完整模数 `m = dk` 后，两个原项标签
与五个大素数槽至多有 `2 * floor(1/eta)^5` 种，标记确定后筛除数 `k` 唯一。
原生上筛系数的绝对值至多一，短模数的总费用为 `O(N/log^3 N)`。统一截点和阈值
先于行掩码选定。
[共用的经典支付](../../ImbalancedChen/P5U6ManuscriptPairShort.lean)

`exists_manuscriptWSeed_moving_pair_count_le_frozen_with_long` 把短段费用与
已证的非互素中心费用各计入一半误差预算。原 `Γ7,Γ8` 的实际计数上界保留两项
冻稿积分与 `manuscriptWSeedMovingPairLong`，其中完整模数严格大于
`panModulusCutoff N D`，并使用原生上筛的原系数。
[实际移动双子的长段](../../ImbalancedChen/P5U6ManuscriptMovingPairs.lean)

`exists_manuscriptRows_lower_of_repaired_seed_with_long_remainders` 将普通基底、
四个普通双子、角区及正切换尾项接到实际未删第六行，保留原 `1/5`。
负单子长余项在正费用括号内取负号，正基底和两组普通双子长余项取正号。
角区和切换尾项仍分别接收同一物理上筛系数的 signed PP，A 线密度输入仍为 `K0`。
[实际第六行的普通种子下界](../../ImbalancedChen/P5U6ManuscriptRepairedSeed.lean)

五个相关模块通过严格编译，三个改动模块通过独立内核回放。六项公开接口类型核对
通过，传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。

## F084-S1 普通种子费用与冻稿实际增益的等式（2026-12-03）

普通 D5 开域沿原仿射墙按列切片。其积分与原角区普通积分相加，精确恢复
`ordinaryTriangle a2`。D6 的实际开矩形积分等于 `ordinaryRectangle a2 a3`。
两处都复用前轮 D7、D8 的积分换序证明，开放端点只在 Lebesgue 积分中改写。

对角区使用任意系数 `L`，实际普通种子费用满足
`cost(L) = 5 - 5*actualJ2omega + (L-K)*omegaCap*(227/50)/4*badMassLog`。
这里 `K = 6.81` 是冻稿种子常数，切换尾项继续使用冻稿 `switchCost`。
实际 A 线的 `K0 = 6.7619` 使角区差额非正。复用原 Q80 证书后，实际费用已证
不超过 `5*(1-20249/1000000)`。
[实际标量费用与冻稿函数](../../ImbalancedChen/P5U6ManuscriptSeedScalar.lean)

`exists_manuscriptRows_lower_of_frozen_seed_with_long_remainders` 将
`5 - 5*actualJ2omega` 直接用在实际第六行下界。原四条原生长模数和、两条
正计数 signed PP 输入与同系数 A 线密度界继续作为供给边。H248 四轮实际反馈、
F084 整体和 `hLower` 仍为 OPEN。
[冻稿单位下的实际第六行](../../ImbalancedChen/P5U6ManuscriptRepairedSeed.lean)

三个改动模块通过严格编译，连同原 Q80 证书共四个模块通过独立内核回放。
八项公开接口类型核对通过，传递公理只有 `propext`、`Classical.choice`、
`Quot.sound`。

## F084-S1 原 W2 七个反馈窗口的实际子计数比较（2026-12-03）

两个实际出口覆盖受支持的四个双子窗口和三个嵌套单子窗口。
在同一个 `Q` 上取实际五素数模数 `D = p₁p₂qrs`。D5+ 和 D6 保留父种子的
固定截点，D7 和 D8 保留较小素数作为移动截点，嵌套单子项保留最后加入的素数
作为截点。各实际截点均不低于子模数的 `(Q/D)^(5/11)`，子剩余对数指数至少为
`a/5`，因而原 21 项比较的素数因子及最低截点条件可由实际载体统一给出。

原比较把五倍子计数界到同一物理模数的二十一项加 `epsilon * Theta N Q {D} 1`。
先固定任意正 `epsilon`，再统一选取目标阈值。阈值适用于原行的任意删除掩码，
也适用于 D5+ 墙带缓冲后的子族。
[实际反馈子计数与二十一项比较](../../ImbalancedChen/P5U6ManuscriptFeedbackComparison.lean)

两个目标模块通过严格编译与独立内核回放，两条实际出口通过类型断言。
这两条出口、复用的嵌套指数恒等式与二十一项比较的传递公理均为
`propext`、`Classical.choice`、`Quot.sound`。

F084 的 H248 消费仍需把七个窗口的实际 `Theta_Q` 质量接到既有积分系数，并落实
带同一历史的四轮递推。原 A 线密度和真实有符号分布供应边继续保留。
本轮新增闭合冻稿公式与新增数值格均为零。

## F084-S1 七个 W2 窗口的实际 Theta 权重（2026-12-03）

以父模数 `B = p₁p₂q` 和原总层级 `Q` 取两个新素数的相对对数坐标
`u = log(r)/log(Q/B)`、`v = log(s)/log(Q/B)`。四个双子实际载体在原支持域上，
除素性及与 `N B` 互素外，次序、旧截点上限和新模数低于 `Q` 均由原支持域推出。
三个嵌套单子实际载体在 `a0 < u < cap(j)` 上，保留
`(1-u)/(16/5) ≤ v < a0`。左侧移动端点闭合，原固定截点严格。第二个新
素数顺次与 `N B r` 互素。D5+ 的新统一家族与先前墙带支付中的家族定义相同。

两条求和等式把实际五素数模数的 `Theta_Q` 和化为同一父模数的 `Theta_Q`
乘上 `1/((r-2)(s-2)(1-u-v))` 的实际有限和。两个 `p-2` 因子直接来自
原奇异级数及欧拉函数插入等式。普通双子上界与新等式共用原残余对数恒等式。
[实际载体、端点与质量等式](../../ImbalancedChen/P5U6ManuscriptFeedbackMass.lean)

两个目标模块通过严格编译和独立内核回放，四条出口类型及 D5+ 定义等式均核对
通过。五项传递公理检查仅含 `propext`、`Classical.choice`、`Quot.sound`。
实际第六行的 H248 消费仍需将这些有限和一致转到原七项积分，再接上四轮计数。
原同系数 A 线密度及 F041/F043 的真实有符号 PP 供应边保留。本轮新增冻稿公式
闭合数与新增数值格均为零。

## F084-S1 四个 W2 双子窗口的实际积分下界（2026-12-03）

`eventually_manuscriptWSeed_pair_feedback_mass_ge` 证明，对任意正 `epsilon`，
所有充分大的偶数目标、任意原行删除掩码、每个实际短种子和四个双子窗均有
`(pairCoefficient j - epsilon) * Theta_Q(B) ≤ Σ Theta_Q(B r s)`。
和式使用原受支持的实际整数载体，父子共用同一 `Q`。

求积在实际目标 `N` 的素数盒上进行，原相对坐标由伸缩系数
`ell = log(Q/B)/log N` 恢复。对 `ell ∈ [a,1]` 的有限覆盖给出统一阈值。
严格仿射内域选出的素数确实进入原载体。原闭支持线仅用 Lebesgue 零测度
补回积分，带等号的素数项仍保留在原有限和中。实际素数盒负责与 `N` 互素；
新素数小于 `q`，而 `B` 的全部素因子至少是 `q`，所以旧标记无需另外删项。
[四个实际积分下界](../../ImbalancedChen/P5U6ManuscriptFeedbackQuadrature.lean)

两个改动模块通过严格编译，连同已验收的实际质量模块共三个独立内核回放。
共同阈值的出口通过类型断言，三项传递公理核对仅含
`propext`、`Classical.choice`、`Quot.sound`。
H248 的第六行消费者仍需三个嵌套单子窗口的积分供给和四轮计数递推。
F041/F043 继续供应真实有符号 PP，必要的同系数 A 线密度继续保留。
新增冻稿公式闭合数与新增数值格均为零。

## F084-S1 七个 W2 反馈窗口的实际质量下界（2026-12-03）

三个嵌套单子窗口采用原相对对数坐标。内域为
`uStar < u < cap(j)`、`(1-u)/(16/5) < v < a0`。原整数载体仍在移动
下端点取等号，固定上截点仍严格。对 `v) 复用已验证的双子积分原函数，
得到原 `singletonLogKernel u`。两个外层端点仅在实积分中用零测度识别。
实际目标盒和父模数的互素证明与四个双子窗口共用，三个嵌套窗口还用
`v < a0 < u` 保证第二个新素数与第一个不同。

`eventually_manuscriptWSeed_singleton_feedback_mass_ge` 为三个实际窗给出
各自积分系数减任意正误差的下界。主出口
`eventually_manuscriptWSeed_feedback_mass_ge` 复用 `13/100 < lambda`
的原数值证书来支付七份求积误差。对同一个实际短种子，把七个带标签的
五素数模数 `Theta_Q` 和相加，并按原稿除以五，得到至少
`(13/100) * Theta_Q(B)`。这条出口使用一个共同的大偶数阈值。
[三个嵌套窗口和合计下界](../../ImbalancedChen/P5U6ManuscriptFeedbackQuadrature.lean)

变更模块通过严格编译和独立内核回放。双子、单子、七项合计的三个出口
通过类型断言，连同复用的数值证书共四项公理核对，仅含
`propext`、`Classical.choice`、`Quot.sound`。

H248 的第六行消费者还须将后继的实际子计数及其有限修正代回原
`Γ2`–`Γ8`，落实同一历史的四轮计数。F041/F043 的真实 signed PP
及必要的 A 线同系数密度继续保留为供应边。F084 与 `hLower` 仍开放。
本轮新增冻稿公式闭合数与新增数值格均为零。

## F084-S1 七个实际子计数代回原二十一项（2026-12-03）

`manuscriptWSeed_twentyOne_feedback_split` 把原短种子的二十一项精确拆成
实际七个正子计数及显式的带符号补集。负 `Γ2`–`Γ4` 先对原选中单子
按实际截点作 Buchstab 展开，再从每个内层素数窗口分出五素数子族。
内层剩余计数仍为正号，原固定截点下的外层补集仍为负号。正
`Γ5`–`Γ8` 的补集仍使用各自原固定或移动截点，`Γ1` 和
`Γ9`–`Γ21` 保留原计数。

`eventually_manuscriptWSeed_feedback_substitute` 对七族实际子计数使用
原总层级 `Q` 上的后继二十一项上界。子修正按实际五素数模数 `D`
计入 `epsilon * Theta_Q(D)`，与子费用共同除以五。
`eventually_manuscriptRows_lower_of_feedback_children` 将这一替换直接
代入实际 `currentChenUpsilon6` 下界，父项仍在原 `Theta_Q(B)` 与
中心预算中计费。
[原计数精确拆分和第六行出口](../../ImbalancedChen/P5U6ManuscriptFeedbackCounts.lean)

新增模块通过严格编译，新增模块和复用的子计数比较模块均通过独立内核回放。
三个出口通过类型断言。连同两条原子计数比较，五项传递公理均只含
`propext`、`Classical.choice`、`Quot.sound`。

这完成了原短种子的一次有限替换。仍需给出带符号补集与后继费用的
四轮估计，把已通过的 `13/100` 权重下界变成同一实际历史的计数增益。
F041/F043 的真实 signed PP 与必要的 A 线同系数密度仍保留。
F084 和 `hLower` 开放，本轮新增闭合冻稿公式与数值格均为零。

## F084-S1 扣除已抽取反馈后的 Γ5+ 与 Γ6 补集（2026-12-03）

`manuscriptWSeed_ordinary_feedback_remainder_eq` 证明，原一次替换留下的
`Γ5`、`Γ6` 两个实际余项恰由保留的普通双子计数与原角区计数组成。
选中的 D5+ 与 D6 子项属于原普通载体，且各自完整物理模数与目标互素。
因此可从原普通 `Theta_Q` 和中精确扣除这两族的实际五素数质量。

`exists_manuscriptWSeed_ordinary_feedback_remainder_upper` 用原普通主积分
界住补集，从主项显式扣除已抽取的实际质量。用同一五槽重数引理和经典
Bombieri–Vinogradov 估计支付短端，用原中心预算支付非互素输出。
剩余 `manuscriptWSeedOrdinaryFeedbackLong` 只在补集上求和，继续使用原
Rosser 系数、真实截点和完整模数。原角区计数单独保留。
[补集主项与同系数长余项](../../ImbalancedChen/P5U6ManuscriptFeedbackOrdinaryComplement.lean)

三个改动模块、两个已有消费者及原双子主项模块均通过严格编译和独立内核回放。
四个接口通过类型断言，连同原窗口成员定理，五项公理核对仅含
`propext`、`Classical.choice`、`Quot.sound`。

当前 H248 消费仍需 `Γ7`、`Γ8` 的移动截点补集和负单子的带符号补集，
随后才可把后继费用与同一历史的四轮计数接起来。真实 signed PP 和必要的
A 线同系数密度仍保留。F084 与 `hLower` 开放，本轮新增闭合冻稿公式和
数值格均为零。

## F084-S1 扣除已抽取反馈后的 Γ7 与 Γ8 补集（2026-12-03）

`manuscriptWSeed_moving_feedback_remainder_eq` 把实际一次替换中的
`Γ7`、`Γ8` 余项写成原有序双素数词减去已抽取的 D7、D8 子族。
保留每个词的较小素数作为移动截点。子族的五素数模数与目标互素，
其实际 `Theta_Q` 质量从原三角和矩形两个普通主项中精确扣除。

`exists_manuscriptWSeed_moving_feedback_remainder_upper` 复用原普通移动
上筛、五槽重数和经典 Bombieri–Vinogradov 估计。短模数和中心误差
合用给定的 `delta` 预算。`manuscriptWSeedMovingFeedbackLong` 只累加
保留词的原 Rosser 有符号系数，仍按完整物理模数划分长短。
`exists_manuscriptWSeed_moving_pairs_with_feedback_upper` 将该上界接回
原 `Γ7+Γ8`。如果选中子项已有实际缺陷 `J`，原父计数就按同一
`Q` 下选中子族的质量取得这份扣减。
[移动补集及原计数出口](../../ImbalancedChen/P5U6ManuscriptFeedbackMovingComplement.lean)

六个模块通过严格编译与独立内核回放。五个精确接口检查通过，七项
传递公理核对只含 `propext`、`Classical.choice`、`Quot.sound`。

三个负单子的 Buchstab 补集与同一历史的四轮实际计数仍待完成。
真实 signed PP 和必要的 A 线同系数密度仍是供给边。
F084 和 `hLower` 开放，本轮新增闭合冻稿公式与数值格均为零。

## F084-S1 负单子内层补集与普通主项差（2026-12-03）

`manuscriptWSeed_singleton_feedback_seconds_eq` 在原 `Γ2`–`Γ4`
的每个已选外层素数处核对第二素数窗口。内层保留原移动下端点和
固定严格上端点，并精确包含与完整旧前缀及 `N` 互素的第二素数。

`eventually_manuscriptWSeed_negative_feedback_inner_paid` 证明正号内层
补集只可能计到整除 `N` 的输出素数。对每个这样的输出 `n`，
五个有序素数槽都属于 `(N-n).primeFactors`。连同三个原窗口，
总量至多为 `3 * (log N / log 2)^6`，可用任意正的中心误差预算支付。
原外层补集仍取固定截点，已选外层素数仍取 `16/5` 对应的移动截点，
两项均保留负号。

`eventually_manuscriptWSeed_singleton_feedback_fibre_theta_le` 在每个
已选外层素数处给出真实内层 `Theta_Q` 质量的普通上界。原筛参数
记为 `g`，系数为 `log((11/5)/(g-1)) + epsilon`。其中对数
对应移动截点与固定截点下两项普通下筛主项的差。
[原有限拆分与两个补集估计](../../ImbalancedChen/P5U6ManuscriptFeedbackCounts.lean)

改动模块和两个直接消费者通过严格编译与独立内核回放。三个精确接口
检查通过，五条定理的传递公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

下一个计数缺口是对两类外层截点统一使用原 common-beta 下筛，并把
同系数的短余项与带符号长余项分开。四轮实际递推仍待完成。
F084 与 `hLower` 开放，本轮新增闭合冻稿公式与数值格均为零。

## F084-S1 原三个负单子补集的 common-beta 上界（2026-12-03）

`exists_manuscriptWSeed_singleton_feedback_remainder_upper` 证明
`Γ2`–`Γ4` 的实际带符号补集上界。未选外层素数使用原固定截点，
已选外层素数使用 `16/5` 对应的原 Buchstab 移动截点。两类都使用
同一个 `beta` 及各标签原有的 `Q/(Bp)`。移动截点增加的普通下筛
主项支付已抽取子族的实际 `Theta_Q` 质量。

补集上界保留原三个普通下筛积分、负号的已抽取质量、负号的同系数
长 AP 余项，以及给定的中心与短模数误差。按完整模数分割后，短端
复用三槽重数和经典 Bombieri–Vinogradov，长端继续使用原 Rosser
系数。已验收的固定截点出口仍由相同的短模数定理推出。
[实际补集上界与短长分割](../../ImbalancedChen/P5U6ManuscriptFeedbackSingletonComplement.lean)
[1106 冻结稿的短种子 Buchstab 子项](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/sieve-appendix.tex#L948)

16 个目标通过严格编译，7 个改动模块通过独立内核回放，3 个出口
通过精确类型检查。10 项传递公理核对只含 `propext`、`Classical.choice`、`Quot.sound`。

原三负项可以接入七族反馈的一次更新。后续仍须在同一历史上接通
实际子计数的前一轮缺陷，完成四轮递推。F041/F043 的真实 signed PP
与 A 线必要的同系数密度仍保留。F084 与 `hLower` 开放，本轮新增
闭合冻稿公式和数值格均为零。

## F084-S1 第六行实际计数的一次加权更新（2026-12-03）

`manuscriptWSeedFeedbackSeedCount` 在七个原标签族上求和实际
`Phi_S` 计数。每个子项使用完整新模数与原总层级 `Q`，
比较截点为 `(Q/D)^(1/S)`，`S = 11/5`。原清理计数逐项
小于等于这份比较计数。已有子二十一项比较复用同一截点许可。

`exists_manuscriptRows_lower_of_feedback_step` 将已验收的三个负项、
四个正项补集和原角区及后十三项接回实际 `currentChenUpsilon6`。
假设这七族在上一轮的真实计数已给出缺陷 `J`，则先在同一个
`Theta_Q` 和中扣除全部已选质量，再使用已验收的 `13/100`
反馈下界。在第六行原 `1/5` 单位中，更新系数为
`20249/10^6 + (13/100)*J`，带任意正误差。普通短模数误差已支付，
四项同系数长余项分别按原正负号保留。A 线同系数密度界、B 线角区
和切换项的实际 signed PP 仍在定理类型中。
[实际第六行的一次更新](../../ImbalancedChen/P5U6ManuscriptFeedbackStep.lean)

9 个模块通过严格编译和独立内核回放，3 个精确接口检查通过。
7 项传递公理核对只含 `propext`、`Classical.choice`、`Quot.sound`。

这个出口仍需要由同一实际历史提供上一轮短种子计数缺陷。
四轮递推和 F084、`hLower` 整体开放。本轮新增闭合冻稿公式和数值格均为零。

## F084-S1 实际行密度的第一步 Buchstab 与普通主项（2026-12-03）

`manuscriptRawDensity_eq_buchstab_upper` 在原无预筛载体上，将实际行密度展开为
同一保留树上第一批上筛子项的带符号和。相对原余量
`D = Q/(p₁p₂)` 的普通下筛密度，每个子项的改进恰为普通上筛密度与实际
上筛分支密度之差，权重为 `1/(q-1)`，普通上筛余量为 `D/q`。
`manuscriptWSeedPrimes_eq_filter` 将真子项中的短种子片与已取得 W 动作许可的
原载体双向对应，保留目标互素、严格端点和 `11/5` 种子阈值。

复用原实际 Rosser 密度在 `[2,5]` 上的一致收敛，支付每行普通主项
`4 * L(s) / R`。在倒 totient 平均中保留短种子和补集的全部有符号改进。
`eventually_manuscriptRawDensity_ge_H248_of_buchstab_gain` 将原密度供应条件
缩到实际子项改进须达到 H248 的加权增量。原误差预算由普通主项与增量各用一半。
[实际密度与条件出口](../../ImbalancedChen/P5U6ManuscriptBuchstabDensity.lean)

两个变更的 Lean 模块通过严格编译与独立内核回放，七个审计出口仅依赖
`propext`、`Classical.choice`、`Quot.sound`。

目前仍需由原 W1/W2 反馈及后续递推构造实际保留策略并达到这条改进界。
短种子以外的改进仍带原符号。H248 的表端点与积分证书继续作为目标数值使用。
F041/F043 仍供应同一物理系数的独立长模数 signed PP；F084 与 S1
`hLower` 仍为 OPEN。

## F084-S1 实际长和的稳定盒分解（2026-12-03）

`manuscriptU6Suppliers_of_pairPolicy_long` 在同一原第六行 `pairPolicy` 上
用已有的有限 cap 检验推出实际粗支撑，并复用经典 BV 支付一半 signed PP
预算。原始密度和长模数和使用同一有限策略，长端使用余下的一半预算。
出口直接供应现有 `eventually_manuscript_Upsilon6_ge_S1`。原策略的
H248 加权行密度、有限 cap 许可及同策略的长模数解析下界仍待供应。

`exists_manuscriptRows_atom_reserves` 先于选行选盒固定共同细宽
`σ = e * precision² / 2`。给定原策略层级距原行物理层级至少 `2e`，
细盒取整总共至多支付 `e`，留下原中程分组所需的 `e`。当
`precision ≤ ζ/4` 时，同一局部尺度比也满足第三组的小因子预算。
这两条界接入现有三因子定理。原策略在保留行上提供该统一层级余量仍待完成。
[细盒与附着参数](../../ImbalancedChen/P5U6ManuscriptSelectedAtom.lean)

两个变更模块及中间卷积模块均通过严格编译和独立内核回放。Lean 已核对新增 U6
出口能经原八组计数接到 S1 表示定理。两项新出口的传递公理仅为
`propext`、`Classical.choice`、`Quot.sound`。

`manuscriptLongPrimeSum_stable_cells` 把同一个实际长模数和精确写成稳定标签的
有限和，加没有稳定代表的原项，再减去行掩码删去的原项。所有项保留原始符号、
完整物理模数截点和 primitive 差值。由实际 `153/256` 粗支撑选定统一细度后，
`manuscriptLongIndex_wall_of_unrepresented` 将没有稳定代表的原项定位到原仿射墙带。

`manuscriptLongStableCell_eq_convolution` 把任一有实际稳定代表的原始纤维直接
接到三组卷积。同一纤维的实际保留索引与剪裁后的严格降序素数盒双向对应。
原粗槽析因数、带符号 Rosser 权重及完整模数测试保持一致。
[有限重排与实际卷积](../../ImbalancedChen/P5U6ManuscriptLongAtoms.lean)

两个变更的 Lean 模块通过严格编译和独立内核回放，七个出口的传递公理仅为
`propext`、`Classical.choice`、`Quot.sound`。

同一实际策略的加权 H248 密度仍待供应。墙带和删行的有符号余项仍须在长模数
估计中支付。F041/F043 的解析输入继续使用同一物理系数；F084 和 S1
`hLower` 仍为 OPEN。

## F084-S1 稳定第六行盒的实际带符号卷积（2026-12-03）

`manuscriptMarkedAtom_long_convolution` 将单个稳定细盒的实际长模数贡献精确展开为
三组卷积。槽位保留原标记和粗素数载体。对剪裁后的盒排序并去除重复素因子，
归一化分母仍是原粗槽的重复标签析因数。共同 Rosser 权重由实际原系数的符号
选择，小因子全部附着到第三组，测试在附着后的完整模数上执行。

`manuscriptAtom_group_bounds` 与 `manuscriptAtom_attached_group_bounds` 给出三组的
系数绝对值界 1。前两组使用原端点乘积，第三组的端点乘积只乘原共同
`L = N^ε`。三组重排和端点余量由已验证的
`manuscriptRows_pairPolicy_attached_atom` 供应。
[卷积恒等式与支撑界](../../ImbalancedChen/P5U6ManuscriptAtomConvolution.lean)

两个变更的 Lean 模块通过严格编译与独立内核回放。七个出口的传递公理均只有
`propext`、`Classical.choice`、`Quot.sound`。本轮闭合单盒重排，无新增完整冻稿公式。

余下的有限步骤是把实际长和分配到全体稳定盒及删去的行、墙带部分，保留被删项的
有符号余项。已有的加权密度预算可用于密度损失。实际 W 反馈的加权 H248 密度
仍待供应。F041/F043 的输入仍是对同一实际物理系数、完整模数截点及原 primitive
差值的长模数带符号界。F084 和 S1 `hLower` 仍为 OPEN。

## F084-S1 原标记行边界与整盒析因数（2026-12-03）

在同一有限 cap 方案下，素数带的四个端点和原残余截点现在与前缀策略墙放在
同一个检验中。远离这些墙时，盒内原标记行的入场决定和实际粗系数一致。
混合盒质量也计入标记行入场改变的情形，仍由一个固定细网格同时支付所有可能秩。
[带原行掩码的整盒证明](../../ImbalancedChen/P5U6ManuscriptWholeAtom.lean)

在远离边界的已接纳盒中，两标记标签彼此不同，也与全部粗槽标签不同。
`manuscriptMarkedAtom_rough_multiplicity` 证明整盒的原析因数恰是粗槽析因数。
`exists_manuscriptRows_boundary_loss_le` 在原倒 totient 加权密度上支付删去边界行的
损失，预算为任给的 `reserve * 𝔖(N) / log N`，对各行实际 lower policy 一致。
[边界行密度预算](../../ImbalancedChen/P5U6ManuscriptPhysical.lean#L460)

九个相关模块通过严格编译和独立内核回放，八个抽查出口的传递公理均只有
`propext`、`Classical.choice`、`Quot.sound`。

仍需把这些整盒结论用于实际三组卷积，完成共同 beta 的长模数张量恒等式。
实际 W 反馈的加权 H248 密度和 `manuscriptLongPrimeSum` 的解析下界仍待供应。
F084 和 S1 `hLower` 为 OPEN。

## F084-S1 原标记盒的粗系数与墙带误差（2026-12-03）

从已接纳的原标记素数对开始，继续运行同一个有限 cap 方案。后续粗格查找与
立方检验包含两个标记坐标和继承 cap。原策略各检验的有限仿射墙用于实际保留词。
在固定细盒内，若代表词远离这些墙，原标记载体上各粗词的保留决定与 Möbius
系数相同。[原前缀与墙带](../../ImbalancedChen/P5OriginalStartsRoundingWalls.lean#L899)

同一细盒内两个合格标记词的粗系数若有差异，必存在墙带内的见证。其加权质量
按实际素数的倒 totient 权重计入，乘共同小素数 Euler 因子后，在同一个足够细的
网格上同时支付全部可能秩的 `reserve * 𝔖(N) / log N`。任一发生差异的盒含有
非零保留见证，原 `153/256` 粗支撑及公共 `ε²` 截点给出粗秩上界
`ceil((153/256) / ε²)`。[精确系数及全部秩的误差界](../../ImbalancedChen/P5U6ManuscriptWholeAtom.lean#L268)

五个相关模块通过严格编译和独立内核回放。八个抽查出口的传递公理均只有
`propext`、`Classical.choice`、`Quot.sound`。

本轮墙带误差针对同一原标记载体上的策略取舍。原标记载体边界进入整盒张量、
实际 W 反馈给出的加权 H248 密度，以及 `manuscriptLongPrimeSum` 的解析下界
仍待供应。F084 和 S1 `hLower` 为 OPEN。

## F084-S1 实际第六项共用一对 beta 权重（2026-12-03）

实际第六项的密度投影、有限计数、有符号余项和三因子支撑现在使用同一
`w = N^(ε²)` 与 `L = N^ε`。`manuscriptRows_beta_eq_mask` 证明将原标记
乘积并入目标掩码时，两套 Rosser 权重及其小因子支撑逐项相同。
原行依赖的附着余量引理仍可用于原先的行内估计。
[物理系数与投影](../../ImbalancedChen/P5U6ManuscriptPhysical.lean)

实际细盒宽度使用 `ε²` 给粗素数槽数设上界。公共小因子支付 `q₀ ε`，
附着后仍满足原四条严格中程尺寸界。经典 BV 支付证明在新系数上已经重编。
`manuscriptLongPrimeSum_eq_common_beta` 用保留粗词的长度奇偶选择同一对
权重，并在乘上小因子后的完整模数上判断原长短截点。
[长模数精确重排](../../ImbalancedChen/P5U6ManuscriptClassicalRange.lean)

七个相关模块通过严格编译和独立内核回放，八个抽查出口的传递公理均只有
`propext`、`Classical.choice`、`Quot.sound`。

整盒取舍的一致性与实际 W 反馈的加权 H248 密度仍待证明。
长模数的解析下界由 F041/F043 提供，精确对象为 `manuscriptLongPrimeSum`。
本轮闭合的是公共附着前提，F084 和 S1 `hLower` 仍为 OPEN。

## F084-S1 小 Rosser 因子附着后的四条尺寸界（2026-12-03）

`manuscriptRows_pairPolicy_attached_atom` 从原第六行的实际活跃系数提取
小因子及保留粗词。整盒共用小因子支撑上界 `N^(ε/2)`，实际小因子仅附着于
第三组。原所选槽分支和全词回退分别复用 `selectedPair_monomials` 与
`twoFactorRepair_monomials`。槽位分配依原盒端点和 `A` 计算。

`cover` 是底数 `N` 的覆盖指数，`D = x^(q₀ cover)` 使用完整局部尺度 `x`。
在原行 cap、端点宽度及 `q₀ ε/2 ≤ ζ/2` 的余量下，恢复 `U = A x^ζ`、
取中程参数 `ζ/2000` 后，原四条严格尺寸界同时成立。谱因子保留为 `N^(7/32)`。
[Lean 源码](../../ImbalancedChen/P5U6ManuscriptSelectedAtom.lean#L163)

五个相关模块通过严格编译和独立内核回放。新出口、两条复用定理及八组计数
出口的传递公理均只有 `propext`、`Classical.choice`、`Quot.sound`。

长模数项仍须接入整盒带符号系数恒等式。统一的小因子尺寸界已给出，整盒的共同
beta 权重许可和实际 W 反馈产生的加权 H248 密度仍待供应。F041/F043 的估计
继续以同系数的 `manuscriptLongPrimeSum` 为输入目标。F084、S1 的 `hLower`
及完整冻结公式均未在本轮闭合。

## F084-S1 实际第六项的附着支撑与粗素数槽（2026-12-03）

`manuscriptRows_buffered_root` 使用已经付费的五条原行边界墙带。给定壁宽
`width`，取 `0 < e ≤ 1/1000` 和 `2e ≤ width`。在同一保留行上，
原物理层级减去 `2e` 的根层级仍在 `[1/2, 153/256]` 内，并满足全平方、
选中平方及首个附加粗素数门。严格编译和内核回放通过，接口检查将根层级和
首个粗素数门直接用于同一行的实际粗支撑。后续 W 选择的有限策略仍须证明
其完整轨迹符合所用层级余量。

对原第六行的大、小标记素数和实际 `pairPolicy`，保留粗词的乘积在给定
行层级 `λ` 内。若该行余量是 `R`、附着精度是 `ε`，完整有效模数的指数
至多为 `λ + Rε`。此界使用该行实际的 Rosser 因子。
[实际支撑](../../ImbalancedChen/P5U6ManuscriptAdmission.lean)

每个附加粗素数的指数至少为 `2aε²`。细盒定宽可在选取粗词前使用
`(λ - log_N(p₁p₂))/(2aε²) + 3`，其中加三来自两个标记槽和原有
端点宽度余量。所选槽分支与全词回退均按原盒端点分配。
[原细盒分配](../../ImbalancedChen/P5U6ManuscriptSelectedAtom.lean)

只有两个标记素数及小附着因子的活跃模数至多为 `N^(2/5)`，对固定
`B` 最终落在 `floor(N^(1/2)/(log N)^B)` 内。超过该截点的每个标记项
都提取出同系数的非平凡粗因子。
[经典范围与原长模数和](../../ImbalancedChen/P5U6ManuscriptClassicalRange.lean)

六个相关模块通过严格编译和独立内核回放，四个出口的传递公理均只有
`propext`、`Classical.choice`、`Quot.sound`。

实际加权 H248 行密度仍需原 W 计数和反馈的策略供应。长模数的整盒带符号
张量与小因子第三组的余量条件仍待接入，之后由 F041/F043 供应实际解析估计。
F084 完整物理下界及 S1 终端仍为 OPEN。

## F084 原第六项进入增强种子状态（2026-12-02）

原素数对通过目标互素性排除了第一素数带下墙、cap 切换墙和余量截止墙的等号。
首个 lower Buchstab 子项已由实际素数载体接入 typed graph，保留原总层级、
所选素数、全平方及所选平方条件，且子节点的 seed 比较截止满足
`(R-z)/(11/5) ≤ z < a_s`。增强带标记计数的种子和动作估计、22 个实际锚点、
同系数支撑与有符号 PP 仍待供应。
[证明与核验记录](20261202-s1-c-budget/README.md#f084-entrance-into-the-actual-enhanced-seed-family)

## F084-S1 原第六项的物理计数接入（2026-12-02）

同一小筛精度在原第六项的全余量范围内控制投影损失。原截止域的素数对及同一掩码
已进入实际 `Y6` 下筛比较，证明复用活跃模数的素数修正估计和既有调和端点
`30193/10000`。第六项的条件性计数出口为
`eventually_manuscript_Upsilon6_ge_S1`。

`adopted_floor_le_from_reduced_anchors_on_Icc` 将已有的 22 锚点缩约接到
整个 `[2,5]` 的表值比较，包含 cutoff 接点和末接点。
原始行密度、预留小因子后同策略粗支撑以及同系数有符号 PP 仍待供应。
完整冻结 F084、F089 和 S1 `hLower` 仍待闭合。
[证明与核验记录](20261202-s1-c-budget/README.md#f084-physical-sixth-count-and-scalar-h248-license)

## F089-S1 普通起点和第二起点第三层积分（2026-12-02）

`original_grouped_ordinary_factor_endpoint` 证明原普通起点覆盖保存的
`3 * savedL1 + savedL2 + ordinaryStartChange - removedH248`。
`three_div_32_le_lowerGainFullThreeIntegral_second` 证明实际 `I3(h_s) ≥ 3/32`。
积分证明严格核验 210 页、4,833 个历史格及 14,749 个积分片，端点通过独立内核回放。
原第六项新增实际余量的分支截止条件、前缀平方界与非增强普通项的逐格下界。
全矩形上原 cap 化为 `v(t)`，原 `L6` 的表值积分已有可积性、严格域及精确 Fubini 公式。
普通项与 H248 表的 401 个原子分开积分。S1 已在同一个采用表值的积分上证明
`30193/10000` 下界，保留两份原预留的保存端点预算为 `1.946203535637107…`。
实际素数对调和和的极限和原 cutoff 筛计数载体接入均已给出。冻结数值下端点、
原 H248 的实际下筛许可与同系数有符号 `Y6` 估计仍待供应。
原冻结 F089 的六积分高精度端点、实际有符号根账本及 S1 的 `hLower` 仍待闭合。
[证明与核验记录](20261202-s1-c-budget/README.md)

## F089 原完整起点基线进入实际物理系数（2026-12-02，历史增量）

**已闭合一个必要祖先：原普通根＋原六项完整历史积分＋同 rho 原恢复项，
共同供给同一对实际物理下筛系数。原 F089 的完整 C_K0、S1 的 hLower 仍为 OPEN。**

新增 `P5OriginalLowerGainRawLimit`、`P5OriginalLowerGainBaseline`、
`P5OriginalLowerSourceCommonPhysical`、`P5OriginalLowerSourceFullBaseline`。
主出口 `exists_originalLowerSource_full_baseline_physical` 对相同的实际系数同时给出
完整六项下界与 S1 只计 I3(h_s) 及既有恢复证书的较弱下界，还提供 minorant、
单位系数界与严格支撑。beta、有限策略参数、舍入与最终 N 阈值依既有一致性次序选取。

已验收的第三／第四层逼近和六项 N 极限保持复用；
`P5OriginalLowerGainFullLimit` 仅增三条非负推论。
三份旧依赖只修正 proof elaboration/linter，58 个公开声明头、定义与结构正文均不变。
本轮六个直接目标严格编译通过，十个类型实例及传递公理检查通过，14 个不同模块独立内核回放通过。
最终实际 type/proof 声明图含 19,186 个项目／Goldbach 声明、586 个模块；
336 个项目模块源码全部绑定，其中 119 个生成模块同时匹配既有 F073 源码和对象证书。

预算排程已缩小到候选 I3(h_s) ≥ 3/32：在实际原根项定向供应齐备并保留两份原预算时，
既有恢复下界可使保存端点预算为 1.9463409398482818 > 1.946。
**3/32 尚未得到数值积分证明；此数值比较不是 hLower。**
实际原第六项 L6/Y6、负费用覆盖、完整有符号账本和同系数 signed PP 仍须供应。

原 F089 严格保留用户校准式：
C_K0 = C11 + P + (B_ord - H_rem + Σ(r=3..5)(3 I_r(a_s)+I_r(h_s)) + T_hs)/4，
K0 = 6.7619。S1 b=3/4 的较弱消费者单独记录，不替换原公式。
本轮新增原冻结公式闭合 **0**、S1 终端闭合 **0**、新增数值格 **0**；
实际闭合必要祖先 **1**。

详见 [完整数学结果与三个终端边界](20261202-s1-c-baseline/README.md)、
[验收与源码证据](20261202-s1-c-baseline/receipt.json)、
[精确预算审计](20261202-s1-c-budget/README.md)。


## F089 完整历史积分与同 rho 原恢复项（2026-12-02，当前增量）

新增 P5OriginalLowerGainFullLimit：原三种 gain kernel 的绝对可积性、两个起点六项积分的共同去 cutoff，以及允许给定任意正 rho 上界的同一有限 m/e/rho 逼近。起点、全历史 parent cap、3+1 权重和策略先于 N 的次序保持；已有第三/第四层 cap 逼近与六个固定策略 N 极限直接复用。

新增 P5OriginalLowerGainFullRestore：先从原 sourceBank_common_history 固定 rho_H，再选 rho≤rho_H 的六积分策略，随后在同一个 Th、同一个 originalLowerSourceTable、同一个 rho 上连接原恢复项。原 sourceRestoreIntegral_bound 的 5900940623085383187303/2^80 直接进入最终联合 N 极限消费者，恢复只计一次。两起点 cutoff≤1/100 的条件也已在出口中暴露。

原 1106 数值包的整体 SHA256 与十个相关 MANIFEST 成员核对通过。已恢复原 M1600 producer、两份共享引擎与选定记录，确认原第二实现保留贡献的共同正支撑，并重建 a_s 8,911 / h_s 29,652 个历史框；这些是源/几何审计，不计为 Lean 数值格验收。原 gzip witness 不在发布包中，原六积分 floors 的内核认证仍待接入。

两个新模块与必要 P4AActualSquaredGapDecay proof-syntax 同步均严格编译、逐个独立内核重放通过；十个公开出口字面类型和传递公理检查通过，只用标准三公理。实际类型/证明依赖分开记录，证明值已消费同一历史与原恢复证书。

**新增完整 F 公式闭合数为 0；新唯一六积分 Lean 数值格覆盖数为 0。F089、实际 C_K0 基线及 F090 的该输入仍 OPEN。** 仍只保留用户校准的三个终端检查。详见[完整历史与同 rho 结果](20261202-locked-f089-full-limit.md)及[原 M1600 输入与审计](20261202-f089-original-m1600/README.md)。

## F089 共同紧域积分与原 B_ord 下界（2026-12-02，前轮增量）

仍只保留用户校准后的三个终端检查。新增 P5OriginalLowerGainCompactLimit
把完整原 parent history 的六项固定正 cutoff 积分接到同一有限 m/e/rho，
保留 3+1 权重并在选定策略后消费既有 N 极限。第三/第四层 cap 逼近和
六项固定策略极限没有重写。去 cutoff 与原六套数值证书的实际适用性仍待完成。

新增 P5OriginalOrdinaryStartBound.original_ordinaryStartChange_le_Bord，
无前提地证明原 B_ord 的实际 thirdTailLowerFactor 表达式支付现有
ordinaryStartChange 下端点。原预算、负号和归一化不变；前轮 H_rem
上界直接复用。最后同步已有 P1FourthNearOneKernel 的 proof-only
兼容修复，使当前源字节与实际编译供应者一致，所有定义和类型保持。

两个新目标与依赖修复严格编译、六个公开出口的精确类型/标准三公理检查、
三个目标独立内核回放均通过。**新增完整 F 公式闭合数为 0；F089、
实际 C_K0 基线及其对 F090 的供应仍 OPEN。**
本轮没有新增六积分数值证书格覆盖，也没有声称原缺失 Python 脚本已复跑。
详见[本轮结果与三个终端 delta](20261202-locked-f089-compact-bord.md)。

## F089 原始 H_rem 整段上界（2026-12-02，前轮增量）

严格保留校准后的 F089 三个终端检查。本轮只补第二项中的实际原始
H_rem 上界：`P5OriginalRemovedH248Bound.original_removedH248_integral_le`
无前提地证明完整区间 [25/224,19/125] 上的原 H248 积分不超过既有
`removedH248`。原 60 个分片、原表值、原上端点、负号及外部四分之一
均保持。逐项对数上界经内核核验，合计仍在原上端点之内。

完整目标严格编译、精确类型及依赖公理审计、独立目标内核回放全部通过，
只出现标准三公理。已有第三/第四层逼近和六项固定策略 N 极限均未改写。
**F089 与对 F090 的实际基线供应仍 OPEN；新增完整 F 闭合数为 0。**
六积分原数值证书的实际适用性、原 B_ord 预算及最终 C_K0 组合仍待完成。
详见[原始 H_rem 结果与回执](20261202-locked-f089-removed-h248.md)。


## F089 原始基线校准与前轮连接（2026-12-02，历史记录）

F089 只按三个终端检查验收：① 六项积分适用于已认证的完整原始共同历史、继承父 cap 与原数值证书；② 与 C11、P、B_ord、H_rem、T_hs 的组合保持原符号、预算与极限次序；③ 严格建立 K0=6.7619 的原始 C_K0 基线后交给 F090。正式组合复用 `P5OriginalCoefficientArithmetic.directAtK0`，不新增终端算术包装。

本轮只新增 `P5OriginalLowerGainIdealSuccessors`：完整原第四/第五层合法掩码的双侧 cap 夹逼、由严格支撑自动得到的正容差，以及同一实际有限表序列的三层 cap 共同点态收敛和实际父层第四历史余量。已有第三层证明、六项固定策略 N 极限及 grouped 出口原样复用。严格编译、8 个出口的传递公理检查及独立目标内核回放均通过；只出现标准三公理。

**F089 保持 OPEN，新增完整 F 闭合数为 0。** 点态 cap 收敛尚未完成原六项数值证书与共同加权积分的连接；完整 B_ord/H_rem 解析对应与实际 C_K0 基线仍须完成。详见[三项终端核验与本轮证据](20261202-locked-f089-original-baseline-history.md)。

## 历史验收状态（2026-12-01）

以下保留 2026-12-01 的历史状态；本轮 F089 校准及验收边界以上节和对应回执为准。

- **F073 全量数值与实际积分已验收**：98,668 个唯一编号全部覆盖，pending 为 0；43,157 个共享对数参数与 555 个共享 CDF 参数已完成。内核证明 `5900940623085383187303 ≤ sourceRestoreTotal`，并经 `sourceRestoreTotal_sound` 得到 `5900940623085383187303 / 2^80 ≤` 实际 sourceBank 恢复积分。详见 [全量结果](f073/20261201-full-result.md)。
- **F075 实际 sourceBank 恢复策略的模数、rounding loss、直接物理密度与计数入口已接通**：原实际策略和 frozen levels 保持；同一物理系数的 pointwise minorant、绝对值界、任意小绝对密度损失及严格 `299/500` 支撑由直接供应者给出。恢复后 `3U1+U2` 计数式保留同一实际 signed sharp errors。六个模块严格编译、逐个独立重放及 41 条不同声明的公理审计通过。详见 [本轮结果与边界](f075/20261201-restored-rounding-result.md)。
- **完整恢复增益已进入实际计数，经典与均值修正已支付**：`exists_sourceBank_restored_certified_raw_gain` 与 `exists_sourceBank_restored_certified_physical_density` 将原 F073 精确分子接入相同旧策略和实际物理系数。最终 `exists_sourceBank_restored_certified_count_beyond_classical` 给出旧起点密度加认证增益的 `3U1+U2` 下界，剩下同一个实际 rounded rho 的两个 singleton PP 尾项。七个目标/直接 provider 严格编译与独立重放、35 条公理审计通过；未重跑 F073 数值证书。详见 [最新增量与验收](f075/20261201-certified-starts-result.md)。
- **实际光滑尾项与认证计数已接通**：明确构造一个 C∞ 素数权重，支付原 sharp tail 的上端 collar 与下端 `ceil(2*N^(1-kappa_0))` 截断；保持同一个 `compiledTailModuli`、同一个实际 rounded rho、中心 N、完整 q 和精确互素均值。`exists_sourceBank_restored_certified_smoothed_count` 将完整 F073 增益接入保留两个实际 smooth PP 项的 `3U1+U2` 不等式，原参数顺序和严格 `299/500` 支撑不变。
- **W 整盒辅助层级已验证**：`P2OriginalLowerBoxAuxiliary` 在原有理 `boxOfCode` 上证明闭盒 Gamma 的精确最小值、物理 lambda 与辅助 ell 的原二分选择、tent/W 各项余量及统一 mesh 阈值。该结果尚未实例化完整 W-inclusive policy 或其 factorization/distribution 许可。
- **本轮验收**：29 个模块严格编译、29 次独立重放、53 个声明公理审计通过；只用标准三公理，复用 F073 Final。主线 B 的已验收除数幂次供应者按准确字节复用，不展开 Weil/completion。详见 [最新光滑计数与辅助层级结果](f075/20261201-smoothed-starts-result.md)。
- **独立义务仍开放**：F072 W 分支完整许可及原始旧策略/基底密度；F043 同一个实际 rounded rho 的 smooth PP 小量和真实 smooth-family/SW 许可；完整 F075、hstarts、hLower 和主线 C 不据此宣布关闭。本轮新增完整锁定公式关闭数为 0，完成的是实际局部供应者与消费者。
- **前序发布已完成**：用户授权的 F073 两个原提交以完整文件树相同的新提交 `788adf38`、`d6624404` 发布；F075 模数成果已发布为 `cc699907`，rounding/物理密度/count 为 `7ae87d29`，认证增益与经典 PP 尾项为 `a1015665`。本轮以 `a1015665` 为基底继续追加。历史文档中“等待推送授权”的状态已被后续明确授权及成功发布取代。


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


## F073: exact source slab volumes and directed layer/log estimates

- Frozen source sv:restoration-density / sv:slab-volume, lower-fourth-restoration-slanted-20261009.tex at b09e5791235ea2249ebc100db9d728251b276efa. The CDF is a genuine Lebesgue set integral over the open Cartesian box clipped by a weighted linear sum; it is not defined as the numerical polynomial.
- `e1156496576005e544fb865174b18a75031f1a78`: P5OriginalRestoreSlabVolume.lean. Reuses integral_fin_succ and integral_fin_zero. cdf_succ derives the actual slice equality, with measurable indicator and compact-support integrability. cdf_eq_diff proves the finite-difference positive-power volume identity in every positive dimension by induction, integrating max(s-w*x,0)^p using intervalIntegral.integral_comp_sub_mul and integral_pow; cdf_eq_volume identifies the actual real measure. Task job_e2c29bec2024417b88a738c8109859ff exit 0, strict compile 4.747s, independent leanchecker 4.503s, total 11.750s, peak RSS 3206684672 bytes. Both exported target declarations audited. Blob df48c0c34041bbba46d5db6f44a7da5d98429ef7 matches remote.
- `eba1b41f50f526d26286249a3e397549ef672db2`: P5OriginalRestoreM800Volume.lean. restoreDiff_eq_poly groups all sixteen finite differences at widths (w,w,w,3w) into coefficients (1,-3,3,-2,3,-3,1). m800_cdf instantiates the genuine grid and weighted fourth cube. m800Region_volume derives the exact layer volume from CDF subtraction, using affinePrimeWall_volume_zero to remove the actual strict internal wall. restorePoly_scale and m800Region_volume_scaled give literal source denominator 72*D'^4 at width D'/800. No hypothetical volume identity remains. Task job_a2b5cad7c6594fdd8d9381cd7fb5f627 exit 0, strict compile 6.647s, independent replay 6.104s, total 17.781s, peak RSS 6842372096 bytes. Five target declarations audited. Blob 8506b288acf1dc3f849042991beac83ba9b3f86a matches remote.
- `c8005d0a7ecd1c5cfce4796c0df8ad9b6a728ecd`: P5OriginalRestoreLayerLower.lean. m800_layer_integral_lower proves the literal first-interval pointwise lower kernel times actual clipped-layer real volume bounds the true integral; s_j<=s derived from the upper slab endpoint and fourth-coordinate upper endpoint. Uses thirdTail_lowerFactor_monotone and suzukiContinuousLowerFactor_firstInterval_eq rather than recreating a sieve-factor proof. Actual kernel integrability follows from continuousOn_primeTupleMinusProfile and integrableOn_logPrimeBox_test_cube. Residual range and positive cube premises are already supplied by sourceBank_row/m800_region_legal but the eight concrete layer instantiation still needs assembly. restoreLogFloor_sound proves the exact eight-term natural-integer quotient sum divided by 2^112 is a lower bound for log(a/b-1) for b>0, 2b<a, reusing log_enclosed_by_odd_series and Nat.cast_div_le. Task job_22f6738ae6bb4bb39d0e98b6e5f765b2 exit 0, strict compile 8.505s, independent replay 6.527s, total 20.011s, peak RSS 6882639872 bytes. Both target declarations audited. Blob 15ea576f6b288899f02a78432554d790ed687973 matches remote.
- All nine audited target declarations only propext, Classical.choice, Quot.sound. Pinned Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Targeted cached compilation, independent module replay and source hash checks; no full repository CI or complete transitive source audit. Intermediate elaboration/linter failures corrected, not counted as passes.
- New whole locked formula closures: 0. The exact geometric volume formula and local analytic/numeric log estimate are proved, but do not yet assert the full eight-layer integral assembly, final floor F_j, or the complete 98668-box aggregate in Lean. Next consume sourceBank_row, exact layer endpoints and affine wall nullness to sum eight layer estimates; connect literal integer F_j formula (Q=2^80) and verify aggregate 5900940623085383187303/2^80. The previously independently replayed Python total is distinct evidence. Complete old W branch license, full original start policy and corrected physical F075/same-rho F043 remain. No A/B/dev/dashboard changes.


## F073: actual eight-layer integer floor consumer and aggregate soundness

- Frozen source: lower-fourth-restoration-slanted-20261009.tex at b09e5791235ea2249ebc100db9d728251b276efa. The eight equal affine subdivisions retain the identical actual selected box cap, not eight alternative policies. No old whole-box gain is added to the new slab gain.
- `d5549204fb50079c4c0a2b1ccc6eeb9ab89c905e`: P5OriginalRestoreLayerSum.lean. sourceBank_eight_layer_integral proves the exact integral identity on the actual clipped source box and its eight open layers, using sourceBank_row, sourceBank_common_history, m800_region_legal, disjointness, affinePrimeWall_volume_zero, integrability of the real kernel and integral_biUnion_finset. restoreLayerFloor_sound proves the literal integer quotient F_j at Q=2^80 from restoreLogFloor_sound, m800_layer_integral_lower and Nat.cast_div_le, with the exact original scales w=139776 and D'=111820800; coordinate bindings explicit at this stage. Job job_1e6e8d536bec4a2f83bd4088dbc02a5c exit 0, strict compile 7.211s, independent leanchecker 6.223s, total 18.240s peak RSS 6872584192 bytes; two target declarations audited. Blob 8de4713835a9de73b10d17e2f63a3f26b579fc56 matches remote.
- `4bbf93827d64df6e21cb81e7407c1df5acdb5451`: P5OriginalRestoreIntegerSource.lean. Exact rational identities u3Units_eq, capUnits_eq, a0Units_eq/a1Units_eq, edgeUnits_eq, polyUnits_real connect original integer common denominator 13977600 to actual sourceBank, qCap and qA0/qA1. The selected mask is winningCode of the verified actual rational generator, not an arbitrary independent row. The natural A/B/V/P are defined from its scaled coordinates; nonnegativity of the signed volume difference follows from the verified true volume formula, permitting Int.toNat without truncation error. sourceLayerF_sound discharges all coordinate premises of restoreLayerFloor_sound, sourceBoxFloor_sound sums the eight actual layers, sourceRestoreTotal_sound proves the aggregate computed by the literal source integer floor sum is a lower bound for the actual sum of F073 integrals. No free per-layer numeric premise remains. Fix during verification: explicitly parenthesize each upper-slot summand (box i+1), since Lean's sum binder precedence otherwise makes the +1 apply outside the sum. This was a source candidate bug caught by the exact rational identity, not an accepted certificate or a changed manuscript. Final job job_3e4e9ff049b14e0cacac6831fa62ae28 exit 0, strict compile 11.975s, independent replay 6.360s, total 23.237s peak RSS 6879576064 bytes. Seven target declarations audited. Blob 1b1c2ec444728ce4716e86ba49fcefc46a89a90f verified identical to remote (reconstructed byte-exact from recorded command and patches while source export was queued).
- All nine audited target declarations depend only on propext, Classical.choice, Quot.sound. Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. Targeted cached builds and independent module replay only; no full CI or complete transitive source audit. Earlier failed attempts not counted as passes. No new axiom, sorry, admit, native_decide, unsafe. No changes to A/B/dev/dashboard.
- New whole locked formula closures: 0. The full source floor sum is now mathematically linked to the actual restored integral, but its concrete evaluation in Lean is not yet proven. Next task: kernel-check sourceRestoreTotal >= 5900940623085383187303 (or exact equality) without native_decide. Use an efficient integer-only streaming enumeration/chunk certificates and prove equality or lower-bound transfer to the existing rational sourceBank/winningCode; avoid unfolding the enormous Finset by defeq. Python replay is not Lean evidence. Old whole-box alternative was numerically dominated in the prior independent replay; no need to add it to a slab-only lower estimate. Complete original old policy including W license, corrected F075 physical rounding and same-rho F043 remain open.


## F073: exact integer-only grid stream and first concrete kernel chunks

- `05ef8290d1c0e001f4c3792cd3d8c0bda9f310c6`: P5OriginalRestoreIntegerEval.lean. Reuses capUnits_eq, u3Units_eq, a0Units_eq, a1Units_eq and winningCode_max; fullUnits_eq/selectedUnits_eq identify the literal scaled gates, intMasks_eq proves exact equality with eligibleMasks, fastCap_eq identifies the maximum integer cap with the selected rational generator's cap even for ties, intHistory_eq identifies the old history gate, fastBoxFloor_eq proves the exact original sourceBoxFloor on retained boxes and zero otherwise. sourceRestoreTotal_integer changes the filtered actual source bank to an integer-only sum on sourceGrid. No unverified row input. Task job_f4c03e586d8242afbcda9c1ece8af032 exit 0, strict compile 6.150s, independent replay 6.353s, total 17.138s, peak RSS 6841888768 bytes; four target declarations audited. Source blob 2d403beb8607466dc034ec9467a41018f7b55746 matches remote.
- `0c18eb912673591ce6b86ce463320a5e0a322a63`: P5OriginalRestoreStream.lean proves sourceRestoreTotal_stream: sourceRestoreTotal = fastChunk 39 121, four nested Ico sums over the literal decreasing grid. Pairwise disjointness of subgrids follows from distinct fixed coordinates, and gridRange sum decomposition is proved with variable endpoints, avoiding large finite set reduction. fastChunk_add and fastChunk_single permit independent consecutive outer-index certificates. Strict build job_125d213fdf2d41589cb686068a47b483 exit 0, 5.838s; independent replay job_89de12ef495349a689adb4c835d69285 exit 0, 6.678s, three targets' axiom audit; job additionally evaluated and kernel-proved one concrete positive box. Blob c27065707b8f0caa0ee61fbc9f0c659cc45f086a matches remote.
- `dede008660be1392af051e4189ebb96d05961c7c`: P5OriginalRestoreChunkChecks.lean. Ordinary kernel decide (not native_decide): firstNonzeroBoxFloor proves fastBoxFloor ![81,80,78,77] = 9047688793770; initialFourOuterChunk proves fastChunk 39 43 = 0; firstNonzeroInnerChunk proves the complete 42-index inner sum over l in Ico 36 78 at i=81,j=80,k=78 is 9047688793770. The initial outer range contains 35 grid tuples; the positive inner chunk contains 42, including the sample box; no claim that Lean verified the first nonzero position over the entire stream. Separate integer scan of prefix found i=81 as first nonzero outer index, but that minimality remains a numerical observation, not a kernel theorem. Task job_a0fdd14e1a8a4c90a26a978e440e0a49 exit 0, strict compile 9.899s, independent replay 8.475s, total 22.967s peak RSS 6987161600 bytes; three target declarations audited. Blob d7b2bcd87e84604d8652deab8b9c1125918ced46 matches remote.
- All ten audited target declarations only propext, Classical.choice, Quot.sound. No new axiom, sorry, admit, native_decide, unsafe. Targeted cached build and independent module replay; not full CI/transitive source audit. Pinned Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. No changes to A/B/dev/dashboard.
- Whole locked formula closures: 0. The transfer from the computable integer stream to the true analytic restoration sum is now verified; the full integer sum 5900940623085383187303 is NOT kernel-certified. Direct finite-set decide works on small chunks but is not yet demonstrated at the full million-box scale. Next: optimize the hot eight-mask and third-envelope loops (explicit fixed finite sums/max and precomputation with proven equivalence), or prove a verified selected-row-only lower bound from the independent exact witness and nonnegative sum, without rechecking rejected boxes. Benchmark nontrivial larger chunks before committing a full-scale proof. Complete original W policy license, physical F075 and same-rho F043 remain open.


## F073: sparse selected-box lower bound and 128-box concrete certificate

- Recomputed independent integer scan of the source rules locally: 98,668 positive selected rows and exact total 5900940623085383187303; elapsed 15.481s. This is computational cross-check/selection data, not Lean proof of the full total. Packed code = 2097152*i+16384*j+128*k+l; selected high-floor witnesses are sorted and checked in Lean, and no rank/maximality of the chosen subset is claimed.
- `64176e41a051a842798e5b0fbe953e5ed0db6e65`: P5OriginalRestoreSparse.lean proves the packed decoder injective (encode_decodeRestoreCode), exact grid membership from explicit coordinate checks (validRestoreCode_mem), linear strictly-increasing list check implies nodup, and sparseRestoreFloor_le by List.sum_toFinset, Finset.sum_image and Finset.sum_le_sum_of_subset of the actual sourceGrid. All omitted floors are natural nonnegative values; no rejected-box evaluation or duplicate credit. Task job_b3b53c93c88d4604ba1f190afca48a96 exit 0, strict compile 5.276s, independent replay 6.147s, total 16.396s peak RSS 6845407232 bytes; three target declarations audited. Blob 88728a004018235b057b15be67b63c04ff3a9d23 matches remote.
- `c03c00b642645519d1ea64e4d13e6220a8d6088b`: P5OriginalRestoreSparseChecks.lean certifies 16 actual distinct high-floor boxes and exact sum 3419924127109507272, yielding restoreSparse16_bound. Task job_25fd9de6effe4902b01148501abe447a exit 0, strict compile 8.477s, independent replay 7.205s, total 20.603s peak RSS 7012962304 bytes. Blob f21ee2f902bd9ae34e6aeb161364aa0db098ed12 matches remote.
- `23f881e421e63cec407192cbd4538b04752e7d01`: P5OriginalRestoreSparse128.lean certifies 128 actual distinct high-floor boxes (contains the 16-box subset; do NOT add the bounds), exact sum 26938512760482003441, restoreSparse128_bound : 26938512760482003441 <= sourceRestoreTotal. Task job_71c64cd4974346aa89cf1fd3ad68ea7a exit 0, strict compile 33.535s, independent replay 17.461s, total 55.839s peak RSS 8300871680 bytes. Blob d82d901355ed8e32d0f18fb3098556a246a8f5c3 matches remote. All concrete checks use ordinary decide, not native_decide. The latter certified lower numerator is about 0.4565% of the required 5900940623085383187303. This is an actual aggregate lower bound but not the full numeric certificate.
- All nine targeted audited statements only propext, Classical.choice, Quot.sound (some fewer). Lean 4.33.0-rc1 / Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. No new axioms or forbidden shortcuts; targeted cached compilation and independent module replay, no full CI or complete transitive source audit. New whole locked formula closures: 0. Measured direct kernel reduction of 128 positive rows is already 33.535s compile /17.461s replay; blindly scaling the same evaluator to 98,668 is impractical at this rate. Next target a proved cheaper per-row evaluator using supplied selected cap and clip endpoints, exact integer mask max check and fixed closed arithmetic rather than repeatedly reducing Finset cap and U3 operations inside every layer. Then certify disjoint chunks of all selected rows with the sparse lower-bound transfer. Do not count overlapping sample sets twice; no claim of full sourceRestoreTotal_bound. W license / complete original old policy, F075 rounding and F043 remain open. A/B/dev/dashboard unchanged.


## F073: prepared scalar certificate and repeated-parameter diagnosis

- `f473d40d55d91670cff42c11b9a57703fdf992e2`: P5OriginalRestorePrepared.lean. PreparedRestore records packed grid code, exact maximum cap, two clipped endpoints and claimed integer floor. preparedCheck checks the original integer history/cap/clipping/floor identities once per row; preparedCheck_sound proves equality to fastBoxFloor (positive cap implies a nonempty eligible mask set). preparedTotal_eq_sparse and preparedTotal_le transfer the sum of checked integer numerals to the actual sourceRestoreTotal, using existing sparse membership/nonduplication checks. Final job job_2fa65284362d48e88c1143e9349778be exit 0, strict compile 5.026s, independent replay 6.533s, total 16.476s peak RSS 6845427712 bytes; three targets audited. Blob de0c41c8ac8a1290af0eaea4982f022dda75cb56 matches remote.
- `6221b5e523b96dc8766b77b249d0d131d072b468`: exact 128-row prepared benchmark source archived at docs/dev/benchmarks/P5OriginalRestorePrepared128.lean (compiled as ImbalancedChen.P5OriginalRestorePrepared128 in the worker, not an additional active proof obligation). Same prior 128 boxes, exact subtotal 26938512760482003441. Final job job_5efc94d102c647a0b29c033a0720add1 exit 0, strict compile 30.324s, independent replay 16.972s, total 52.077s peak RSS 8202113024 bytes; three benchmark targets audited. Blob 8265fa3aecb4acd5bf44121adeda1a3e4a2f1e8c matches remote. An initial check passed but numeral sum hit default recursion limit; fixed local limit and reran entire file.
- `03acb95cc716fdfbd8e0a08dac50b261502cb17c`: P5OriginalRestoreScalarCheck.lean. scalarMaskSum_eq, scalarCap_eq, scalarFull_eq, scalarSelected_eq prove explicit four-slot arithmetic exactly equals the existing finite-set integer gates. scalarWinner_eq proves the explicit max of scores for masks 8..15 (zero for an ineligible mask) equals fastCap including the empty-set branch. U3 is supplied and checked once; scalarPreparedCheck_sound and scalarPreparedTotal_le consume the existing prepared/sparse soundness theorems. Strict compile job_b6e5cb2a43734c2d88cb6ec6aacf73e6 exit 0, 6.014s; independent replay and seven targets audited in job_e7388154231544c4aa254a73cff9ecbb, replay 6.273s. Blob 51c2b51762f4aacf26d7b2045b4bb1bf4e6677a0 matches remote.
- `041ff72fd83c219aee9920aafc6a5ed6503f819b`: P5OriginalRestoreScalar128.lean checks the SAME 128 rows, with supplied U3, cap, endpoints and floor. Exact total 26938512760482003441, same lower bound, no new distinct boxes credited. Job job_e7388154231544c4aa254a73cff9ecbb exit 0 (includes scalar checker replay/audit), scalar benchmark strict compile 28.033s, independent replay 15.904s, total combined 59.961s peak RSS 8101347328 bytes; three benchmark targets audited. Blob 2f53d39a1a0111209b515a68e2e5b2c1a5d04b1c matches remote. Prior direct sparse benchmark 33.535s/17.461s. Scalar compile improvement about 16.4%, not sufficient for the full 98,668-box job. All sixteen target audits only standard propext, Classical.choice, Quot.sound or fewer; no forbidden shortcuts. No full CI/transitive source audit. Shared single-running worker queue, own fixed-floor unrolling candidate job_65f74829e01a45048cb19d69a111f4be canceled before execution, no source/proof credit. No other task canceled.
- Important diagnostic independent integer scan (not a Lean certificate): exact grid and original masks yield 98668 retained boxes / 789344 layers. Only 43157 distinct integer (a,b) log arguments and 555 distinct CDF evaluation arguments; 40 distinct U3 values, 15689 distinct (i,j,k) retained triples, 36 distinct selected caps. In 98057 of 98668 selected boxes, the selected cap is the maximum over all eight cap candidates even without eligibility filtering; the remaining 611 require the real gate rejection checks. This identifies repeated expensive arithmetic, not a new numerical inequality or a replacement original policy. Next prioritize a verified lookup/parameter-reuse certificate for logfloor and polyUnits: check each distinct (a,b,L) and (x,T(x)) once and prove each actual layer consumes the matching entries; avoid recomputing eight powers and divisions across repeated parameters. Also use actual chosen-mask eligibility plus an all-candidate upper certificate where possible, retain full rejection checks for the 611 exceptions. Benchmark a new disjoint multirow chunk, then transfer complete sum using sparseRestoreFloor_le. Do not count the same 128 sample again.
- Whole locked formula closures: 0. Still only 128-box aggregate lower numerator 26938512760482003441, not target 5900940623085383187303. W license / complete original old policy, physical F075 and same-rho F043 open. A/B/dev/dashboard unchanged.


## F073: shared checked lookup trees and 640 distinct certified boxes

- `17ff7c8e3cbadac58aff363894d402b8b32e41eb`: P5OriginalRestoreCache.lean. RestoreCache.get_sound proves that any returned leaf equals the specified exact arithmetic function when the finite tree has passed its leaf checks; no ordering assumption is needed for soundness. cachedFloor_le checks matching (a,b) log and two CDF keys and returns zero if a key is missing. cachedPreparedFloor_le, cachedPreparedCheck_sound and cachedPreparedTotal_le_sparse transfer actual row floors to the existing sparse total; sparseRestoreFloor_append permits combining previously certified blocks without recomputing their floors. Final job job_2e8f7e1f81864fe69a9aa601c184e02b exit 0, strict compile 6.280s, independent replay 6.222s, total 17.341s peak RSS 6846103552 bytes. Seven target declarations audited. Blob b22e7ce62708d09b96722cf12e43dc49c3764397 matches remote.
- `891c386bab7bfa7f6e9bd7ff059e7b6646d4ef1b`: docs/dev/gen_restore_cached512.py is the exact independent integer witness generator (run from repository root, writes ImbalancedChen/P5OriginalRestoreCached512.lean). Selects 512 high-floor codes strictly after old max 234582956; 37245 positive candidates in that interval, new min 234582957 and max 251326765, all checked by Lean. Generates balanced lookup trees with 1529 distinct log pairs and 49 CDF arguments for 4096 layers. Python 5.405s, not itself proof. Blob 25a4d0bedd6464913652ff8be7a5bed9c34595b1 matches remote.
- `7b0116071015f9001326279a0d8a6e0f3efba6a3`: P5OriginalRestoreCached512.lean. Separate ordinary kernel-reduction checks (decide +kernel, not native_decide) verify every shared log/CDF leaf once, four disjoint 128-row chunks, exact numeral sum 86201450873844587671, and sorted/valid combined codes against the old 128. cached640_bound : 113139963634326591112 <= sourceRestoreTotal, combines with scalar128_value via preparedTotal_eq_sparse and sparseRestoreFloor_append, not by adding two unrelated lower bounds on the same total. Final job job_84aee2a2d5a649d49ff2621bedf7d4f4 exit 0, strict compile 56.537s, independent replay 48.088s, total 114.981s including generator/audit, peak RSS 8395558912 bytes; six targets audited. Blob 77182f27bc09c782ad2ba7e943efa340b2aa0569 matches remote; source 187736 bytes. All thirteen target audits only propext, Classical.choice, Quot.sound or fewer. No new axioms, forbidden shortcuts, full CI or full transitive source audit. Only new 512 rows credited; old 128 reused.
- Measured 640 distinct certified rows, lower numerator 113139963634326591112 (about 1.9173% of 5900940623085383187303). Cache+kernel proof verifies four times as many new rows as the old 128 benchmark in about twice its compile time, although samples and tactics differ, and replay still costs 48.088s. Next: factor global shared log/CDF certificates into bounded chunks; transfer each disjoint code block without repeating shared leaf checks, and combine checked sorted code lists. Further optimize repeated U3 triple and gate arithmetic if measured necessary. Full 98,668-box bound remains OPEN. New whole locked formula closures: 0. W license / full original old policy, F075, same-rho F043 still outstanding. A/B/dev/dashboard unchanged.


## F073 full-bank automatic verification: canonical ID freeze and production checkpoint

User explicitly replaced sample-driven progress with full-bank automation. The initial legacy proof is the existing 640 distinct codes and numerator 113139963634326591112; the earlier 595-row merge candidate failed its closed-list kernel reduction and is NOT credited. No repeated per-row analytic proof.

- Shape factorization: commits 6bde8a797fcae12d11df187f37c87af552875668 and 410a9008a3516ace07d069b8a0ba3b6fdd392981 prove shapePreFloor_div (Nat.div_div_eq_div_mul), shared shape prequotient, and independently sound shape shards. P5OriginalRestoreShape.lean blob 81d0e7093622d61839d739ef6dd0732a86ef3e0d. Batch proof bdc375e45cd8f3e226ef95d208aa629c16e6e979 (P5OriginalRestoreBatch.lean blob 4a337a464064323e21f96d11aa6d505196d7e040) verifies sorted canonical interval append, old/new partition sum, RestoreBatch.append and finish. Sharded proof 6711f310808df3e1975e24f46f3ea995da362632 (P5OriginalRestoreSharded.lean blob 31bff2273ba502d2b00c51abdf31a209d27097ad) proves indexed shape shard lookup and transfer to original sparseRestoreFloor. Job job_6f5738688ab84a9e82ef3e4ea888c560 exit 0, three module kernel replays and 12 audited declarations only propext/Classical.choice/Quot.sound or fewer. All 555 exact CDF leaves verified by globalRestoreCDF_check, commit 5f318b134ee3ab5f8c08dc6445abee7283a4d7b6, blob 5513916c75497307b463dc7039c0fe940c8b0a64, job job_8226e1ec7b8548f09a691b39149d6558's CDF module strict build 7.177s, replay 6.855s, audit pass; later separate candidate in that job failed so not accepted.
- Canonical generator/runner and fixed data: 5ccc05d4a4f7d4689277e3b3144aacc693710d96 (generator blob 65c65e9d2ac947995aab7a40722e6c0bc37a6da0, runner blob 93c5b1d473a188d674dc5c32ac847ad749df52ea, ID archive and initial set difference, manifest), af14d0391f4a6e38cc447a2f14652b892f8ad465 (global log/CDF witness TSV archives), 1accdc35136daf1d0a4e5af742b0a03125e625fb (reproduction/acceptance README). Directory docs/dev/f073/. 98,668 canonical codes, initially 98,028 pending, 43,157 distinct log keys partitioned into 22 shards including the imported legacy 1529-key cache, 555 CDF keys, 11,743 shapes partitioned into 46 shards. Full numerator 5900940623085383187303 independently recomputed, NOT a full Lean proof. All six uncompressed data hashes are pinned in manifest; separate worker regenerated matching hashes. Generation source/plan and receipts in /workspace/mainline-c-starts-beta-20261130/f073-auto. Runner reconstructs coverage from receipt-valid canonical interval union and set difference, not a progress cursor; source, olean, provider/toolchain and dependency receipt hashes; strict compilation, standard-axiom audit, independent leanchecker required. No proof of coverage based on Python replay.
- Earlier runner job job_b88c305ba8a744e2b0ccddeea42a9863 verified Log001..004 and Shape000..004 before Shape005 hit kernel memory; receipts preserved. Monolithic Bench1024 and Bench2048 attempts failed memory and timeout respectively. Bounded proof generation uses 128-row subproofs and 32-leaf shape subproofs, retains byte-identical all log shards and first five shape sources. Final strict run job_9de65662ad0d453ea4acf71f8310fd23 exit 0, 382.547s total, peak 10168815616 bytes. Bench512 31.564s compile +28.229s replay =8.56288 rows/s; Bench1024 55.668+52.545=9.46282 rows/s; Bench2048 115.080+98.517=9.58815 rows/s. Bench4096 not yet run; do not claim measured optimum. Benchmarks overlap and are not added separately.
- Production and global table continuation job_36681550c2614ca8b122599e6f0b1ce4 exit 0, 135.214s total peak 14261710848 bytes. Block000 imported Bench2048 rather than recomputing its rows, 5.234s compile +6.098s replay. Canonical first 2048 new codes distinct from legacy 640. Log005..010 all strict+replay+axiom audited; Shape005 fixed by 32-leaf splitting, 33.395s compile +32.368s replay. State-only recovery run at job end reproduced all 20 generated receipts and same state: 2688 verified production/legacy IDs, 95980 remaining, 22009 of 43157 log keys (including 1529 legacy), 1536 of 11743 shapes, 555/555 CDF. Production+legacy numerator bookkeeping 177529443198058519352; not yet a new combined sourceRestoreTotal theorem. All accepted receipts exclude sorryAx/new axioms, no native_decide. All failed module attempts rejected. No full CI/transitive audit, no A/B/dev/dashboard changes.
- Next exact task: Bench4096 now has certified dependencies, then choose measured feasible throughput, preserve already certified prefix (if changing outer grouping import larger verified benchmark rather than recheck). Continue remaining global log/shape and canonical blocks via the same runner, then compile/audit/replay generated Final.sourceRestoreTotal_bound and sourceRestoreIntegral_bound using existing sourceRestoreTotal_sound. No further sample-based progress. Full locked formula closures remain 0; F072 W permission / F075 physical coefficient and rounding / F043 same-rho matching stay separate. 


## F073 full-bank checkpoint 002: complete global logarithm certification

- Continued existing receipt-validated DAG without regenerating or rechecking accepted numerical leaves. Job job_fb108076dd8145c3b5a90db9a66c44aa verified Log000 (alias of the legacy 1529-key proof) and Log011..021 (21148 new log pairs). All 22 global log shards now have matching verified receipts: 43157/43157 distinct pairs, including the legacy proof exactly once. CDF remains 555/555; shape cache remains 1536/11743. Strict compilation, standard-axiom audits and independent leanchecker replay required for each accepted shard. The same job's Bench4096 timed out at strict compilation after 540s; whole job exit 1, runtime 541.819s, peak RSS 14692487168 bytes. No receipt or numerical credit for the failed benchmark. Its concurrent log workload differs from the earlier smaller benchmark conditions; do not claim a universal optimum. For production retain the already verified 2048-row grouping (9.58815 new rows/s measured, best completed benchmark), with 128-row inner subproofs and 32-leaf shape checks. Candidate benchmark-reuse generator patch not applied or committed, since Bench4096 did not pass.
- A genuine joint checkpoint theorem now connects the existing 640 legacy rows and the first 2048 new canonical rows to the actual integral, not just Python bookkeeping. Pinned prefix Block000 ends at packed code 192276928; all 640 legacy rows are strictly later and verified by the tail range check. RestoreBatch.append and RestoreBatch.finish combine these without recomputing their numeric floors, omitting all other rows. Initial checkpoint candidate job_2a3e4f650cca48018d4524a57d6217da failed only strict lint on a redundant change tactic. After removing it, job_212e53355c8d4838a4f7f01e18eecbb6 exit 0, strict build 8.021s, independent replay 8.053s, peak RSS 7089831936 bytes. Six named target audits depend only on propext/Classical.choice/Quot.sound or fewer. f073Checkpoint_total_bound : 177529443198058519352 <= sourceRestoreTotal; f073Checkpoint_integral_bound uses sourceRestoreTotal_sound with the same denominator 2^80 and actual sourceBank integrals. 2688 distinct verified production/legacy IDs, remaining 95980. No newly certified row in this round (global log supplier closure plus strict aggregate proof); no overlapping benchmark credit.
- Commit a175b1b123652bb16cbb389cd0c33d167df1605a archives byte-exact checkpoint proof docs/dev/f073/checkpoints/Checkpoint002.lean (blob 957d0012a72c923dded8137dd65ce84546bd8dfe, compiled as ImbalancedChen.F073Auto.Checkpoint002 in the generated workspace) and 32 validated generated-module receipts/state in docs/dev/f073/checkpoints/20261201-fullbank-002.json (blob 14901c910d2987e859542c0df61fa5611d6c4a16). Rebuild using committed deterministic generator and existing pinned providers; receipts are evidence, not substitute for missing proof artifacts. State-only recovery confirmed all global log keys and production prefix. No new axioms, no sorry/admit/native_decide/unsafe, no full repository CI or transitive source audit. Mainline A/B/dev/dashboard unchanged.
- Next execute production DAG directly with 2048-row blocks, starting Block001 (all shape dependencies 000..005 already verified), and remaining shape shards; no rerun of Bench4096 or completed log shards. Keep F072 W permission / F075 physical coefficient and rounding / F043 same-rho outside numerical DAG. Whole locked formula closures remain 0: target sourceRestoreTotal_bound 5900940623085383187303 and actual complete integral bound still OPEN.


## F073 full-bank checkpoint 003: production blocks 001–003

- Recovered 32 verified module receipts before execution. Job job_6fb7ac109aaa479c930f176defa266dc completed exit 0, runtime 525.563s (runner elapsed 521.618s), peak aggregate RSS 17594310656 bytes. Exactly six additional generated modules verified: Shape006 (40.135s compile/31.649s independent replay), Shape007 (35.932/36.977s), Shape008 (37.842/37.706s), Block001 (119.651/101.456s, 2037 new +11 legacy), Block002 (114.726/102.169s, 2035 new +13 legacy), Block003 (116.164/107.166s, 2027 new +21 legacy). No repeated log/CDF certification or benchmark; same 2048-row production grouping and 128-row inner proof limits. Total 38 receipt-valid generated modules. Global log 43157/43157, CDF 555/555, shared shapes 2304/11743. All accepted receipts require strict compile, axiom audit, independent leanchecker and matching artifact/dependency hashes.
- Canonical consecutive production prefix Block000..003 covers 8192 archive rows through code 202877881, of which 8147 are nonlegacy and 45 legacy; remaining 595 legacy rows strictly later than the prefix. New nonoverlapping rows this round 6099; distinct overall verified IDs 8787, pending 89881. Current certified numerator 524225991414264747015, with no double counting of legacy or overlapping benchmarks. Job job_b2be60bd45bc4ce196fad5eab398382a exit 0, strict compile 8.662s, independent kernel replay 9.397s, total 19.196s, peak 7239856128 bytes. f073Checkpoint003_total_bound : 524225991414264747015 <= sourceRestoreTotal and f073Checkpoint003_integral_bound connect the exact same numeric lower bound divided by 2^80 to the actual restored source-bank integral via sourceRestoreTotal_sound. Six audited declarations depend only on standard propext, Classical.choice, Quot.sound or fewer. Checkpoint proof and receipt state archived in commit 590d07c65c5c161e3ea5cb6f351866fba24d02a1, docs/dev/f073/checkpoints/Checkpoint003.lean (verified source blob b111ea414397facf2b2eb4bd840fa3515fa9c469) and 20261201-fullbank-003.json (blob 6698987a273540911304d54f11d4c18293f51db7). No additional axioms or forbidden shortcuts, no full CI or transitive source audit. A/B/dev/dashboard unchanged.
- Next production continuation Block004 onward and required remaining shape shards, using the same runner/receipts and complete canonical ID archive. Full locked formula closures remain 0: complete numerator 5900940623085383187303 not yet kernel-certified; separate F072 W permission, F075 physical coefficients/rounding, F043 same-rho obligations remain open.


## F073 full-bank checkpoint 004: production blocks 004–005

- Recovered 38 verified module receipts. Job job_908e137f4b604b2e8d44a9cad8fdf992 exit 0, wall runtime 415.617s (runner 412.840s), peak aggregate RSS 17821364224 bytes. Six additional generated modules verified: Shape009 (42.008s compile/41.324s independent replay), Shape010 (42.648/41.798s), Shape011 (47.824/46.548s), Shape012 (54.796/52.587s), Block004 (116.007/104.487s, 2027 new +21 legacy), Block005 (115.292/108.148s, 2045 new +3 legacy). Block006 not executed within this invocation's scheduling budget, not a proof failure. All original log/CDF and earlier shape proofs reused. Same canonical grouping and subproof granularity. 44 verified generated-module receipts; shared shapes 3328/11743, global log 43157/43157 and CDF 555/555.
- Canonical prefix Block000..005 covers 12288 rows through packed code 207120954, with 12219 nonlegacy and 69 legacy; the 571 other legacy rows remain strictly later. New distinct verified rows 4072, overall 12859, pending 85809. Actual combined certified numerator 790146326765457837230. Checkpoint job job_08d135139e4942c38a55c7ef9c654ec6 exit 0, strict compilation 9.288s, independent replay 9.894s, total 20.657s, peak RSS 7320453120 bytes. f073Checkpoint004_total_bound and f073Checkpoint004_integral_bound prove the corresponding lower bound on sourceRestoreTotal and actual source-bank integral divided by 2^80. Six audited declarations use only standard propext, Classical.choice, Quot.sound or fewer. Commit e440ab76e5909847a86b9c7d89769b5d1af60759 archives docs/dev/f073/checkpoints/Checkpoint004.lean (blob ed1b84d2e3ecd20819d94f75cc8683415769cb94) and 20261201-fullbank-004.json (blob 897dd8956ca2cccb9e647af8e5982931d47a1b4c), verified against local hashes. No full CI/transitive source audit; no changes to A/B/dev/dashboard.
- Continue production from Block006 and necessary remaining shape shards, not benchmarks or old rows. Full locked formula closures remain 0; full F073 numerator target 5900940623085383187303 still open. Independent F072 W permission, F075 physical coefficient/rounding, F043 same-rho obligations remain separate and open.
