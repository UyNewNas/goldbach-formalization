# F086 原子义务蓝图 v1 · 实际终端、Fallback、H248 递归输入审计（设计阶段）

基线 1730adde7a57a5685db24824219ec4654f743d9f。接续同目录 v1 主表和 v1-input-audit，不替换原编号。只做设计、来源追溯、输入审核；未提交 Lean 代码或编译任务。Q1=是否还可拆；Q2=所有直接输入和传递证明依赖是否已核实。以下每行是候选单断言/检查，参数族实例不是重复开发任务；除纯有理数诊断外，尚未得到完整 exact-type/value-DAG/对象回执的行一律 Q2=UNKNOWN，不能 READY。复合行继续拆，特别是 E09 的动作族和 P/A 的谱/Brun 内部证明。

## 0. 两个真实根的边界与预算

冻结正文 manuscript-body.tex blob d529bea2ecfcc74d64fc1664ac770a3becaa7c79, 884–905：同一正四前缀 partition，switched Kω((1−S4)/z)/z 与合法 ordinary 4(1−H248(max(2,L/w)))/L 的最小；全部 full/selected squares；priority 替换 parent，重叠候选不相加。正文 1270–1308 的最终目标含 same-mask refinement 和两个独立误差。S1 是空掩码，不自动关闭原冻结端点。原始支持端点以实际整数 selector 为准，连续测度零边界也不能在算术计数中随意删除。

历史 OriginalCountIntegral (b417d4701707b1919219e387e450d6bf5a5e32aa) 先选择 beta，再接受同 beta 的 jointAP。P5OriginalS1GroupedCount (72989939053c14bfb16ff467907c59e4ede27384) 实际消费者需要 ∀δ>0 的 (savedU1011+2δ)H_N 联合上界，并推出 973/500=1.946（不是旧候选 1.955）。P5OriginalS1SixthBudget 定义 root 负 U1011/4，包含两次 baselineReserve；其 s1BaselineWithSixth_floor 精确值 5338343873005115758217118463356263710275424013 / 2742952509978644604793778369418231808000000000。
因此在其余系数、3/32 增益、slantedRestoration、六项下界 30193/10000、两份 reserve 及真实 hUpper 全部成立的条件下，仅 F086 的可增成本严格小于
558288586673357288425756468384611907424013 / 685738127494661151198444592354557952000000000
≈0.0008141425484288883，仍可维持现有 1.946 严格下界；这是精确有理数减法的设计诊断，非已编译 root theorem，非授权修改 savedU1011，亦不是原 F086 的余量。原保存值约 0.6756870343810306。L03 必须由真实 root 消费者核实其他供应及预算后再决定是否可作 S1 variant。

|ID|单一输出|直接输入及核验点|
|---|---|---|
|L03.1|历史 S1 根目标精确值|eventually_D12_ge_S1_of_grouped_suppliers，973/500|
|L03.2|六项实际下界的取值|ManuscriptU6Suppliers；eventually_manuscript_Upsilon6_ge_S1；30193/10000；真实对象未知|
|L03.3|完整其余七组系数身份|hstarts,h34,h5,h6,h7,h8,h9 的 exact types；不能把算术常数当 count proof|
|L03.4|基线两项 reserve 都保留|baselineReserve；hbridge；grouped count 的 δ=4B/10 与 signed 权重|
|L03.5|上述有理差值恒等式|s1BaselineWithSixth_floor；负项 /4；有理计算已核，Lean 声明未验|
|L03.6|允许替换预算的严格不等式|L03.2–5；真实 hUpper；S1 根类型；不能擅自放宽|
|L04.1|固定证书参数 n、eta、policy|D13 的证书身份；原 n48≠自动 Lean Grid 48；固定 K0|
|L04.2|实际共同 beta 见证|D01/D02、P02、P04；所有约束用同一 epsilon、nu；不同存在见证不可相拼|
|L04.3|正确全称化终端|对任意 δ，允许 n/eta 等按误差选取且先于 N；若固定一个证书需证明 endpoint 对应该固定 n,eta|
|L05.1|普通密度误差单侧付款|D02,D06,D11,D12；相同 epsilon 和实际 prime count|
|L05.2|fallback 主项误差付款|F08–F11；同一个 Q,rho|
|L05.3|fallback signedAP 付款|F12；C*N/log³N；singularSeries 下界|
|L05.4|普通 jointAP 或 HB sum 付款|P16.3；同 beta；H_N；fixed wall reserve 单独计入|
|L05.5|计数前端剩余 reserve|P01/F07 原小输出、centre、primitive mean 付款，不重复计入|
|L05.6|最终误差和≤δ|L05.1–5；原 δ/4 仅用于其历史定理恰当的四项拆法，不可直接覆盖不同 HB 路线|
|R01.1|实际主项量纲一致|HBCount 的 primePrefix.card*jointDensity；D02；PNT；H_N=S*N/log²N；或历史 NativeReduction trueLi 证明，二选一并审实际 consumer|
|R01.2|实际 ordinary signed 量一致|历史 jointAP 定义、HBCount 的 exact complex real sum；需要等式或独立上界，不能默认为同一表达式|
|R01.3|实际 fallback 项一致|fallbackTuples, U11Adaptive.weight, F07/F13；E=False，same policy|
|R01.4|保存端点有向不等式|D16，或真实增强 E12；原 savedU1011|
|R01.5|同一参数组计数合并|R01.1–4,L05.6,L06；单次加法与乘法|
|R03.1|全 δ 量词向 grouped root 传递|L04.3,R01.5；saved+δ≤saved+2δ 因 H_N≥0；真实 proof edge|

## 1. Fallback F 支：不重新发明历史计数

源 P5ZU1011OriginalFallbackPositive a555dac2cb58eec86ad28cda870ae371141caae5；OriginalFallbackMass 8bb94ece6a837d030d78f1fab8adfdd6af4e4600；其依赖 P5U6ManuscriptSwitchedPositive 与 NonunitRoughUniformCore。实际 compact policy 的 Q 与 rho 始终为 attachedUpperModuli/attachedUpperCoefficient 1 thirdPrefixRho precision policy id。

|ID|单一输出|直接输入及核验点|
|---|---|---|
|F01.1|实际 receiver ↦ cofactor|weight/card、chenSiftedQuotientPrimeSource、fullPrefix>0、N−prime divisible；原 strict Br<N|
|F01.2|cofactor 满足 rough cutoff|原筛条件、z=t.1.2；unit r=1；不能加不存在的 squarefree 条件|
|F01.3|注入且 N−Br prime|F01.1–2；原正计数|
|F02.1|prime word product=Br|四标记槽、r.primeFactorsList、r>0；重复因子保留|
|F02.2|实际 word 注入|四标记位置、尾因子乘积恢复 r；排序不替代标记|
|F03.1|所有 word 槽下界 N^a|jointSelector、cofactor roughness；a=417/5000|
|F03.2|rank≤11|Br<N，N>1，a>0；12a>1；unit tail|
|F03.3|实际 rankWeight 支撑|rank_support，labelledPrimeTuples k N，marked positions|
|F03.4|rankWeight 取值 0 或 1|F02.2；定义，不能把其他标签重数删掉|
|F04.1|rank_product_sum|F02.1–2,F03；finite bijection；mass 和 prime indicator 可各实例化|
|F04.2|fallback_count_le_product|F01.3,F04.1；∑k<12|
|F05.1|compact policy 参数合法|e≤1/384，precision>0，precision≤2e；h,m，真实 A 声明类型未知|
|F05.2|实际 prime majorant 许可|F05.1；真实 Q,rho support；不能借另一系数的 density|
|F06.1|小输出付款|F03,F05；eventually_marked_switch_auxiliary_costs 中该项|
|F06.2|coprime/centre 付款|同上；primitive mean，实际 N−product；与 F06.1 独立|
|F06.3|12 秩 reserve 求和|F06.1–2；原 ε/12 与最终 epsilon，检查实际 proof body|
|F07.1|计数上界按秩展开|F04.2,F05.2,F06.3；p5z_labelledPrimeMass_le_distance_main_add_errors|
|F07.2|mass 与 signedAP 精确汇总|F04.1；OriginalFallbackPositive.mass/signedAP；eventually_count_le_compact_upper|
|F08.1|B=fullPrefix≥1|G02,G10；槽 prime|
|F08.2|z=p2>1 且 z≥N^a|G02；slot_rpow|
|F08.3|X=N/B≤N 且 z≤X|F08.1–2；coordinate_bounds；2≤logX/logz|
|F08.4|logz=v2 logN|N>1,z>1；coordinates 定义|
|F08.5|logX/logz=(1−sum v)/v2|subproduct_log,F08.1,4；所有分母非零|
|F08.6|Buchstab argument≥2|实际 v0≤d, v1/v2/v3≤h；正 v2|
|F08.7|Buchstab argument≤100|v2≥a、X≤N；F08.3–5|
|F08.8|uniform roughCount 定理匹配|roughCount_uniform_buchstab u0=2, upper=100, tau>0，large z；包括 unit；共享输入 X18|
|F08.9|实际 cofactor.card≤roughCount X z|filter_subset；原 cofactor 定义|
|F08.10|将 rough relative bound 化为上界|F08.8–9；ω≥0,≤1，M>0|
|F08.11|1/B≤1/φ(B)|φ>0,φ≤B；F08.1；非负分子|
|F08.12|逐行 normalized cofactor 上界|F08.4–11；τ/a，原 eventually_cofactor_bound|
|F09.1|零标签唯一 owner 指示|G04,G05；hstep；chosenTag=0|
|F09.2|实际 fallback filter 求和恒等式|F09.1,G11；ite_div,zero_div；避免 broad simp|
|F09.3|实际 switched kernel 连续|continuousOn_canonical_switched_compactBox；K0，ω；原闭盒|
|F09.4|逐零标签 cell 的混合门槛极限|F09.3,D08,cutGates；同一固定域|
|F09.5|有限 cell 极限相加|F09.4，Finset；不重做 PNT|
|F09.6|真实 primebox mass 到 Fallback limit|F09.2,G11,F09.5；必要时 D07 两域拆分|
|F10.1|actual fallback prefix mass≤C|G10；all joint 的四素数盒上界；不能直接用 ordinary-only lemma|
|F10.2|选择 τ=δ a/(2KC)>0|F10.1，K>0,δ>0,C>0|
|F10.3|逐行不等式相加|F08.12,F10.2；乘 K≥0；保留原 φ|
|F10.4|τ 预算≤δ/2|F10.1–3；有理代数|
|F10.5|limit upper≤I_fb+δ/2|F09.6；eventual|
|F10.6|K logN/N * mass≤I_fb+δ|F10.3–5；原 eventually_unmasked_mass_le_harmonicIntegral|
|F11.1|同 Q,rho 的 actual density≤K0 S/logN|F05；A 的真实声明+对象+依赖，K≤K0 或原直接界；UNKNOWN|
|F12.1|实际 signedAP 定义逐秩匹配|F03,F04,F05；primeProductSignedError k N N Q rho rankWeight；P10.2,P16.4；UNKNOWN|
|F13.1|主项恢复到 H_N|F10.6,F11.1；M≥0,S>0,logN>0；精确 scale equality|
|F13.2|signedAP 的绝对上界付款|F12.1，P16.4；p5z_eventually_logCube_le_singularNormalization|
|F13.3|三项预算合并|F07.2,F13.1–2；历史 δ/3；真实 eventually_unmasked_count_le_harmonicIntegral|

F08.3 若依赖 F08.6，必须按 F08.6 先证明或直接由 exponent 界推出，禁止在 F08.6 证明中使用 z≤X 形成循环。F12.1 只是接口匹配，不是 signed bound；真实解析仍按 P16.4，且 F05 的 compact 系数与普通 jointPresievedSigma 不同，P08/P09 的 factorization 不能自动迁移。

## 2. E 支：真实 H248 增强差分（普通预算不足或冻结原稿时必需）

来源历史文件及真实声明入口：
- OriginalSameQSeed e21309ccce36a199c152af0cd549707e0e670420；Pairs 453b07c53d4257b287cb2592989a4a381fafcc69；Corner 0d53ce177a59007aba59d17b5607b1356a3cc182；MovingPairs e24fbf0084ae3d6dd2f3ac246fa464166f124a28。
- FeedbackPairs f919ffe38bda7d65061c94d8a848cbc76199f799；FeedbackCounts 1ca0e2949b3d277eaeab329bf58e473a0760c764；Switched e395342021615e33accee2eeb377562f0965e537；SwitchedBulk ad0fdbbb560f980797653781a8b58dd98f361880。
- P2SimultaneousTableIteration 163fd1d888b628dcacfbcb73e2e08adce688aa2b；P2TableActionSoundness 1a3fa5327aea1fb5336b80c00a8ed62eac4c5c97；P2EnhancedSeedActualFeedbackAssembly d142915b0d16e2de2fae7677ebdfad4a95bef0dd；P5OriginalActualTableFeedback 878a5e64f4a25e4074584ed8292503b666c61f44。
- 这些是**源码身份**而非当前对象、共享实际证明或终端验收。以下按窗口索引建立参数族，不另造七套相同证明。

|ID|单一输出|直接输入及核验点|
|---|---|---|
|E02.1|根标记 product=fullPrefix|seedRootMarkedSlots；cell_short_seed_root_admission；G05,G09|
|E02.2|根 selected product 正确|Selected p i；W 分支全 false；原 selectedProduct|
|E02.3|完整四槽 full square|实际 ell=nu−20delta；whole_box_nearcap_margins；所有 slots|
|E02.4|selected 剩余 square|E02.2；原 G_I，W 特例；不得漏 selected empty|
|E02.5|同 Q residual 正且 log 下界|cell_row_bounds, Q=N^ell, b>0；a≤log(Q/b)/logN|
|E02.6|short cutoff < 每个实际标记 prime|原 short 条件 ell−sum lo≤(11/5)cutoffExponent；short_cutoff_ne_mark；不可假设自动成立|
|E02.7|21 项 seed 比较|twentyOne_manuscript_comparison_on_labels；E02.1–6；原参数 11/5,227/50,353/100,29/10,61/25；原 5×count|
|E03.1|gamma1 原计数|eventually_cell_gammaOne；同 Q、正 prefix；实际 AP|
|E03.2|gamma1 short 部付款|gammaOneAPPart_short_bound；实际 common beta|
|E03.3|gamma1 long 部付款|exists_cell_gammaOne_long；实际 factorization/shared PP|
|E03.4|gamma2–4 原分支|singletonArgs=[11/5,29/10,61/25]；gammaTwoFour；实际 short/long/centre 分开|
|E03.5|gamma5–6 普通 pair 域|seedOrdinaryPairPrimes；Fin2；pairSlot、same Q|
|E03.6|gamma5–6 short 付款|exists_cell_seedPair_short_paid；E03.5；真实 support|
|E03.7|gamma5–6 long 付款|exists_cell_gammaFiveSix_long；实际 PP|
|E03.8|gamma5 corner count|gammaFiveCorner_le_product_add_centre；标记 word 注入、cornerMultiplicity|
|E03.9|gamma5 corner mass|eventually_cell_gammaFiveCornerMass_le_theta；cornerRough_argument；真实 Buchstab|
|E03.10|gamma7–8 moving pair 域|seedMovingPairPrimes；原 window；child cutoff|
|E03.11|gamma7–8 实际 short/long 切分|gammaSevenEightLongAP、exists_cell_gammaSevenEight_long；short/long 两子支付还需拆|
|E03.12|gamma9–21 exact quotient split|gammaNineTwentyOne_eq_quotient_sum；原词与实际标记|
|E03.13|gamma9–21 unit 支付款|eventually_cell_gammaNineTwentyOne_units_le；不丢 unit|
|E03.14|gamma9–21 nonunit 支付款|eventually_seedSwitch_nonunit_mass_le；actual rough count|
|E03.15|gamma9–21 compact count|eventually_cell_gammaNineTwentyOne_le_compact_upper；same Q,rho；rank PP|
|E03.16|gamma9–21 mass 到 frozen endpoint|eventually_cell_gammaNineTwentyOne_nonunit_le_frozen；Θ；需实际数值证书|
|E04.1|三个 singleton 提取窗口|seedFeedbackSingles；Fin3，原标签重数|
|E04.2|四个 pair 提取窗口|seedFeedbackPairs；Fin4，原标签重数|
|E04.3|singleton_count_split|E04.1；原负项展开；同 Q|
|E04.4|ordinary_count_split|E04.2；普通两个窗口；同 Q|
|E04.5|moving_count_split|E04.2；moving 两窗口；同 Q|
|E04.6|原 21 项符号恒等式|E04.3–5；seed_twentyOne_feedback_split；retain signed remainder|
|E05.1|child 正且 coprime N|seed_feedback_child_admission；parent admitted；新两 prime|
|E05.2|child 同 Q full squares|E05.1；append_unselected_same_cap；原门槛|
|E05.3|child 同 selected product squares|E05.2；selectedPrimes unchanged；W/普通各自|
|E05.4|child residual 下界 amin/5|seed_two_prime_dwell、child_scope；Q/b>1，原常数|
|E05.5|child 原 short cutoff 合法|E05.4；cutoff monotonicity；新增 prime；strict exclusion|
|E06.1|retained family 精确补集|retainedPair_mask_iff,retainedPair_subset,extractedPair_subset；moving Bool,Fin2|
|E06.2|retained mass subtraction|retainedPairTheta_split；同域、同 Θ；不是独立上界相减|
|E06.3|retained short 付款|eventually_retainedPair_upper；actual common beta；原 count|
|E06.4|retained long 付款|seedRetainedPairLong；实际 PP/支撑|
|E06.5|retained centre 付款|retainedPair_centre_le；真实 N−product|
|E06.6|正余项上界|E06.1–5；exists_cell_retainedPair_remainder_upper；ordinary/moving 各实例|
|E07.1|singleton 外层与内纤维身份|selectedSingleton_data,singletonSeconds_eq_window,seedSingleton_fibre_sum_eq；Fin3|
|E07.2|内纤维质量上界|eventually_seedSingleton_fibre_le；同 cutoff 与参数|
|E07.3|外层实际计数上界|seedSingletonOuterCount_eq；真实筛，原符号|
|E07.4|singleton long 付款|seedSingletonFeedbackLong；actual PP|
|E07.5|singleton centre 付款|singleton_inner_centre_le；独立 reserve|
|E07.6|负余项实际上界|E07.1–5；exists_cell_negative_feedback_remainders_upper；不能把负项换正|
|E08.1|四 cleanCount anchors|clean_anchor_le_source；exists_cell_clean_anchors_upper；4 个 anchor 的实际参数待 exact-type|
|E08.2|clean corner native transfer|clean_corner_count_le_native；标记/strict cutoff|
|E08.3|每个 tail word native transfer|closed_tail_mem_native,clean_tail_word_le_native；i∈[9,21]|
|E08.4|signed remainder 上界|E06.6,E07.6,E08.1–3；exists_cell_feedback_remainder_upper；逐误差预算|
|E08.5|七个 feedback 平均的质量下界|eventually_cell_feedback_mass_ge，seedFeedbackSum；原 13/100，不能提升为点态|
|E08.6|实际 21 项计数与 feedback mass 配对|eventually_seed_literal_feedback_and_mass；E02.7,E04.6,E08.4–5；5×count；同 Q|
|E08.7|后代共同 residual floor|seed_descendant_scope，E05；amin/5，原量词|
|E08.8|下一代七窗口真实平均|eventually_seed_descendant_feedback_average；E08.6–7；同一阈值，重复 occurrence 保留|
|E09.1|原 H248 数据版本精确身份|D13.6；实际 table hash、Q80、200 cells、248 rounds；不得用任意 430 table|
|E09.2|实际 seed 初始 soundness|E08，原原稿 anchors；不是全零 table 的平凡 soundness|
|E09.3|单 action 的实际语义|P2TableActionSoundness；H/h 真实 Wu improvementLimit 与实际 count 之间必须另证匹配|
|E09.4|单个有向舍入 soundness|roundedProduct_le,rounded_log_cell_sound,rounded_buchstab_*_sound；各 action 用的方向|
|E09.5|单个旧代读取许可|P2SimultaneousTableIteration.read_sound；实际 typed H/h, clamp, monotonic grid|
|E09.6|单 action 的 output≤真实新状态|evaluate_sound；E09.3–5；实际 W1/W2/其余 actions 按需核，不能用普通 bank 300 代替实际 106 action|
|E09.7|保留 max 与同代更新 sound|simultaneousStep_sound；真实旧代，不使用尚未证明新代|
|E09.8|有限代归纳|iterateFrom_sound；E09.2,7；实际 248 recurrence 与 table identity；待核是否 same type|
|E09.9|真实 H248 lookup 保守|E09.1,8；max(2,L/w)，边界 index 与 rounding；查询图全部真实子节点|
|E10.1|实际增强 ordinary count bound|E08,E09.9；原同 Q/residual，实际 averaged distribution；不得从普通 F/Suzuki 直接推 H248|
|E10.2|增强 count 归一化到核|E10.1；真实 Θ、H_N；4(1−H248)/L；exact normalization|
|E11.1|实际 cell winner 合法上界|G05,E10.2,F13；完整两域，switch/ordinary 不相加|
|E11.2|每个真实 cell 有向积分|E11.1,D08,D13；knot/墙面、分母正性、priority 替换|
|E11.3|全域无重叠无遗漏|G02,G03,D13；原 parent/child 覆盖，完整负项|
|E12.1|完整增强端点绑定|E11.2–3,D16；原核、实际 K0/原指定 K、真实 n/eta/表版本；原 F086 仍需实际消费者和 mask 语义|

E09.3–9 仅是接口级下钻：实际动作类型与各 action 的 exact theorem 还没有逐条匹配，必须进一步拆成所需动作族的输入与输出，不得认为表格迭代 sound 就等于物理筛递归已证。E03.4、E03.8、E03.11、E08.1、E08.4、E10.1 等复合项也仍非原子；明确标记为展开容器。其余行只有在 exact type、全部前件、实际 proof-value DAG 及证明来源明确后才能判 Q1=STOP。

## 3. 工程验收与设计停止信号

最新单模块任务 7cca110148ce4c0f92279bc80c2e2afc exit124，AXIOM_BEGIN 后 101.86s 无诊断，RSS1293464KiB，olean SHA 匹配。三模块 audit 的 35s 直接依赖读取也超时；不是数学反例。不得再加大超时盲试。设计阶段没有启动新任务。

冻结施工前必须有：
1. 从 R01/R02 回溯的实际声明级 DAG；每个输入标 accepted/source/unknown/external/conditional，完整 Lean type 和全部参数；所有跨线输入真实同系数。A/B 内部 M/B 叶仍需按现有 v1-input-audit 下钻。
2. D13.2 实际 witness 字节及核/网格绑定；如果无法定位，记录 SOURCE MISSING，先在设计阶段决定原证书恢复或重新生成真实同域证书。没有证明 D14/L03 不得把增强 E 作为无条件可删支线。
3. P07 progression 与 primitive-coprime mean 的独立付款、P09 真正 signed tensor、P10 实际 sharp profile、P16 两套实际 signed sum、E10 actual H248 物理 count 仍是真数学缺口或 UNKNOWN；没有这些不允许把接口包装当证明。
4. 逐节点冻结卡：唯一数学输出（完整类型）、输入 ID 和完整类型、定义及端点、量词、原文位置、source SHA、真实对象/编译记录、前件是否含未证明结论、Q1 逐问、Q2 所有直接依赖和传递闭包（未知即 BLOCKED）、成功/失败信号。不能无限按 tactic 拆分；原子指在确定前件下的一条数学断言或一次已验收 theorem 应用。
5. DAG 拒绝 dangling edge、隐含输入、循环依赖（例如用待证 PP 支付其自身边界）、重叠预算、不同 beta 见证、重复 provider、无条件和 conditional 状态混用。只有上述通过后才允许从设计转施工。当前 NOT FROZEN / NOT READY。S1 与原 F086 分开验收。
