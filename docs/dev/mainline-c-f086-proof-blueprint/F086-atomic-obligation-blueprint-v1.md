# F086 剩余证明蓝图 v1（设计冻结候选，未施工）

- 基线：`ed26d719d83a0380e04281cb4fff49d6d0d12f7e` / `codex/mainline-c-f072-20261201`
- 原稿：`chen-imbalanced-semiprimes@ba6ec11d800eccc54406490631895e174de85766`，paper/source/manuscript-body.tex 119–354, 884–905, 1270–1308；proof-library/source/four-prefix-safe-minimum.tex、prefix-sieve-interface.tex、uniform-prime-products-upper.tex、rough-sw-stability.tex、lichtman-hb-rough-sw-insertion-20261009.tex、one-long-coprime-mean.tex。
- 公式锁：short/docs/FORMULA_LOCK_1106.md blob 58f5cad3f9285cd1b42a6d73b671b435b0ba8af6；FORMULA_SUPPLIER_MAP.tsv blob 6bf562b64a9d7f75dd3d5e70fa70c30e5de1a538。F086-S1 scoped，不代表原冻结命题完成。
- 目标：实际 U10+U11 ≤ (B1011+δ)H_N，充分大偶数，保留原负项和全域。S1 E=False、K0=67619/10000、savedU1011=408427750921032759710349/604462909807314587353088；原稿 H248 增强核与普通 F 不可偷换。S2 的配对增量 F093–100 不纳入 F086 新施工。
- 本文 102 个工作节点为**证明义务审计索引**，不是新增公式或必须新增 Lean 文件。节点中明列的子测试尚需按真实声明展开；不能因编号存在而宣称已经原子化完毕。

## 原子判定与输入完整性硬门
对每一节点必须重复问 Q1: 能否将结论写成可独立验证的更小等式、不等式、集合关系、极限、存在见证、数值检查或一次外部 theorem 应用？如果能，拆成子节点，记录父节点消费哪些子结论。不得以把 proof 拆成多个文件来冒充数学拆解。纯代数/单接口应用在固定定义下可停；复杂命题（特别 P07–P16,A09–A17,E02–E11）目前是待下钻的子树，不得称为不可分。
Q2: 是否罗列全部直接输入？逐项登记 Lean 完整声明类型、定义/参数、量词顺序、域/端点、符号/重数、正性、固定常数/统一性、每项误差、数据哈希、外部 theorem 的精确版本与适用条件、实际编译对象及证据。还需按 proof value 递归走 DAG。任何未定位输入以 UNKNOWN 记录并阻塞 READY，绝不从 import 或相似定理推断。
Q3: 是否有已有等强供应者？先定位对象并复用。只有真实消费者需要且无法直接复用时才写适配。数学和工程节点分别计数。Q4: 验收可否独立复现？固定输入及结论，指定失败/停止信号，编译/公理/内核/真实消费边/恢复，禁止假设绕过。
因此当前是宏观完整的根逆向蓝图候选，**不是已核实所有传递输入的最终施工清单**。原子级冻结必须在 R06 完成后通过 Q1/Q2；有未核实字段的节点不得开始依赖它施工。

## 实际依赖
S1 普通候选：L→G→(D,P,F)；P 依赖 A；F12 依赖 P/A；D14 依赖 F09（积分），F13 依赖 F12；R01 依赖 D16,D12,P16,F13。若 D14 不成立且 L03 无足够余量，E 是必要差分；原稿 R02 需增强或等强真实证明。R03/R08 消费而不扩展 hLower 范围。所有 A 叶由 B/Part3 共享接口提供，不复制其证明。各分组表的 H/K 等标签不声称 canonical root 完成。

## 状态
- K: 隔离严格验收（复用，仍核实 canonical 边）
- C: 有编译对象，待严格复核
- H: 历史证明源码/既有供应候选，需对象及真实依赖验收
- T: 已有候选超时/工程阻塞，未验收
- M: 实际数学接口未闭合或待证明
- X: 共享/稿外输入，确切 Lean 供应需核实
- ?: 未知/待身份或输入审计

## 节点表

### L · 锁定、参数与预算（6）

| ID | 目标 | 全部已定位直接输入（未核者保留） | 输出/验收 | Q1：拆分边界/继续下钻条件 | 状态 |
|---|---|---|---|---|---|
| L01 | 锁定原始命题 | short@FORMULA_LOCK_1106 + FORMULA_SUPPLIER_MAP；manuscript-body 884–905；原始十一项消费者 | 原始 F086 联合上界、H_N、负号、两域、H248/切换语义冻结 | 源声明边界；若正文与历史片段不同，以冻结正文为准 | H |
| L02 | 锁定 S1 终端 | L01；OriginalCountIntegral.exists_S1_joint_count_le_saved；OriginalS1GroupedCount | 空掩码联合上界，savedU1011 精确有理数，K0=67619/10000 | 单终端类型；不能代替原 F086 | H |
| L03 | 核实实际终端允许的系数余量 | L02；十一项剩余真实系数、独立两项误差、S1 c1/K1 预算 | 可用 B1011 上限；若要放宽 savedU1011 必须有独立根预算证明 | 一个根不等式；不能猜测余量 | ? |
| L04 | 冻结实际固定参数 | L01,L02,L03；Grid n、eta>0、nu>0、cell winner、actual compact e,h,m,precision | 参数及源版本清单，所有固定量先于 N | 参数见证单一；未获得真实 n/eta/证书不标 READY | ? |
| L05 | 分配误差预算 | L04；原始计数/主项/两套 PP/边界各误差；H_N>0 | 有限非负预算和≤δ；避免重复计入及漏计 | 每个误差项单独验收后才做加法；δ/4 是历史终端，不是强制本链 | H |
| L06 | 统一偶数最终阈值 | L04,L05；所有各节点 eventual 阈值 | N0≥4，所有充分大偶数 N；无密度一或逐元组常数 | 有限 max/filter 交；真正阈值输入须齐 | H |

### G · 实际几何、策略及算术载体（11）

| ID | 目标 | 全部已定位直接输入（未核者保留） | 输出/验收 | Q1：拆分边界/继续下钻条件 | 状态 |
|---|---|---|---|---|---|
| G01 | 原始联合选择器恒等式 | L01；CurrentChenUpsilon1011JointSource.currentChenUpsilon10_add_11_eq_joint_source | U10+U11 = 同一 jointSelector 的 weight 和 | 有限集等式；保留真实乘数及重数 | H |
| G02 | 未配对完整域 | G01；E=False；jointSelector；a=417/5000,h=19/125,d=59/250 | a≤v3<v2<v1<v0；v1<h；v0<d；完整 prime carrier | 实际不等式 iff，不以连续域代替整数集 | C |
| G03 | 两原始区域互斥并集 | G02；原 domain10、originalDomain ∅ | v0<h 与 h≤v0；无遗漏重叠 | 集合等式与 disjoint 各自检查；积分拆分在 D07 | T |
| G04 | 唯一固定网格 owner | G02；Grid n；半开 cell；owner_mem/owner_eq_of_mem | 每个实际元组唯一 cell；边界所有权 | 已存在供应声明；对象定位待核 | H |
| G05 | 固定策略标签 | G04；chosenTag_spec、chosen_successor_data、H248 corner clamp、tie rule | 零标签和 16 个 ordinary 标签完全且互斥；与 N 无关 | 有限分区；不重选策略 | H |
| G06 | 全域计数分区 | G01,G05；ordinaryTuples、fallbackTuples | 计数无重叠、无丢项 | 有限求和 filter 互补；不能把 fallback 置零 | H |
| G07 | 普通 15 支的全平方/补平方 | G05；wholeBoxEligibleTest_sound；15 nonempty subsets、cap v(s) | 每个固定 cell 的严格门槛、全/补平方、cap | 按 policy 参数通用证明；每个 policy 证书独立输入 | H |
| G08 | 第16支 W 几何 | G05；x<25/128；W gate、B(z)=153/256−3z/8；whole box | W 分支严格合法及余量 | 独立于 15 支；不能把 W 当普通子集 | H |
| G09 | 实际 residual/cutoff | G07,G08；near-cap Z,D；固定正 eta、全 box profile | 0<Z≤最小指定素数，1<D，Z≤D；物理级别与辅助 cap 区分 | 一个 profile 的参数合法性；已有 compiled_legality 供应 | H |
| G10 | 精确四素数 φ 权重 | G02；slots、unslots、distinct、prime、coprime N；actualPrimeBoxTuple_reciprocalTotient | 原始 fullPrefix 的 1/φ 等于四槽乘积 | 单条乘积恒等式；不以 1/p 替代 | C |
| G11 | 实际四素数盒双射 | G02,G10；unslots_mem_joint_iff_jointTuples | nativeUnpaired_eq_actualPrimeBox | 有限集双射；现有对象待独立复核 | C |

### D · 普通主项、积分及数值绑定（16）

| ID | 目标 | 全部已定位直接输入（未核者保留） | 输出/验收 | Q1：拆分边界/继续下钻条件 | 状态 |
|---|---|---|---|---|---|
| D01 | 共同 presieve 参数见证 | L04,G09；epsilonBudget、endpointTau、正 reserve | 同一 epsilon∈(0,budget)，nu*epsilon<tau/2，w=N^(nu epsilon²),B=N^(nu epsilon) | 一个存在量词见证；与 P 支共享 | K |
| D02 | 实际归一化密度比较 | D01,G10；joint_density_eq_rows；exact_pushforward；四素数质量上界 | presievedDensity*logN/S ≤ nativeDensity*logN/S + reserve | 已验收真实单侧比较；不能把不同 rho 说成相等 | K |
| D03 | 固定 cell Rosser 极限 | G09；ActualRosserUpperGeneralLimit；tendsto_actual_certified_cell_density | 实际普通 F/Suzuki 极限；uniform cell threshold | 有限 cell 渐近；保留普通非增强标签 | K |
| D04 | 统一密度误差支付 | D03,G10；四素数盒质量收敛 | moving mask 的加权绝对误差趋零 | 误差极限不是 moving mask 积分 | K |
| D05 | 密度调和精确推送 | D03,G10；native exact_pushforward；fullPrefix coprime residual | native normalized density = ownerDensity 的加权和 | 单 finite sum 恒等式 | K |
| D06 | 密度到普通 step 质量 | D04,D05；三角不等式 | normalizedPhysicalDensity−ordinaryNativeMass→0 | 独立极限；已验收 | K |
| D07 | 固定区域积分拆分 | G03；weighted step 可积；cube、两域可测、disjoint | 统一积分=两原始区域积分之和 | 只做 setIntegral_union；当前候选超时 | T |
| D08 | 混合仿射门槛 PNT | G02,G04；MixedGate、实际 prime box test、测度/连续 test | tendsto_actualPrimeBox_mixedRegion | 历史证明提取；不要求整套策略状态 | C |
| D09 | 固定 cell 积分极限 | D08,G04；cell gates/indicator、finite sum | tendsto_regional_ordinaryStep | 一个有限和极限；对象存在 | C |
| D10 | ordinary step 与真实 ordinary filter | G05,G06,D06,D09；ordinaryStep_at_native_tuple；非零 tag 定义 | ordinaryNativeMass = nativeUnpaired ordinaryStep | 单项 ite_div + Finset.sum_filter；禁止 broad simp；消费者超时 | T |
| D11 | 实际普通密度积分极限 | G11,D09,D10；unpairedDomain=mixedRegion；eventual N>1 | ordinaryNativeMass→I_ord；加 D06 得 normalized density→I_ord | 将门槛等式、有限恒等式、Tendsto.congr 分别验证；无新积分理论 | T |
| D12 | 原计数尺度还原 | D02,D11；trueLi normalization 或实际 primePrefix.card 的 PNT；S(N)>0,logN>0；H_N 定义 | 普通实际 main ≤(I_ord+reserve)H_N | 乘积极限与单侧乘法；选择实际 HB 消费者一致的 prime count，不偷换 Li | H |
| D13 | 核对真实证书的数据身份 | L04；savedU1011；原数值 JSON 及脚本；n、eta、K0、H248 表版本、tag、域、定向误差 | 证书输入与实际 kernel 完全匹配的 manifest，或列出不匹配 | 一个证书身份测试；证书路径/哈希尚待定位 | ? |
| D14 | 普通核是否足够 | D11,D13,F09；L03；普通 F 与增强 H248 的实际差 | 证明 I_ord+I_fb≤B1011，或严格证明缺少足够预算 | 一个有向不等式；不从 chosenTag 同名推导，不把浮点当证书 | ? |
| D15 | 普通核不足时的预算判定 | D14,L03 | 仅在有真实根余量时允许新的 S1 系数，否则必须使用 E 支增强 | 单一有向预算分支；不得静默修改 savedU1011 | ? |
| D16 | 数值证书验收 | D13,D14 或 E12；确切矩形/多面体覆盖、权重定向、积分余量 | 精确有理端点或 Python 已验但 Lean 显式前提；完整 Lean 需 sound checker 真实验证 | 数据生成、检查器 soundness、实际输入通过、积分消费者接入分别登记；禁止无证书的 decide | ? |

### F · Fallback 实际计数与质量（13）

| ID | 目标 | 全部已定位直接输入（未核者保留） | 输出/验收 | Q1：拆分边界/继续下钻条件 | 状态 |
|---|---|---|---|---|---|
| F01 | 真实 cofactor 来源 | G06；OriginalFallbackPositive.cofactors；r∈roughNumbers(N/B,p2) 且 Br<N | 实际 weight 的 source 注入到 cofactors 与 N−Br prime | 一个有限注入；保留 r=1 | H |
| F02 | 有标记 prime word | F01；四槽标记、r.primeFactorsList、r>0 | word product=Br，标签可恢复；重复素数保留 | 乘积恒等式、注入各自验收 | H |
| F03 | 有限秩与权重 | F02；每槽≥N^a、Br<N、floor(1/a)<12 | k≤11；rankWeight∈{0,1}，原始 labelled rank support | 单秩证书；不用固定只有四个素数 | H |
| F04 | 精确秩求和 | F02,F03；rank_product_sum；marked_word_rank_product_sum | 实际 mass/计数转为 k∈range12 的 labelled sums | 有限纤维求和；源定义一致 | H |
| F05 | 同一 compact 系数许可证 | L04；actualExtendedThirdCompactUpperPolicy；attachedUpperModuli 1 thirdPrefixRho precision policy id；attachedUpperCoefficient；e≤1/384,precision>0,precision≤2e | 实际 active support、\|rho\| 上界、prime majorant | A共享；密度相等/支持/majorant 不可从另一系数继承 | H |
| F06 | 辅助小素数及 coprime 修正 | F03,F05；eventually_marked_switch_auxiliary_costs；每秩 reserve/12 | 全秩 correction+small mass ≤ reserve H_N | 两项各自付款；固定 k 有界后求和 | H |
| F07 | 实际 fallback count 上界 | F01–F06；p5z_labelledPrimeMass_le_distance_main_add_errors | eventually_count_le_compact_upper: W_fb≤mass*D_compact+signedAP+reserve H_N | 复用历史终端；不假定 PP 已证 | H |
| F08 | 实际 cofactor 几何与 Buchstab | G02,F01；fullPrefix≥1，z=p2>1，X=N/B≥z，2≤logX/logz≤100，z≥N^a；roughCount_uniform_buchstab | 实际 cofactor 归一化逐行上界；包括 unit | 几何/统一 rough-count theorem/φ 比较分别验；原 cofactor_geometry、eventually_cofactor_bound | H |
| F09 | 零标签 harmonic limit | G04,G05,G11,D08；连续 switchedKernel K0 ω；cell indicator、cutGates、finite sum | tendsto_unmasked_fallback_harmonic 或同域等价 | 拆为 owner 指示、有限 filter 恒等式、逐 cell PNT、有限求和、区域拆分；候选超时 | T |
| F10 | Fallback 误差统一支付 | F08,F09,G10；实际 prefix harmonic mass≤固定 C；tau=δ*a/(2KC) | K logN/N * mass≤I_fb+δ | 逐行不等式后 sum、预算消元、limsup；复用历史 Mass | H |
| F11 | Compact density 实际绑定 | F05；主线 A actual compact density upper；K≤K0 或直接 K0 bound | 同一 Q,rho 的 physicalDensitySum≤K0*S/logN | 跨线精确声明及哈希待确认；不能拿 F031 总体上界替换 | ? |
| F12 | Fallback signedAP | F03,F04,F05；P10–P15、A 支真实共享解析估计；Q,rho exact | ∃C>0,eventually even \|sum_{k<12}primeProductSignedError(... rankWeight)\|≤C N/log³N | 真实有标记源、全秩、同一 rho；不能以普通 rank1 HB 代替 | M |
| F13 | Fallback H_N 上界 | F07,F10,F11,F12,L05；p5z_eventually_logCube_le_singularNormalization | W_fb≤(I_fb+δ)H_N | 原 eventually_unmasked_count_le_harmonicIntegral；只组装，不新增假设 | H |

### P · 普通 Presieved 带符号分布；与 Fallback 共用的实际 PP 编译（16）

| ID | 目标 | 全部已定位直接输入（未核者保留） | 输出/验收 | Q1：拆分边界/继续下钻条件 | 状态 |
|---|---|---|---|---|---|
| P01 | 实际上筛与中心项 | G06,G09,D01；OriginalJointPresievedCompiler、CentrePayment；PP/VM/HBCount 真实消费者 | 联合计数≤fallback+prime count*jointDensity+原 signed error+reserve H_N | 已验收的 PP/VM/HB 声明；不等于 signed error 上界 | K |
| P02 | 真实活跃模数支撑 | P01；jointSigma、activeSupport、fullPrefix*residual；squarefree/coprime N、\|rho\|≤1,q<N^(153/256) | 实际物理 rho 的精确 support；coefficient 对应同一参数 | 已有 primitive PP 与 slot source，检查全链 provider | K |
| P03 | 残余 e,d 分解 | D01,P02；commonSmallWeight、signedSlotCoefficient、retained_rough_iff_divisor_upper | 每项 q=b*e*d，e<B、small/rough disjoint、符号与原系数相等 | 原 JointPresievedSlotAffineRealization 等；对象/直接边待核 | H |
| P04 | 有限粗槽秩 | P03；w=N^(nu epsilon²)、d≤N^(5/8)；rankBound、actual rank mesh | rankBound fixed；所有 p∈[w,Z)，严格排序、单位 d=1 | 已验收网格预算；槽实际实现历史证据分别核实 | K |
| P05 | 固定标签覆盖 | G07,G08,P03,P04；outer marked support、actual row gates；finite mesh widths | 每实际 rough/outer tuple 命中原标签，端点规则准确 | 按外层/粗槽/total cube/order 逐门槛；历史源待查 | H |
| P06 | 粗槽墙及面覆盖 | P05；roughRegion、faceReserve/wallReserve；正宽度 δ_mesh | 逐点 inner≤indicator≤outer；差支持仅在指定墙/面 | pointwise proof 独立于导数；已有候选重复超时 | T |
| P07 | 实际边界误差付款 | P06,P02；真实 signed coeff、prefix φ、prime/AP 或已许可正 majorant；碰撞与中心项 | 对 progression 与 primitive-coprime mean 的边界差各给足够 H_N reserve 或 O_A；固定宽度不能自动给任意对数节省 | 点值覆盖≠计数付款；需实际估计或 exact gluing；不可仅用积分体积 | M |
| P08 | 全 atom 固定分组 | P03–P05；原 selected/W factor lemma；所有 Type II U；四个端点不等式；small beta 损失 | 每个完整 atom 预先固定 3 group；a,b,c 支撑端点及 C<1/unit | 逐模数存在 factors 不够；必须 whole-box constant partition | M |
| P09 | 精确 signed tensor | P08；重复标签 multiplicity m_I,m_I,j；1-bounded normalized group convolutions；signed scalar、unique beta | rho on physical atoms = signed sum of actual group convolution incl factorial ratio；squarefree removal 单列付款 | 逐 group bound、small-rough injectivity、tensor equality、finite scalar mass 四原子分别通过 | M |
| P10 | 对实际源的几何 profile | P01 或 F03,F04；原 mark、order、floor/ceil、rough cofactor、grid walls；所有 arithmetic filters 单列 | 固定有限光滑 profile 或有符号可控的边界分解；实际源同一，不把任意 W 当许可 | 普通单原始 prime slot 与 fallback 4–11 标记 prime slot 分别验 | M |
| P11 | 低输出及 proper powers | P10,P02/F05；prime trim、proper-power residual、divisor moments、m=N 孤项 | 小输出、Λ proper powers、恢复 1/log 权重，各自足够误差 | 普通有既验收转换；fallback 必须重新核实际 rank 权重，不能直接复用结论 | H |
| P12 | 局部 scale 与 dyadic/HB | P10,P11；complete product x∈[cN^(1−κ0),CN]；原 dyadic partition；HB order3 6k 变量、各 μ cutoff、group product | 精确 chart identity；保留所有 signs、端点与 primitive mean；ordinary rank1 aggregate已验收 | fallback k≤11 要逐 rank 共用证明；禁止取 residual quotient 当 scale | H |
| P13 | 光滑分离及尾部 | P10,P12；实际 profile mixed Euler derivatives；Gevrey/rough atom derivatives；Fourier/Mellin L1、截断、divisor moments | 有限 separable twist charts；主/尾误差分别付款；保留原乘积边界 | derivative budget、inversion、tail、log-frequency loss 分验；不引入尖锐耦合域 | M |
| P14 | 穷尽 HB 角色 | P12,P13；ζ,κ,σ 固定；各 HB group scale lower；μ cube-root；全积≈x | 低模 BV、medium、one-long、two-long；无遗漏 no-medium 分支；k≥3 可能性按原论证排除 | 每个互斥角色条件和长度下/上界分验；无 blanket Type II | M |
| P15 | 共享估计接入 | P08,P09,P13,P14；A01–A19；实际 uniform rough SW；所有数值 gates | 每实际 atom/角色 signed error O_A(x/log^A x)，同一 primitive mean | 四个角色分别调用；跨线 supplier exact type/参数/对象证明边 | M |
| P16 | 重组 signed error | P07,P09,P11,P13,P15；固定 atom scalar ℓ1，chart 数 polylog，局部阈值/常数 uniform，trim restoration | 普通 jointAP 同一 epsilon,w,B 的 O(N/log³N)，fallback F12 同一 Q,rho 的 O(N/log³N) | 分别输出两条实际估计；先加大局部 A 吸收对数损失；不逐 q 取绝对 | M |

### A · 共享解析供应者（B/Part3；只列 F086 所消费边界，不在 C 重做）（19）

| ID | 目标 | 全部已定位直接输入（未核者保留） | 输出/验收 | Q1：拆分边界/继续下钻条件 | 状态 |
|---|---|---|---|---|---|
| A01 | auxSW 小模 ordinary μ | 原经典 unrough Möbius SW 版本、短区间、q≤log^B；固定 A,B | primitive class discrepancy 的统一 ordinary μ 估计 | 稿外经典输入；原 HB rough SW note §1；Lean 对应声明未核 | X |
| A02 | 粗度 Brun sandwich | A01；Z窗口 x^(c/loglog³x)，m=2 floor(loglog²x)，k=m+1，L=U^1/4 | 支持平方自由，ρ−≤1_rough≤ρ+，差 binomial，Z^k≤L | 稿内；分为支持、点值差 | H |
| A03 | 粗度误差及 μ 符号 | A02；CRT 计数、H(Z) Euler/zeta 界、factorial tail；(ℓ,q)=1 | 任意 log-power 误差，\|μ1_rough−μρ+\|≤差 | 稿内；signed μ 不用正性比较 | H |
| A04 | 小模 actual 1 / μ | A01–A03；1 的 CRT/计数；μ(ℓn) 与 gcd inclusion-exclusion、primitive mean | 分别 actual rough 1 与 rough μ uniform SW 小模 | 两系数不可合并作任意 rough coeff；原 proof-library rough SW | M |
| A05 | 所有 q 与 auxiliary k | A04；大 q trivial class bound、totient 下界；k 因子 Möbius/除数分解、分小大因子；uniform constants | UniformAuxiliarySW 全部 k,q,b；tau(k)^C0 | 先大 q，再 k；每个 range 单独验；不是只 q≤log^B | M |
| A06 | actual Mellin twists | A05；区间变差、log powers、\|τ\|≤log^B；partial summation，归一化 1-bounded | 实际 HB chosen α 满足 auxSW；同一 interval | 单 twist 转移；阈值依赖固定 B 不依赖 N | M |
| A07 | below-half BV | 原外部经典 BV / 原适用 generalized BV 版本；实际 low rank support、divisor weights、rough filter | 真正 low-rank signed error | 检查是否需要 generalized BV，外部版本/条件不能推定；不覆盖 >half | X |
| A08 | medium 输入门槛 | A06；MediumAdmissible: U,V,Q_i≥1,x=UV,residue range,四个 monomial、rough α、τ^B beta、γ_i≤1,coprime support；0<σ<.01,κ≤σ/100 | RestrictedMediumObligation 的全部参数及 family SW | 精确类型 Part3DistributionTargets；每个 gate 独立验证 | M |
| A09 | medium Gevrey/Poisson | 原 Appendix medium；ψ 非负、等于1、support、导数 C^j(j!)²、Fourier exp(-c√\|t\|)，实际 l/V | Poisson 截断 H≈l/V log⁵x 尾项 | Gevrey 构造、Fourier 衰减、尾和各自验证；稿内 | M |
| A10 | medium 退化与主 Gram | A08,A09；nm=a 的精确删除、Cauchy 前后、divisor moments、principal variance | 精确乘积恢复与正 Gram variance 独立界 | 每一误差分别；不能丢主项 | M |
| A11 | medium 互反及 retained phase | A10；clean coprimalities、inverse identity；五坐标 variation | 精确 retained phase，付 x^(5κ+o(1)) 一次 | 同一完成 interval/phase；不能删残相位 | M |
| A12 | medium 谱外部输入清单 | 原 app:classical；normalized Kuznetsov；regular cumulative large sieve；coprime ABL packet/continuous quadratic form；Kim–Sarnak 7/32；Pascadi A/J | 每个外部 theorem 版本、normalization、cusps、range、系数条件、Lean 实际接口 | 每一外部 theorem 是独立叶；未找到的外部 Lean 证明标 EXTERNAL-UNBOUND，不添加 axiom | X |
| A13 | medium 谱内部返回 | A11,A12；residue-level coprime；common interval/phase；height-independent β(νn,z)e(-n/z) | 实际 bare bound D0,D1,D2；regular/exceptional/continuous 各项归并 | 不得用每 level 自选相位，或 noncoprime ABL | M |
| A14 | medium 预算与统一性 | A08,A10,A13；D0≤x^-8σ,D1,D2≤x^-15σ；κ≤σ/100；截断与 log losses | RestrictedMediumTarget；两幂 saving -4σ+5κ+ε、-15σ/4+21κ/4+ε | 数值 saving 与主误差/截断分别证明；实际 F041/B 共享 root 未核闭合 | M |
| A15 | one-long 真实 Brun 结构 | P14；one-long length、short product、rough coefficients；原 app:brun；Brun sandwich、exact coprime mean | 实际 one-long signed estimate，Möbius/1 与 log twist 有界 | 上/下 Brun、负值处理、coprime average、误差支付分别验；不用固定 residue theorem 替代 | M |
| A16 | two-long 真实 Brun 结构 | P14；两长变量范围、短 product、modulus cap；原 app:brun | 实际 two-long signed estimate；保留两个 Poisson 零轴抵消 | 两 zero-axis 独立；非主频率、signed polynomial、tails/mean 分验；稿内 | M |
| A17 | 局部导子/辅助截断 | A08,A10,A15,A16；固定 moment K_mom、divisor orders；κ≤min(κold,σ/200,1/(2Kmom))；κ0<κ/(4(1+κ)) | 实际 divisor moments、coefficient truncation、exceptional support error | 逐误差 exact domain；参数先后不可倒置 | M |
| A18 | 局部 support 与长支余量 | P08,P14；Θ_loc<3/5；20ζ+Θ_loc<1；40ζ+3Θ_loc/2<1；实际 N/x 变化 | actual local scale 下各角色严格支撑及 fixed margin | 三个不等式与 scale conversion 各自；不只代 N=x | M |
| A19 | 共享最终接口核验 | A07,A14–A18；Part3DistributionTargets；实际 P15 两类调用 | 每类真实供给 declaration type、参数映射、proof edge、axiom、compiler receipt | 接口验收，不要求完成 B 的无关节点；任何 external/source gap 均阻塞 | ? |

### E · 原稿 H248 增强普通项差分（不是自动由 S1 普通 Rosser 完成）（12）

| ID | 目标 | 全部已定位直接输入（未核者保留） | 输出/验收 | Q1：拆分边界/继续下钻条件 | 状态 |
|---|---|---|---|---|---|
| E01 | 选择确切增强目标 | L01,G05,D13；正文 H248(max(2,L/w))；固定表和 actual native kernel | 增强系数、物理层 Q/residual、每 cell 真实 consumer；S1 可否合法暂缓由 D14/D15 判定 | 只锁定原公式，不能把一般普通 F 当增强 H248 | ? |
| E02 | 同层正计数与短 seed | E01,G09；OriginalSameQSeed / SameQSeedCorner；同一 Q,b；短参数可用域 | 原 21 项 seed count 恒等式及范围 | 实际原稿 seed，不制造新动作 | H |
| E03 | 九至二十一 switched 质量 | E02；SameQSeedSwitched/Bulk；gammaNineTwentyOne，unit/nonunit，真实 PP | 原始 gamma 9–21 的完整单侧界 | unit/nonunit 分验；原子族需 P/A 真实 shared supply | H |
| E04 | 七个正提取及符号 | E02；SameQSeedFeedbackCounts，3 singleton、4 pair，negative singleton 先展开 | 精确 21 项拆分；每类 extracted terms/remainder 等式 | 每一窗口及重数分别；不将负项当正项 | H |
| E05 | 同 Q 子计数合法 | E04；各 child prefix、new residual Q/B、物理 cutoff、ordinary support | 各七个子计数比较与各自子预算 | 实际同 Q，不偷换到更大辅助 support | H |
| E06 | 正 retained pair complement | E04,E05；ordinary/moving 两类原窗口；提取和补集；corner | exact mass subtraction + 余项实际上界；分别 short/long/centre | 每个 retained family 及 corner 独立；不是从不相干全域上界相减 | H |
| E07 | 负 singleton complement | E04,E05；三组原始 singleton；inner mass、outer count、short/centre 两 reserve | 带正确负号的实际比较 | 每组同一 beta/层 Q；保留两独立误差 | H |
| E08 | clean anchors 与所有 tail | E02–E07；4 cleanCount +1 cleanCount；21 项 tail 与各 signed errors | 真实增强 seed 聚合 | 每一 anchor/tail 单列；不删小项 | H |
| E09 | 有限 H/h 递归与查询 | E08；实际共享 P2/P5 H248 行、200 cells、248 rounds、typed max-two state、有限因果图；原始正下界与负上界 | 目标 cell 的实际 H248 上界许可，非仅数值数组 | 每个真实 query/action 验收；已有共享证明优先；未核声明 DAG | M |
| E10 | 增强物理 count→核 | E09；原实际计数及同 rho signed PP、密度/残量、fixed cell 参数 | enhanced ordinary count 对应 4(1-H248(max(2,L/w)))/L 上界，保留 near-cap/误差 | 原始增强比 ordinary F 的差必须真实证明，不从 tag 得出 | M |
| E11 | 增强 common partition 与积分 | E10,G03,G04,D08；严格 gates、H248 knots、winner/min、priority replace parent；fallback 完整 | 完整两域增强积分上界；墙和 knot 真实有向付款 | 逐 cell 真实 bound + integral/finite sum；不叠加重叠增益 | M |
| E12 | 原端点数值绑定 | E11,D13；完整 1106 保存数值证书、实际 n48/priority domain 若消费、同参数 K0 或原指定 K | 原 F086 定向端点，与原稿 coefficient exact | 证书同一性、真实消费者 soundness、余量分别验；配对 F093–100 不在此扩展 | ? |

### R · 真实终端及验收工程（不是数学替代）（9）

| ID | 目标 | 全部已定位直接输入（未核者保留） | 输出/验收 | Q1：拆分边界/继续下钻条件 | 状态 |
|---|---|---|---|---|---|
| R01 | S1 普通联合终端 | P01,P16,D12,F13,D16,L05,L06；或 E10–E12 所需 enhanced consumer | 实际 U10+U11≤(savedU1011+δ)H_N；同一 E=False、beta、Q,rho | 优先历史 exists_S1_joint_count_le_saved；若换 HB 链证明实际 jointAP/prime count 对齐 | H |
| R02 | 冻结 F086 终端 | L01,E12 或有证明的等强原始上界；全部 shared 义务及完整域 | 原稿 F086 真实联合上界，可供 OriginalElevenEventualAssembly | 原冻结状态单列；S1 成功不自动打勾 | ? |
| R03 | 真实消费边核对 | R01/R02；OriginalS1GroupedCount/OriginalElevenEventualAssembly；准确 b1011,δ 或 2δ | 实际十一项消费者中对应上界，方向正确，无重算或误差重复 | 一条真实 proof-value edge；hLower 仅登记下游不扩大施工 | ? |
| R04 | 已编译对象严格验收 | G11,D08,D09；源码/olean/ilean SHA；actual proof edge；axioms；independent replay | 每个模块独立 PASS receipt；恢复 hash+实际 import | 现有编译对象只验收不重编；一次只测一个 module | C |
| R05 | 候选超时定位 | D07,D10,D11,F09,P06；旧回执；bounded probe | 逐 lemma 可定位失败点；先 object lookup，再明确 elaboration diagnostic，禁止相同 timeout 重跑 | 这是工程原子，不能计作数学成果 | T |
| R06 | 历史供应者复用与缺口登记 | F/E/A 各真实文件及 import/value DAG；对象目录、hash、toolchain；所有 external input | 逐 declaration 的 source/compiled/audited/root 状态和 exact predecessor manifest；未定位输入留 UNKNOWN | 未完成这项前不声称整个蓝图已穷尽；不盲建历史包装 | ? |
| R07 | 唯一 canonical 供应者迁移 | R04,R06；source-only overlays 与 canonical 同名声明；完整 root import DAG | 只保留一个声明供应者、真实 root compile，无重复冲突 | 不能用隔离对象冒充 canonical root；只迁移被消费节点 | ? |
| R08 | 正式完整验收 | R01 或 R02,R03,R07；源/对象/证书 hash，#print axioms，kernel replay，真实 root proof edges；无新 axiom/sorry/admit/native_decide/unsafe | 分别 S1 与原 F086 的真实 acceptance；Python-only 明示 conditional | 验收不能替代未证明的数学前提 | ? |
| R09 | 可移植归档 | R08；源版本、Lean 4.33.0-rc1、依赖版本、delta objects、SHA256SUMS、真实 restore import、release 证据 | GitHub 可追溯 commit+恢复入口；有可访问 Release 才标发布 | 编译回执≠release；不覆盖并行分支 | ? |

## 不允许跳过的审计
1. 历史原稿终端 OriginalCountIntegral.exists_S1_joint_count_le_saved（blob b417d4701707b1919219e387e450d6bf5a5e32aa）与本轮已验收 HBCount：旧终端以 trueLi*nativeMean + jointAP 表示；现链以 primePrefix.card*jointDensity + signed HB 表示，需实际比较或等式，不可直接拼接不同 beta。密度比较只单侧。历史 terminal 的 fallback signedAP 和 ordinary jointAP 是两个独立输入。
2. OriginalFallbackPositive blob a555dac2cb58eec86ad28cda870ae371141caae5；OriginalFallbackMass 8bb94ece6a837d030d78f1fab8adfdd6af4e4600；NativeReduction 408c91d5c6c1838ffbfcc310aa8988540e2ffbfb；CoefficientArithmetic 6836653337106815e5a2fe2bde6691d7689a136e；GroupedCount 72989939053c14bfb16ff467907c59e4ede27384。原稿历史 proof body 不等于编译或无条件完成。
3. StaticCellWinner blob 0d38476cd2a25b3f5bb4f5ac5318f578dc09f8de 的 chosenTag 是 H248 corner kernel。已验收 nativeFixedCellLimit 是 ordinary F/Suzuki。单独校验 D13–D16/E，不可用同名 tag 证明增强系数。若普通 F 不达保存端点，不能靠更多普通积分包装解决。
4. P07 边界：固定厚度的小 Lebesgue 质量至多提供可调小的 H_N 主尺度误差，不能自动给 O_A(N/log^A N)。若采用 exact gluing/收缩宽度，必须给出真实 progression 和 coprime mean 误差、导数/频率及 uniformity；正 majorant 的分布不可循环引用待证 signed PP。平方自由碰撞也必须分别支付。
5. 共享解析外部输入来源需冻结正文 Appendix classical 的确切版本和 Lean 接口；稿内 restricted medium（Gevrey、Gram、retained phase、spectral return）、actual rough SW、HB、Brun 一/二长、actual PP 不当作外部黑盒。外部 theorem 若没有 Lean 供应仅能明示为条件，不能新 axiom。A07 涉及 BV 的具体类型需再次核对，不将旧 L23 固定 residue 或有争议泛化版替代当前稿内证明。
6. 固定参数次序：端点/误差→固定网格与标签、eta 和实际 compact policy→common beta,rough cutoff,rank、fine labels→固定 divisor/moment orders→κ,κ0,ζ 与 chart margins（严格不等式联合可满足）→局部 logarithmic accuracy→N；精确先后以真实原稿 proof 与 quantifier contract 为准，不能独立为每个 N/tuple 选 beta/策略。不同分支共用参数需证明存在交集。
7. 目前 audit task a8a2eb368a764930a5a1e4a89236ab2d 三对象 hash PASS，direct reader timeout；7cca110148ce4c0f92279bc80c2e2afc 待回执；D07/D10/F09 candidates timeout，P06 rough cover timeout。均非数学反例。无新编译启动。

## 施工前的完成标准与顺序
- Gate 0：冻结 L01–L04，并实际查找 D13 数值证书 identity，L03 若无余量则禁止改系数。先做 R06 的 declaration/parameter/value-DAG 输入核对，确认 F086-S1 是否必须 E。不能再自动循环制造候选。
- Gate 1：复用已有 G,D,P01–P04 对象，按 R04 完成独立验收；R05 用最小声明诊断，而非批量重编。F01–F07 首先恢复历史实际 count，不重写。
- Gate 2：完成 D10/D11、F08–F10、D07；完成实际数值端点（必要时 E）；并行只查 F11 的 A 真实同系数供应、P/F12 的共享 B 真实许可。
- Gate 3：先完成 P05–P09 与实际 P10 边界/系数证明；再 P11–P15 按角色；P16 分别重组两个 signed sums。A 的 shared supplier 缺口单独列给 B，不能假定其自动解决。
- Gate 4：R01/R02/R03 exact root；R07–R09 strict acceptance。原稿与 S1 分开验收。没有真实闭包不更新 F086 状态。

## 每个节点的执行卡（施工前必须补齐）
`id / parent / exact declaration / frozen formula / input IDs + exact types / uniform quantifiers / source file+blob+lines / object path+hash / external boundary / chosen parameters / budget / Q1 reason or child IDs / Q2 no-unresolved-input verdict / test command / success receipt / stop signal / canonical consumer / status`。
当前节点表不是该执行卡的替代。未审出所有输入的节点，Q2=UNKNOWN；禁止将其设置 READY。建议施工只选全部前置 READY 或 ACCEPTED 的一个最小节点，不开新范围。
