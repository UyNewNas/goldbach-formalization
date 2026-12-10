# F041 / F043 原子级证明义务蓝图（设计审查版，禁止施工）

审计基线 1c0d0afb3158542e6f152d79a919c4f61e51790f；分支 codex/line-b-m001-actual-s1-20261201。机器可读清单：[JSON](./F041_F043_ATOMIC_PROOF_BLUEPRINT_20261210.json)，共 104 个设计节点、253 条依赖边；104 是设计层节点数，不是严格验收的原子总数，也不是完成度。所有节点目前 construction_ready=false。仅已验证 ID 唯一、引用存在、无环与输入组引用存在；数学完备性与实际覆盖仍未证。

## 停止规则

1. 每次拆解均问：是否还可拆成独立必要事实？若能，继续递归；单一实际调用可为原子，不为每条 tactic 制造新定理。2. 所有输入逐条冻结 exact type、量词、对象 identity、常数、供应者与实际证据；隐式 typeclass 不漏。3. 外部 theorem 本体按原稿边界停止，只检查适用性，不补造新公理。4. 未找到证明的数学缺口为 MATH_GAP，不能标原子完成；未枚举实际覆盖为 FRONTIER，不能施工。5. 节点需 ATOMIC_REVIEW_PASS + INPUTS_COMPLETE + READY 才进入施工。6. 已验收声明只复用，不再拆成重编译任务。7. 历史条件证明、隔离编译、生产闭包分别标记。

## 状态

- GATE: 8
- REUSE_AUDIT: 34
- FRONTIER: 8
- SOURCE: 44
- EXTERNAL_APPLICATION: 7
- REUSE_ACCEPTED: 2
- VERIFY_BLOCKED: 1

八个未过设计门：A10/A14/A19/A21（实际同谱族存在及绑定）、P01/P13/P57/P62（实际全族和余域覆盖）。这是阻塞清单，不是八个已完整拆解的原子。

## 输入合同索引

- **L**：冻结稿 b09e5791235ea2249ebc100db9d728251b276efa paper/release-20261106/en/argument.tex:16–194；F041 eq:current-medium-conclusion 第66行、F043 eq:current-PP 第114行、F042 HB 第176行；short/docs/FORMULA_LOCK_1106.md 与 FORMULA_SUPPLIER_MAP.tsv。S1 b=3/4、S2 b=0.74816865，不改变原公式。
- **M**：ImbalancedChen/Part3DistributionTargets.lean@178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6：MediumAtom、factorCarrier、discrepancy、signedError、MediumAdmissible、UniformAuxiliarySW、RestrictedMediumObligation/Target、primeProductSignedError、UniformPrimeProductTarget；以原 type 全量词为准。
- **S**：B_EXTERNAL_INPUTS.json canonical_lean_contract 全文与 B-EXT-S01–S08；P3BM001ActualMediumClassicalSpectralReturn.lean@3176576378d6e4c145794a96984889b78229c589。每正整数 level z、trivial character、cusps infinity/1、M/H/E、t/khol/lambda、RM/RH/RE、regularMeasure/signedRow/spectralCut/tau；7 常数 Creg,CR,CE,CA,CJ,DN,DM；J0≥2，δ=min(1/4,((σ/280)/8)/(44(κ+120)))。S01 trace/Drappeau 4.3/4.5 Pascadi E；S02 gap/Kim–Sarnak App2 Prop2；S03 regularPacket ABL 3.1–3.2 (3.3)；S04 exceptionalPacket ABL+gap；S05 regularSieve Drappeau4.7/Pascadi H；S06 exceptionalFixed Pascadi A；S07 exceptionalAverage Pascadi J；S08 test Pascadi D。
- **F**：evidence/f041_maass_oldspace_binding_20261210/SameFamilyOldspaceRootCandidate.lean 与 SAME_FAMILY_OLDSPACE_ROOT_DIAGNOSTIC_20261210.md；candidates/f041_same_family_root_20261209/README.md。真实 U/eigenvalue/MemLp/cusp zero/ON/complete/C2/PDE；oldspace OB/OI/OD、obIdx/obEll/obEigen/obS/E/F/obUnit/Xi/Expand/obBasisRep、D/hDLP/hDu/hDPDE/obDilationRep/obLam/signed obABL。H 同样有原正交基、归一化、packet；连续/残余必须是同 trace。
- **A**：argument.tex:117–194 和 coefficient appendix：固定原有限因果策略，物理 λ、辅助 ℓ_aux；full/selected-complement squares；prime labels、重复槽、M_j/M_all；small/rough 唯一 attachment；全局 squarefree，固定 power comparison，原 cap；不得把 cover 当物理 λ。
- **W**：prime-products appendix：原 rank、product O(N)、固定 polylog mixed Euler derivatives、无额外 arithmetic filter；smooth trim below 2N^(1−κ0)，complete x≈N；固定 Kmom 再选 κ/κ0/ζ；HB order3、原 dyadic charts、Fourier L1、prime-power residual；原 W/owner/slot。
- **Q**：P4AUpperTaggedBetaAttachment.support/rho、P1Full87ActualTaggedCoefficient.rho、P3BActualMediumFamily.Row、P3BActualMediumAtomSum/Complement/Kernel；keep/tag/first/occupied/order/pair、cap=N、w,z=N^(19/96),tau,L；q>0、gcd(q,N)=1、rho!=0 支持 hCap，same signed rho；small/rough product injectivity、exact primitive mean。
- **R**：evidence/f043_deep_mobius_20261209/DIRECT_FULL_PROJECTION_20261210.md；FULL_LOW_PROJECTION、FULL_PROJECTION_CUTOFF/MODE/UPPER_ACCEPTANCE；ACTIVE_RAW_ALGEBRAIC_REMAINDER_HANDOFF。P=17,R=floor(sqrt(N)/log(N)^(P+2097160)),D=floor(N^(191/384)),C=max(R,D),Qcap=floor(N^(3/5))；原 width/delta 量词及 wideBrun/oneBrun 排除。
- **J**：evidence/f043_deep_mobius_20261209/PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT、SMOOTHING_ROW_ACTUAL_CONSUMER_HANDOFF、MIDDLE_FREQUENCY_MODULUS_RECIPROCITY_PAYMENT。锁定 .12/.32/.56 槽型，充分 box [0.119,0.121]×[0.319,0.321]×[0.559,0.561]；实际 occupied/first/role、product O(N)；固定 owner 矩形与 Brun c，q-independent a(m),f(n)，norm≤1，d=c*m，M,X,Y；q∈(l,u]，Qdyadic≥N^.58，H=floor N^.54，k cut N^.12，Qcap≤N^.6。
- **Z**：evidence/f043_deep_mobius_20261209/ReciprocalPhysicalPairBound.lean、WeightedReciprocalPrefixCandidate.lean、ReciprocalActualMaskedPairPhase.lean、ReciprocalSignedZeroGcdLogBudget.lean、ReciprocalPhysicalOffdiagAggregate.lean；g=gcd(n,n'),a=n/g,b=n'/g,L=lcm(dn,dn'),C=Nk(b−a),P=literal masked phase；d,n,n',N>0,n≠n',k≠0,l<u。
- **V**：原稿已登记普通 complete Kloosterman Weil、Ramanujan、除数次幂、totient harmonic、SW/BV 等的原适用范围；pinned MathlibNt.LiLiuPrereqFouvryCompleteWeil、LiLiuPrereqFouvryTauPointwise。不得引入未登记外部谱/Weil 假设。
- **E**：源 Git blob、Lean4.33.0-rc1@62eed1db4d67327ec8120be05f1a1b0847d74561、Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1、upstream goldbach 09b97db5764ade1246bfb77206baa1b124760958、olean/ilean SHA256、LEAN_PATH、strict warningAsError、leanchecker、reimport/#print axioms、type/value DAG、archive/restore；基础公理白名单。

## 设计节点（按依赖关系调度，不按编号机械施工）

| ID | 当前分类 | 前置 | 输入合同 | 目标 | 原始供应者/来源 | 是否还能拆/停止依据 |
|---|---|---|---|---|---|---|
| B00 | GATE | — | L, M, E | 冻结根声明、S1/S2 和分支 | 公式锁及目标 type | 唯一根身份 |
| B01 | GATE | B00 | L, V, S | 锁原外部输入边界及版本、每项前提和结论 | B_EXTERNAL_INPUTS.json、analytic appendix | 一次来源审计；不重证稿外本体 |
| B02 | GATE | B00 | E | 建立源码/对象/声明/回执/消费者索引 | 历史 receipts、ROOT_CONSUMPTION | 每个已知供应者证据身份；不重新构建 |
| B03 | GATE | A35, P65 | E, L | F044/F045/F050/F051/hUpper及 C 的 exact consumer handoff，仅审查依赖，不施工其他公式 | 原下游根 | 一次真实消费检查 |
| A01 | REUSE_AUDIT | B00, B02 | M | 三重物理乘积 signedError 等于原 discrepancy | MediumAtom.signedError/discrepancy | 一条定义等式 |
| A02 | REUSE_AUDIT | A01 | M, L | σ,κ,c0,x,scale,residue 及 U,V,Qj 的正性范围 | MediumAdmissible/RestrictedMediumObligation | 逐字段实例核对 |
| A03 | REUSE_AUDIT | A02 | M, L | 四条严格 scale gates，含两条7/32幂 | MediumAdmissible | 每独立不等式按 atom 实例验收 |
| A04 | REUSE_AUDIT | A02 | M, W | alpha 粗糙/一有界、beta divisor^B、三 gamma 一有界和非零互素 | MediumAdmissible | 逐实际字段；禁止任意 beta 当 SW |
| A05 | REUSE_AUDIT | A04 | M, W, V | UniformAuxiliarySW 的实际族及固定 C0 | Part3RoughAuxiliarySW、P3BM001AuxiliarySWConsumer | 一个原 SW contract |
| A06 | REUSE_AUDIT | A02, A03, A04, A05 | M, S, E | E1 原误差与统一 log 预算 | Part3E1CompletedAggregate | 已有声明核验 |
| A07 | REUSE_AUDIT | A02, A03, A04, A05 | M, S, E | E2 Poisson/BDH 及原物理回传 | evidence/f041_E2_return_20261203 | 一个原 E2 return |
| A08 | REUSE_AUDIT | A02, A03, A04, A05 | M, S, E | E3 cell/W2/W3/W4、原对角与回传 | evidence/f041_E3_cell_return_20261203；F041_ACTUAL_W*_AUDIT | 逐已有必要边核验，未付边再拆 |
| A09 | REUSE_AUDIT | A07, A08 | M, S | 实际 signed Poisson block→Eq25 | f041ActualBeta_signedPoissonBlock_return_physical；f041RestrictedMedium_of_actual_signed_Eq25 | 原 return 接口 |
| A10 | FRONTIER | B01, B02 | F, S | 真实 quotient 上同一完整 Maass cusp family 存在性：U/eigenvalue/L2/cusp-zero/ON/complete/C2/PDE | SameFamilyOldspaceRootCandidate；actual_maass_basis_fourier_rows_of_quotient | 八项 raw 前提逐项找源；不是已可施工原子 |
| A11 | REUSE_AUDIT | A10 | F, S | 同一 U 的 actual Fourier rows RM/RE、DI 归一化 | actual_maass_basis_fourier_rows_of_quotient | 一次真实 row 提取 |
| A12 | SOURCE | A10, A11 | F, S | λ≥1/4 ordinary 与 λ<1/4 exceptional 同族分割 | SameFamilyOldspaceRootCandidate | 一次 predicate restriction |
| A13 | EXTERNAL_APPLICATION | A12, B01 | F, S | exceptional finite Fintype；countable/measurable 实例对应实际族 | 原 same-family candidate、经典 finiteness | 实际外部有限性及实例，分别验收 |
| A14 | FRONTIER | A10, B01 | F, S | 真实 oldspace OB/OI/OD 存在、obIdx、block eigenvalue、obS/E/F、Xi expansion、quotient representatives、D Fourier/PDE、Hecke rows | SameFamilyOldspaceRootCandidate；ABL 3.1–3.2/(3.3) | 按存在性、代表元、归一化、signed row 递归拆，不得由 packet 界倒推 |
| A15 | SOURCE | A14, A11 | F, S | oldspace dilation level z normalization 与 obBasisRep/obDilationRep row 一致 | 原 same-family candidate | 一条原代表元身份 |
| A16 | SOURCE | A14, B01 | F, S | Xi uniform bound、d\|z/Q1、原索引数/零延拓 | ABL (3.3), eps=1/8；oldspace diagnostic | 一个统一 coefficient bound |
| A17 | SOURCE | A15, A16 | F, S | 原 signed obABL：n:Nat、s=±1、A coprime z,n、原 dephase | 修复9f8c406；SameFamilyOldspaceRootCandidate | 一次原 signed row 绑定 |
| A18 | SOURCE | A12, A13, A14 | F, S | ordinary/exceptional block restriction、同 eigenvalue、W^tau 不改 | SAME_FAMILY_OLDSPACE_ROOT_DIAGNOSTIC | 一次同族权保持；scratch 不算验收 |
| A19 | FRONTIER | B01, B02 | F, S | 真实 holomorphic space/weight/oldspace ON/normalization/measure、H/RH 实际存在 | f041_holomorphic_*_20261209 | 按存在、基、谱行、测度逐前提绑定；对角不替代 trace |
| A20 | SOURCE | A19 | F, S | 同 H row 的 packet assembly、原 measure 1/(2π)、2 i^k moment(k−1)，负号无 H | holomorphic_packet_assembly/measure/oldspace | 一次原 measure/row 接口 |
| A21 | FRONTIER | B01, A11, A19 | F, S | 实际 continuous/Eisenstein/scattering/residual，原 measure、收敛和逐 cusp 可积性 | f041_continuous_packet_20261208；f041_trace_gap_applications_20261208 | 区分外部定理本体和稿内绑定；未核实前不能继续拆出新理论 |
| A22 | SOURCE | A09, A11, A20, A21 | M, F, S | 原两 cusp、Fricke c sqrt(z)、gcd(c,z)=1、m≠0,n>0、signed mark、e(m/z) 去相位仅一次 | Drappeau (4.13)–(4.19)；S01 | 一条真实几何等式 |
| A23 | EXTERNAL_APPLICATION | A22, A21, B01 | S, F | S01 trace：同一实际 M/H/E family、正负号、finite levels、原 measure、绝对收敛与积分 | Drappeau Lem4.3/4.5、Pascadi E | 外部本体停止拆；实际前提全绑定 |
| A24 | EXTERNAL_APPLICATION | A12, A13, B01 | S, F | S02 gap：975/4096≤λ<1/4、同一 exceptional label、tau≤7/32 | Kim–Sarnak App2 Prop2 | 一项原外部界 |
| A25 | SOURCE | B01, A09 | S, M | 原 spectralTest 支撑、jet order、Y0>0、两符号、J0=4可用 | B-EXT-S08、trace_gap review | 原 test identity 与 jet 输入 |
| A26 | EXTERNAL_APPLICATION | A25, B01 | S | S08 test：低段 (1+abs(logY0))/(1+Y0)、高段 1/(abs(r)^2 sqrt(abs(r)))+Y0/abs(r)^3 | Pascadi Lem D | 两区间应用分别验收，外部本体不重证 |
| A27 | EXTERNAL_APPLICATION | A11, A20, B01 | S, F | S05 regularSieve：两 cusp/符号、J⊂(L,2L]、V≥1,L≥1/2、same rows、MemLp、(zLV)^δ(V²+L/z)与DN/DM | Drappeau4.7/Pascadi H | ordinary/H 及 MemLp 与数值界分别应用 |
| A28 | SOURCE | A17, A18, A20, A27 | S, F | S03 regularPacket：同一 J,b,A,z,s,V,dephase，CR(zA)^δ A^(7/32) | ABL；ActualRegularOldspaceApplicationCandidate | 原两类 packet 聚合，不从对角推出 |
| A29 | SOURCE | A17, A18, A24 | S, F | S04 exceptionalPacket：same levels/λ、W≥0、dephase、CE(zA)^δ A^(7/32) | ABL；ActualExceptionalOldspaceApplicationCandidate | 一次原 weighted aggregation |
| A30 | EXTERNAL_APPLICATION | A11, A12, A13, A24, B01 | S, F | S06 exceptionalFixed：cusp1、L≥1/2、X=max(1,z/L)、tau=2θ、两符号和 CA 固定 | Pascadi A | 一个实际外部应用 |
| A31 | EXTERNAL_APPLICATION | A11, A12, A13, A24, B01 | S, F | S07 exceptionalAverage：∞、完整共同区间、共同 ω、finite levels、X=max(N,Q²/N)、CJ 固定 | Pascadi J | 一项实际应用；不将任意 subset 当完整区间 |
| A32 | SOURCE | A23, A24, A26, A27, A28, A29, A30, A31 | S, E | 唯一 ClassicalInputs，7 常数先固定、8 字段全部供给 | canonical contract、OrdinaryTestApplicationCheck | 一次结构组装，无第九项 |
| A33 | REUSE_AUDIT | A32, A09, A03 | S, M | 原 regular/exceptional K 预算、ε/η/δ 及 signed physical return | f041ActualFullCusp_packet_estimate_of_native_classical_losses | 已有预算不重做 W4 |
| A34 | REUSE_AUDIT | A33, A06, A07, A08, A05 | S, M | E1/E2/E3 汇总，任意 A、统一 C,x0 | f041RestrictedMedium_of_classical_spectral_inputs | 原 root call + type/value audit |
| A35 | GATE | A34, B02 | L, E | F041 原 RestrictedMediumObligation 验收，区分外部契约相对证明与完整 Lean 闭合 | RestrictedMediumTarget | 任何实际字段未付保持 OPEN |
| P01 | FRONTIER | B00, B02 | L, A, W, Q | 完整 F043 actual consumer family census：upper/lower/marked/descendants/switched，各 rank/policy/W/Q/rho | UniformPrimeProductTarget；argument.tex117–119 | 逐实际 consumer id 枚举；覆盖未证不能称原子 |
| P02 | REUSE_AUDIT | P01 | A, Q | 原 causal policy、ordinary descendants、实际 keep/tag、same rho 双项及物理 support | P1Full87ActualTaggedCoefficient、P4AUpperTaggedBetaAttachment | 每族身份等式 |
| P03 | REUSE_AUDIT | P02 | A, Q | small/rough 唯一乘积注入与 small beta attachment | SmallRoughAttachment、P3BActualMediumAtomSum | 一个原 product map |
| P04 | REUSE_AUDIT | P02 | A, W | 全平方及 selected-complement square，cover≠physical cap | coefficient appendix、P3BF043FallbackCoverAudit | 每 box 每门；fallback 失败独列 |
| P05 | REUSE_AUDIT | P03, P04 | A, Q | 重复标签 factorial M1M2M3/Mall、marked multiplicity、gamma norm≤1、exact tensor | P3BActualTaggedGroupTensor | 一个张量等式/标量 |
| P06 | REUSE_AUDIT | P02, P03 | A, Q, V | 全局 squarefree comparison removal 的 fixed-power error，ρ 不变 | coefficient appendix、原 support cut | 一个真实差值预算 |
| P07 | REUSE_AUDIT | P01 | W | 每族 smooth W 许可、product O(N)、mixed derivative、无额外 arithmetic filter | PP appendix、actual computed W | 逐族许可核验 |
| P08 | REUSE_AUDIT | P07 | W, V | small-product trim 与 exact smooth dyadic partition，complete x≈N | P3BPrimeProductSmallTrim/All16PrimeProductSmallTrim | trim/partition 各自核验 |
| P09 | REUSE_AUDIT | P08 | W, V | 原 HB3 三 order signed identity、Z=(2R)^(1/3) | F042、P3BActualHBSelectedOccurrence | 每原 group 复用一条恒等式 |
| P10 | REUSE_AUDIT | P09 | W, Q, V | proper-prime-power residual、roughness、original group scale、prime slot 顺序 | singleton chart return、HB evidence | 一项真实残差 |
| P11 | REUSE_AUDIT | P07, P08, P09 | W, Q | 原 smooth chart Fourier separation、integrable L1、retained/tail | P3BActualSmoothBlockOrders、computed W Fourier | 原 Fourier 等式与尾预算分别验收 |
| P12 | REUSE_AUDIT | P09, P11, P05 | M, W, Q | 每 occupied row 的 selected/remaining occurrence/owner、complete scale、Medium admissibility+SW | P3BM001ActualHBBoxSW/WBoxAdmissibility；ActualMediumFamily/AtomSum | 每真实 row 的 hAdm 与 hSW |
| P13 | FRONTIER | P01, P04, P12 | A, Q, W | 穷尽 row×modulus×owner×rank×frequency；Medium/firstMedium none/fallback/Brun/物理 cap/zero/nonzero/真实 complement | Full87NoMedium、FallbackCoverAudit、full projection | 需证明 union=原 support 且 multiplicity/overlap 可控；未枚举不施工 |
| P14 | REUSE_AUDIT | P13, A35, P12 | M, Q | 合法 Medium cell 的真实 F041 应用 | P3BActualTaggedRegularMedium/RegularSum | 一个符合 gates 的实例 |
| P15 | REUSE_AUDIT | P13, B01 | V, Q, W | below-half BV、低 rank/模数、同支撑/mean | f043_actual_joint_below_half_20261203 | 原范围付款 |
| P16 | REUSE_AUDIT | P13, P09, P11 | Q, W, V | actual one-long Brun，signed upper/lower gap、exact mean | P3BActualOneBrunRetainedModes/WideOneBrunRetainedModes | 一项原许可实例；负下多项式不作正积 |
| P17 | REUSE_AUDIT | P13, P09, P11 | Q, W, V | actual two-long Brun eligible、no-medium、零轴取消、short power | P3BOriginalFull87NoMediumRetainedModes.eventually_original_full87_occupied_noMedium_retainedMode_logAccuracy；B29 | 已有局部范围，非全 PP |
| P18 | REUSE_AUDIT | P13 | Q, R, E | conductor/subhalf/loghalf 已付范围、原 cut/same rho | f043_conductor_band/loghalf_20261208 ROOT_CONSUMPTION | 现成条件回传核验 |
| P19 | REUSE_AUDIT | P18 | Q, R | full beta projection：T_d=sum norm(beta)，carrier identity、统一阈值界 | eventually_owner_lowBeta_lowProjection_logAccuracy；FULL_LOW_PROJECTION_ACCEPTANCE | 一条身份及原界 |
| P20 | REUSE_AUDIT | P19 | Q, R | H0−HR=LR，q≤R 时 HR=0，C=max(D,R)，差≤468K0 N/log^17N | FULL_PROJECTION_CUTOFF/MODE/UPPER_ACCEPTANCE | 逐有限等式现成复用 |
| P21 | GATE | P20, P13 | Q, R | 真实 full projection high-q residual；E−paid slice 的物理补集/不重计 | UpperActiveRawAlgebraicRemainderCandidate；ACTIVE_RAW_HANDOFF | 优先整行覆盖；旧 slice 非必需则不施工 |
| P22 | SOURCE | P21 | Q, J | .12/.32/.56 原 selected Möbius、unit、two free slot、实际 row/owner membership | SMOOTHING_ROW_ACTUAL_CONSUMER_HANDOFF；Row.selected_gate | 一次真实 role binding |
| P23 | SOURCE | P22, P03 | Q, J | owner-specific Q_d 精确重排、D<q、target coprime、nonzero rho、cell exclusions、signed coeff | ownerHighAbove_zero_eq_signed_physical candidate | 一条 signed reindex |
| P24 | SOURCE | P22, P09, P11 | J, W | 同 owner 固定矩形/quotient I,J、原 Brun divisor c、f(n),a(m) norm≤1；q-dependent 权在外 | attachMediumOwner_beta_eq_mixed_sum、owner/Brun notes | 固定性、profile bound、c 逐项 |
| P25 | SOURCE | P22, P24 | J, Q | 实际 scale box、product O(N)、c=N^o(1)、M/X/Y 上下界、active hCap | SMOOTHING_ROW_ACTUAL_CONSUMER_HANDOFF | 每个尺度一项，不能从宽松 box 推 product O(N) |
| P26 | REUSE_AUDIT | P24, P25, P17 | J, Q | owner strip、Brun gap、q≤N^.58 payment (.991) | OWNER_TWO_LONG_BAND_PAYMENT、DIRECT_FULL_BRUN_GAP_PAYMENT | 三个独立预算 |
| P27 | SOURCE | P24, P25 | J | 整数 B_H，W=1_J*B_H；0≤W≤1、质量、正 support | BOX_SMOOTHING_FOURIER_IMPLEMENTATION | 三性质分项验收 |
| P28 | SOURCE | P27 | J | 差 W−1_J 两端支撑≤2(H−1)，含短/空区间 | BOX_SMOOTHING_BOUNDARY_COUNT | 一项精确边界计数 |
| P29 | SOURCE | P28, P25 | J, Q, V | 边界非碰撞 cmnv≠N：τ(abs(cmnv−N)) 与三元 support | BOX_SMOOTHING_SIGNED_BOUNDARY_IMPLEMENTATION | 一个非碰撞预算 |
| P30 | SOURCE | P28, P25 | J, Q, V | 边界碰撞 cmnv=N：d3(N/c)，若不整除为空，q count≤N^.6 | 同一 boundary proof | 一个碰撞预算 |
| P31 | SOURCE | P28, P25 | J, Q, V | 边界 primitive mean ∑1/φ(q) 与原 signed masks | 原 totient supplier | 一项 mean 预算 |
| P32 | SOURCE | P29, P30, P31 | J | 边界 correction .982 power，原 signed difference | PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT | 一次三项相加 |
| P33 | SOURCE | P27 | J, V | 周期化 W，normalized DFT dW=dJ·Hhat，任意 q | BOX_SMOOTHING_FOURIER_IMPLEMENTATION | 一条卷积 DFT 恒等式 |
| P34 | SOURCE | P33 | J, V | 非零频 norm dW≤min(cardJ/q,1/t)min(1,q/(Ht)) | 原 sharp geom supplier | 两个现成界相乘 |
| P35 | SOURCE | P33, P23 | J, Q | 原 congruence Fourier expansion，非unit cmn 两项均零；k=0 为 cardJ/q−C_W/φ(q) | primitive mean 与 Fourier expansion | 一条真实 signed identity |
| P36 | SOURCE | P35, P27 | J, V | C_W−cardJ·φ(q)/q 的绝对值≤τ(q) | translated interval inclusion-exclusion | 一个零频 correction |
| P37 | SOURCE | P36, P25 | J, Q, V | 零频 MX∑τ(q)/φ(q) sublinear | totient/divisor 原供给 | 一次 k=0 aggregate |
| P38 | SOURCE | P34, P35, P25 | J, Q | 高频 k≥N^.12 的 q/(H k²) tail、trivial MX，.982 | smoothing section5 | 一项平滑尾和 |
| P39 | SOURCE | P34, P35, P24, P25 | J, Q | 低中频非零 k，dyadic q band、k block independent of q、1/K 权及 O(K) signed k | smoothing section4 | 一次实际 block split 与 clipping |
| P40 | SOURCE | P39 | J, Q | q-dependent rho,dW 只移出 norm，Cauchy in q；mask 仅对非负量扩张 | MIDDLE_FREQUENCY_MODULUS_RECIPROCITY_PAYMENT | 一次 triangle+Cauchy，不改变 T_q |
| P41 | REUSE_ACCEPTED | B02 | Z, V, E | 已验收公共分母、实际 signed pair、literal mask、sharp prefix、Abel、weighted reciprocal、single physical pair | 5b4ec522e4e0499baa232ee9cb602c93 strict2.83s kernel5.65s import PASS | 复用已有对象，归档待核 |
| P42 | REUSE_ACCEPTED | B02 | Z, V, E | actual signed zero GCD log sum，Icc1U、非负 diagonal majorant | reciprocal_actual_signed_zero_gcd_sum_log_le；SIGNED_LOG_ACCEPTANCE_AND_WEIL_AUDIT | 直接复用 |
| P43 | VERIFY_BLOCKED | P41, P42 | Z, J, E | 实际 offdiag sum≤V(cardI²B+(u−l)U(τ(N abs k)(1+log U))²)，I⊆Icc1U、V/B非负和统一 | ReciprocalPhysicalOffdiagAggregate.lean；44052d6efe294f63b8c3f548eb4d362f exit124 no diagnostic | 先诊断 import 资源，不能盲重试 |
| P44 | SOURCE | P25, P41 | J, Z | L=lcm(dn,dn')≤dnn'≤N^(.763+o(1)), L≥2 | 原 L 公式与 scale box | 一项 uniform L cap |
| P45 | SOURCE | P25, P41 | J, Z | abs(C)/L=abs(Nk)·abs(1/(dn)−1/(dn'))，d,n_min 正下界 | common denominator identity | 一项真实 ratio bound |
| P46 | SOURCE | P45, P39 | J, Z | V=1+2πabs(C)/(L(l+1))≤N^(.102+o(1)) | scale box section4 | 一个统一 variation cap |
| P47 | SOURCE | B01, P44 | V, Z | ∀ε>0 ∃C>0 ∀L>0 τ(L)^2≤C L^ε；N abs k 同一供给 | fouvryTau_two/fouvryTau_sq_le/fouvryTau_le_const_rpow；ReciprocalDivisorSquareSubpower.lean | 核对并修复逐 L 存在 C 的量词；不在本轮施工 |
| P48 | SOURCE | P44, P47 | J, Z, V | B=2τ(L)^2sqrt(L)(1+log L)≤N^(.3815+o(1)) | sharp prefix 与 scales | 一个统一 B cap |
| P49 | SOURCE | P25, P42, P47 | J, Z, V | U(τ(N abs k)(1+log U))²≤N^(.321+o(1)) | actual zero budget 与 uniform divisor | 一项零频 cap |
| P50 | SOURCE | P40, P41 | J, Z | 精确 ∑q norm(T_q)^2 展开；conj phase、f(n)conj f(n')、双 mask 与 physical pair、有限交换 | 原 T_q、reciprocalPhysicalPair | 一条实际平方等式，不能用 pair norm sum 代替 |
| P51 | SOURCE | P50, P25 | J, Z | 对角 n=n'：norm(f(n))²≤1、unit mask≤1，≤(u−l)cardI | 原 T_q 与固定 I | 一项实际对角预算 |
| P52 | SOURCE | P50, P43, P46, P48, P49 | J, Z | 非对角 f(n)conj f(n')≤1 in norm，与原有限汇总结合 | ReciprocalPhysicalOffdiagAggregate | 一项实际 offdiag aggregate |
| P53 | SOURCE | P51, P52, P25 | J | 完整二阶矩 N^(1.1255+o(1))，对角与非对角、V .102 | scale box | 一次 exponent budget |
| P54 | SOURCE | P53, P40, P39 | J | Cauchy、m 与 signed k blocks，低中频 ≤N^(.98375+o(1)) | scale box | 一次返回原 signed constituent |
| P55 | SOURCE | P26, P32, P37, P38, P54 | J, Q | 原 unsmoothed constituent 全频全 q cap power saving，Brun/Abel/divisor/chart costs | PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT | 一次全频/低模数并集；旧5978 不重计 |
| P56 | SOURCE | P55, P23, P25 | J, Q, R | 真实 owner mode、≤13 owners、modeScalar log²、统一 A、原 hTail scope | SMOOTHING_ROW_ACTUAL_CONSUMER_HANDOFF；ownerBank_card | 一次真实 owner return，不是全余域 |
| P57 | FRONTIER | P21, P13, P56 | Q, J, A, R | 其他实际 row/模数/owner complement、nonclustered fallback、原 selected gate 不适用区、未付 raw parity/sparse/dense | P3BF043FallbackCoverAudit、NONCLUSTERED_FALLBACK_OBSTRUCTION、ACTUAL_SPARSE_PHYSICAL_MODULI_PAYMENT、ACTIVE_RAW_HANDOFF | 完整剩余格未枚举；每格生成实际子DAG 或 MATH_GAP |
| P58 | GATE | P57, P56, P21 | Q, R | 完整 full projection hTail；upper A=17 与一般 PP 任意 A 区分 | UpperFullProjectionApplicationCheck/UpperActiveRawAlgebraicRemainderCandidate | 证明 residual=已付∪剩余且逐项付款 |
| P59 | REUSE_AUDIT | P01, P07, A35 | Q, W, E | C P1 singleton 原 jointSupport/jointPresievedSigma/deletionMask signed PP | eventually_actual_p1_signed_smooth_singleton_PP | 已有条件实例，不能推广 moving lower |
| P60 | REUSE_AUDIT | P01, P07, A35 | Q, W, E | C P1 paired signed PP、原 marked mesh 与补集 | eventually_actual_p1_signed_smooth_paired_PP | 已有条件实例 |
| P61 | REUSE_AUDIT | P59, P60 | Q, W | original joint upper AP+centre、switched fallback | eventually_actual_p1_original_joint_upper_paid | 仅 P1 joint |
| P62 | FRONTIER | P01, P02, P07, P13 | A, W, Q | 其他 actual lower/marked/descendants/switched/unpaired U10/U11、moving cutoff 同 Q/rho，逐消费端匹配 | P1 joint receipt、P3BActualRetainedMoving* | 逐真实族 coverage gate；不可借 upper 推 lower |
| P63 | SOURCE | P14, P15, P16, P17, P18, P58, P59, P60, P62 | L, Q, W | 每实际族 local pieces 返回 labelledPrimeTuples、重复槽、complete product、same signed rho、exact primitive mean | PP appendix；primeProductSignedError | 逐族一条 return identity |
| P64 | SOURCE | P63, P06, P08, P10, P11 | W, A, Q | 有限 atom/owner/mode/mesh/log costs，任意 A 后选 stronger A'，统一 C,N0 | argument.tex185–194 | 逐族 quantifier order |
| P65 | GATE | P64, A35, B02, P01 | L, M, E | F043 UniformPrimeProductTarget 每个 admitted family，实际 consumers 可消耗，S1/S2 分列 | canonical target 和 type/value DAG | 所有族覆盖台账无空白才闭合 |

## 真实候选入口逐输入账本

以下从固定 Git blob 抽取原声明签名，按 binder 块列出，未进行 Lean elaboration；不是所有局部证明上下文的最终语义闭包。原始 exact header 与每项完整类型在 JSON 中保留。每项未验收，不得默认已供给。

### F041_same_family_candidate

源：`docs/source-only/20261129-p3b-pp-hdistribution/evidence/f041_maass_oldspace_binding_20261210/SameFamilyOldspaceRootCandidate.lean`，blob `1b629bbcff6eb253d97d4378763c613e515e3bdf`。参数块 58，raw premise 块 23。

| 输入 ID | 原 binder | 所属节点/边界 | 状态 |
|---|---|---|---|
| I41-P01 | ι | A32 | REVIEW_REQUIRED |
| I41-P02 | F | A32 | REVIEW_REQUIRED |
| I41-P03 | B C₀ J₀ | A32 | REVIEW_REQUIRED |
| I41-P04 | σ κ c₀ | A32 | REVIEW_REQUIRED |
| I41-P05 | hJ | A32 | REVIEW_REQUIRED |
| I41-P06 | hσ | A32 | REVIEW_REQUIRED |
| I41-P07 | hσmax | A32 | REVIEW_REQUIRED |
| I41-P08 | hκ | A32 | REVIEW_REQUIRED |
| I41-P09 | hκmax | A32 | REVIEW_REQUIRED |
| I41-P10 | hc₀ | A32 | REVIEW_REQUIRED |
| I41-P11 | hAdm | A32 | REVIEW_REQUIRED |
| I41-P12 | hSW | A32 | REVIEW_REQUIRED |
| I41-P13 | JMaass | A10 | REVIEW_REQUIRED |
| I41-P14 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P15 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P16 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P17 | eigenvalue | A10 | REVIEW_REQUIRED |
| I41-P18 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P19 | U | A10 | REVIEW_REQUIRED |
| I41-P20 | hU | A10 | REVIEW_REQUIRED |
| I41-P21 | hZero | A10 | REVIEW_REQUIRED |
| I41-P22 | hMaassOrth | A10 | REVIEW_REQUIRED |
| I41-P23 | hComplete | A10 | REVIEW_REQUIRED |
| I41-P24 | hu | A10 | REVIEW_REQUIRED |
| I41-P25 | hPDE | A10 | REVIEW_REQUIRED |
| I41-P26 | ν | A19 | REVIEW_REQUIRED |
| I41-P27 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P28 | ιH τH | A19 | REVIEW_REQUIRED |
| I41-P29 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P30 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P31 | S | A19 | REVIEW_REQUIRED |
| I41-P32 | e | A19 | REVIEW_REQUIRED |
| I41-P33 | f | A19 | REVIEW_REQUIRED |
| I41-P34 | ξ | A19 | REVIEW_REQUIRED |
| I41-P35 | lam | A19 | REVIEW_REQUIRED |
| I41-P36 | OB | A32 | REVIEW_REQUIRED |
| I41-P37 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P38 | OI OD | A32 | REVIEW_REQUIRED |
| I41-P39 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P40 | typeclass | A32 | REVIEW_REQUIRED |
| I41-P41 | obNonempty | A14 | REVIEW_REQUIRED |
| I41-P42 | obIdx | A14 | REVIEW_REQUIRED |
| I41-P43 | obEll | A14 | REVIEW_REQUIRED |
| I41-P44 | obEigen | A14 | REVIEW_REQUIRED |
| I41-P45 | obS | A14 | REVIEW_REQUIRED |
| I41-P46 | obE | A14 | REVIEW_REQUIRED |
| I41-P47 | obF | A14 | REVIEW_REQUIRED |
| I41-P48 | obUnit | A14 | REVIEW_REQUIRED |
| I41-P49 | obXi | A14 | REVIEW_REQUIRED |
| I41-P50 | obExpand | A14 | REVIEW_REQUIRED |
| I41-P51 | obBasisRep | A14 | REVIEW_REQUIRED |
| I41-P52 | D | A14 | REVIEW_REQUIRED |
| I41-P53 | hDLP | A14 | REVIEW_REQUIRED |
| I41-P54 | obDilationRep | A14 | REVIEW_REQUIRED |
| I41-P55 | hDu | A14 | REVIEW_REQUIRED |
| I41-P56 | hDPDE | A14 | REVIEW_REQUIRED |
| I41-P57 | obLam | A14 | REVIEW_REQUIRED |
| I41-P58 | Xi0 CD CB XiM CA CJ CSieve | A32 | REVIEW_REQUIRED |
| I41-R01 | _hOrth | A19 | REVIEW_REQUIRED |
| I41-R02 | _hSpan | A19 | REVIEW_REQUIRED |
| I41-R03 | _hf | A19 | REVIEW_REQUIRED |
| I41-R04 | _hExpand | A19 | REVIEW_REQUIRED |
| I41-R05 | _hCoeff | A19 | REVIEW_REQUIRED |
| I41-R06 | _hCardBasis | A19 | REVIEW_REQUIRED |
| I41-R07 | _hCardDilations | A19 | REVIEW_REQUIRED |
| I41-R08 | _hLam | A19 | REVIEW_REQUIRED |
| I41-R09 | _hABL | A19 | REVIEW_REQUIRED |
| I41-R10 | _hD | A26 | REVIEW_REQUIRED |
| I41-R11 | _hB | A26 | REVIEW_REQUIRED |
| I41-R12 | _hRawMaass | A27 | REVIEW_REQUIRED |
| I41-R13 | _hRawHolomorphic | A27 | REVIEW_REQUIRED |
| I41-R14 | _hRawContinuous | A27 | REVIEW_REQUIRED |
| I41-R15 | _obCoeff | A14 | REVIEW_REQUIRED |
| I41-R16 | _obCardBasis | A14 | REVIEW_REQUIRED |
| I41-R17 | _obCardDilation | A14 | REVIEW_REQUIRED |
| I41-R18 | _obLamBound | A14 | REVIEW_REQUIRED |
| I41-R19 | _obABL | A14 | REVIEW_REQUIRED |
| I41-R20 | _hGapLower | A24 | REVIEW_REQUIRED |
| I41-R21 | _hExceptionalFixed | A30 | REVIEW_REQUIRED |
| I41-R22 | _hExceptionalAverage | A31 | REVIEW_REQUIRED |
| I41-R23 | _hTraceEq | A23 | REVIEW_REQUIRED |

### F043_upper_actual_tail_candidate

源：`docs/source-only/20261129-p3b-pp-hdistribution/evidence/f043_deep_mobius_20261209/UpperActiveRawAlgebraicRemainderCandidate.lean`，blob `6abe2463a0ab504d5106bdf22de6922e45615338`。参数块 46，raw premise 块 0。

| 输入 ID | 原 binder | 所属节点/边界 | 状态 |
|---|---|---|---|
| I43-P01 | K | P01/P25 | REVIEW_REQUIRED |
| I43-P02 | hK | P01/P25 | REVIEW_REQUIRED |
| I43-P03 | densityConstant b trim ζ κ | P01/P25 | REVIEW_REQUIRED |
| I43-P04 | hDensityConstant | P01/P25 | REVIEW_REQUIRED |
| I43-P05 | hb | P01/P25 | REVIEW_REQUIRED |
| I43-P06 | hb1 | P01/P25 | REVIEW_REQUIRED |
| I43-P07 | htrim | P01/P25 | REVIEW_REQUIRED |
| I43-P08 | hζ | P01/P25 | REVIEW_REQUIRED |
| I43-P09 | hζmax | P01/P25 | REVIEW_REQUIRED |
| I43-P10 | hκ | P01/P25 | REVIEW_REQUIRED |
| I43-P11 | hκmax | P01/P25 | REVIEW_REQUIRED |
| I43-P12 | htrimReserve | P01/P25 | REVIEW_REQUIRED |
| I43-P13 | hbelow | P01/P25 | REVIEW_REQUIRED |
| I43-P14 | ω ell tau e | P01/P25 | REVIEW_REQUIRED |
| I43-P15 | m | P01/P25 | REVIEW_REQUIRED |
| I43-P16 | hω | P01/P25 | REVIEW_REQUIRED |
| I43-P17 | hωmax | P01/P25 | REVIEW_REQUIRED |
| I43-P18 | hEll | P01/P25 | REVIEW_REQUIRED |
| I43-P19 | hell | P01/P25 | REVIEW_REQUIRED |
| I43-P20 | ht | P01/P25 | REVIEW_REQUIRED |
| I43-P21 | he | P01/P25 | REVIEW_REQUIRED |
| I43-P22 | keep | P01/P25 | REVIEW_REQUIRED |
| I43-P23 | tag | P01/P25 | REVIEW_REQUIRED |
| I43-P24 | htag | P02 | REVIEW_REQUIRED |
| I43-P25 | hfirst | P02 | REVIEW_REQUIRED |
| I43-P26 | J | P01/P25 | REVIEW_REQUIRED |
| I43-P27 | hJ | P01/P25 | REVIEW_REQUIRED |
| I43-P28 | M H E | P01/P25 | REVIEW_REQUIRED |
| I43-P29 | typeclass | P01/P25 | REVIEW_REQUIRED |
| I43-P30 | typeclass | P01/P25 | REVIEW_REQUIRED |
| I43-P31 | typeclass | P01/P25 | REVIEW_REQUIRED |
| I43-P32 | typeclass | P01/P25 | REVIEW_REQUIRED |
| I43-P33 | typeclass | P01/P25 | REVIEW_REQUIRED |
| I43-P34 | typeclass | P01/P25 | REVIEW_REQUIRED |
| I43-P35 | typeclass | P01/P25 | REVIEW_REQUIRED |
| I43-P36 | t | P01/P25 | REVIEW_REQUIRED |
| I43-P37 | khol | P01/P25 | REVIEW_REQUIRED |
| I43-P38 | RM | P01/P25 | REVIEW_REQUIRED |
| I43-P39 | RH | P01/P25 | REVIEW_REQUIRED |
| I43-P40 | lambda | P01/P25 | REVIEW_REQUIRED |
| I43-P41 | RE | P01/P25 | REVIEW_REQUIRED |
| I43-P42 | inputs | A35 | REVIEW_REQUIRED |
| I43-P43 | hMajor | EXISTING_CROSS_LINE_CONTRACT | REVIEW_REQUIRED |
| I43-P44 | hDensity | EXISTING_CROSS_LINE_CONTRACT | REVIEW_REQUIRED |
| I43-P45 | hCap | EXISTING_CROSS_LINE_CONTRACT | REVIEW_REQUIRED |
| I43-P46 | hTail | P58 | REVIEW_REQUIRED |


## F043 实际族核对起点

| 族 | 既有来源 | 已知边界 | 普查状态 |
|---|---|---|---|
| 原 upper / Full87 | P3BOriginalFull87NoMediumRetainedModes；P3BActualFullProjectionMode；UpperActiveRawAlgebraicRemainderCandidate | no-medium rank-two 历史子范围；Medium 与 non-Brun 真实高模数余域未全闭合 | OPEN |
| 原 C P1 singleton | eventually_actual_p1_signed_smooth_singleton_PP | 原 deletionMask、jointSupport、jointPresievedSigma，条件于 F041 | REUSE_AUDIT |
| 原 C P1 paired | eventually_actual_p1_signed_smooth_paired_PP | 原 paired 与 marked mesh，条件于 F041 | REUSE_AUDIT |
| P1 joint upper / AP+centre | eventually_actual_p1_original_joint_upper_paid | 原 P1 joint，不代表所有 switched 或 unpaired | REUSE_AUDIT |
| All16 / 其他 lower / marked / descendants / switched | P3BAll16PrimeProductSmallTrim；P3BActualRetainedMoving*；原 eq:current-PP admitted classes | 须按实际 family id、rank、mask、policy、W、Q/rho、消费声明重新枚举；不作空集假定 | OPEN |

## 立即纠偏（设计审计发现）

1. ReciprocalDivisorSquareSubpower.lean 当前 `∀ L>0, ∃ C>0` 不能供给真正需要的 `∃ C>0, ∀ L>0`；虽然 proof 内调用原 uniform supplier，但 theorem type 未保留 uniformity。P47 记录精确修复目标，不在本轮修改 Lean。
2. 非对角 aggregate 任务 44052d6efe294f63b8c3f548eb4d362f 两直接供应者 SHA 匹配，strict timeout exit124，无数学诊断。P43 是验证阻塞，非数学失败；不启动重复任务。
3. F041 同族实际存在与原八字段仍未构造完整，无条件结论不可由 `ClassicalInputs` 自由参数得到。
4. .12/.32/.56 box 仅为特定真实 row 的候选全模数付款，不是所有 F043 余域；P57 必须逐格补齐。

## 设计完成验收（全部满足才能开工）

- A10/A14/A19/A21 的实际前提逐条绑定到已登记原外部输入或已验收稿内供应者；缺项明确 MATH_GAP 或范围边界。不得虚构供给。
- P01/P13/P57/P62 枚举真实消费者与每个 support cell 的互斥/重数、原 residual；每个格具明确 exact goal、所有输入及唯一或合规计重的支付；不存在未分配剩余格。
- 全节点原子性复审与 exact type/input ledger 核验，引用实际 source/object evidence；unknown 未转 READY。
- 复用已验收源码与对象；不改冻结公式，不加入外部假设，不触及 A/C/G19。

本轮未提交编译、未修改 Lean、未新增定理、未关闭 F041 或 F043。支持技能引用文件不可读取，已用主技能及原冻结稿、源码和 registry 校准。此版为完整目标结构的审查草案，尚不是已经证明穷尽的施工蓝图。
