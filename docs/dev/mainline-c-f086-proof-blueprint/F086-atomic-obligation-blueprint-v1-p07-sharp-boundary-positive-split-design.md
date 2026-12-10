# F086 v1 — P07 真实边界误差与正计数分割设计
基线 901de2c8e46733bf8535129af28f21622c4d054d。只设计，不改 Lean，不编译。保留 P07.1–4、P10/P16/R 的原编号与目标。以下 Bxx 为细化候选；正边界方案是候选原稿内路线，未授权替换 sharp signed terminal 或放宽 saved endpoint。

## 1. 实读供应者与缺口
- P5ZU1011SameRhoSignedDensityWallReserve.lean 7ead6c76625e05233328c7a51016770c09a8efb2：exists_actual_native_density_wall_reserve；先对 signed divisor sum 做和，再取绝对；只付主项。
- P5ZU1011SameRhoMeshFaceReserveSelection.lean a10728735f5aa1b4bfc2a9e4c4ee92964d8c1d8e：exists_mesh_and_face_density_reserves；native mesh 固定，再选几何 mesh，最后平滑宽度、N。未付 AP。
- P5OriginalCommonBetaMainWallReserve.lean c453cbd2fab4a165a945ff3c57401ef63f7f3fc6：exists_common_beta_main_wall_reserve，真实 presieved coefficient，固定 common beta。
- P5OriginalJointPresievedCentrePayment.lean 9e229a23585a3149a7846cce3879bbe5298938ca：abs_jointCentre_le_power_log，N^(153/256) logN/log2；eventually_jointCentre_paid。
- P5OriginalJointPresievedCompiler.lean 33d6ed92c8b17a916a8bd5da97622cc6ce6f7f59：jointAP 明确定义为 sum_q jointPresievedSigma(q)*chenQuotientPrimeAPError(N,trueLi(N),q)；jointDensity 是另一表达式。
- P5OriginalJointPresievedNativeReduction.lean 408c91d5c6c1838ffbfcc310aa8988540e2ffbfb：exists_original_joint_presieved_reduction 的真实输出含 jointAP；不能移除该项，不能用另一 beta 的 AP 代替。其 E 全称是计数代数归约，不代表 sharp distribution 对任意 E 已证明。
- P5ZU1011AffineSmoothBoxCover.lean 797108ab26752f51ea4d20b1ebab8e5d2eb7556c：smooth_inner_le_region_le_outer，smooth_inner_error_supported。
- P5ZU1011OriginalMaskSmoothBoxRealization.lean 2c295982fd494269b89bc9de6fe5fb1d1c6a37f8：original_mask_smooth_sandwich、original_mask_error_supported、original_native_row_on_inner_atom、whole_atom_fixed_group_profile；仅几何/系数实现，不是 PP。
- P5ZU1011OriginalFallbackPositive.lean a555dac2cb58eec86ad28cda870ae371141caae5：rankWeight、rank_support、fallback_count_le_product、eventually_count_le_compact_upper；其 selector 是 zero-tag，不是任意边界族。须另证桥接；不能直接把边界计数送入该定理。
以上均源码身份，未冒充当前 kernel receipts。

## 2. P07.1 主项 reserve 的确定输入链
| ID | 直接输入 | 单一输出 |
|---|---|---|
| P07.B01 | fixed n,eta,nu,epsilon,epsilonBudget, actual rowSupport,rowCoefficient | rowMain=ownerDensity(logN/S)/phi(fullPrefix)，调用 rowMain_eq_density，逐前件核 |
| P07.B02 | B01,actual jointMass 定义 | boundary = jointMass restricted to closed wall strips，boundary_eq_jointMass |
| P07.B03 | fixed common beta, original density envelope | ∃C>0,N0 uniform owner-density bound；原 exists_common_boundary_envelope |
| P07.B04 | B02,B03, nonzero affine forms | boundary≤C*actualPrimeAffineWallStripMass |
| P07.B05 | desired reserve r>0,C>0 | choose harmonic wall mass <r/C |
| P07.B06 | B04–05, AffinePrimeWallReserve | ∃width>0,N0, actual MAIN boundary<r |
| P07.B07 | proper affine rows and fixed width, mesh step→0 | choose geometry mesh so wallScale*step≤width |
| P07.B08 | chosen mesh, all coordinate face forms | faceForms_ne_zero per face |
| P07.B09 | chosen finite mesh and atom multiplicity M | choose face harmonic mass <r/(2 max(1,M) C), then smoothing width |
| P07.B10 | B06–09, support of smoothing error | actual MAIN crossing+face reserve after finite sum ≤r |
| P07.B11 | B10, trueLi/log conversion and singularNormalization | MAIN reserve in H_N units (exact scale) |
| P07.B12 | actual centre theorem, actual support 153/256 | centre reserve in H_N units; separate from progression and coprime mean |
B04–B11 still require exact statement/type/receipt check; no repeated proof if matched. No inference from |sum rho/phi| small to sum |rho|/phi small or |sum rho*AP| small. Signed cancellation alone invalidates that inference. This is why P07.2/P07.3 remain M.

## 3. Original sharp signed route: proof must genuinely close
For each exact ordinary or fallback marked source, sharp indicator I and smooth W, let R=I-W (real signed), d(q) be original coefficient contribution. Desired residual is signed sum of progression minus coprime mean. Need exact weighted row/group coefficient equation first.
| ID | Direct input | Output |
|---|---|---|
| P07.B13 | I,W,actual coefficient definition | residual coefficient d_R(q)=sum_marks R(mark)*actual coefficient; same beta/Q/rho; exact grouping |
| P07.B14 | B13, finite AP expression | AP(I)-AP(W)=AP(R) by finite distributivity |
| P07.B15 | actual prime/HB progression definition | AP(R)=Prog(R)-Mean(R), and centre if present separated |
| P07.B16 | exact R support, actual signed coeff, eligible positive bound or exact gluing | |Prog(R)|≤r_prog H_N or stronger log-power bound; OPEN |
| P07.B17 | same residual and actual coprime mean | |Mean(R)|≤r_mean H_N or stronger log-power bound; OPEN |
| P07.B18 | B15–17 | |AP(R)|≤(r_prog+r_mean)H_N, triangle |
| P07.B19 | B14,B18, smooth AP, budget | sharp ordinary/fallback AP terminal; fixed width only gives arbitrary reserve, not O(N/log^3 N) unless separately proved |
If B16/B17 use a shrinking width, must derive N-dependent derivative and uniform frequency budget, with true arithmetic concentration; fixed prime-box weak convergence does not suffice. No use of desired sharp PP to pay its own residual.

## 4. Alternative candidate: split the NONNEGATIVE count before signed sieve
Motivation: original four-prefix switched positive option is available when ordinary support fails. If a thin arithmetic boundary has small positive total count by independently licensed smooth positive product bounds, one can pay it as an error before applying the signed ordinary sieve. This can prove the same F086 inequality without a standalone sharp AP O(log^-A) theorem; it does NOT automatically satisfy P16.3/P16.4 as separately locked outputs. Only promote after R01/R02 actual consumer review and exact source equivalence. No change in saved B10,11.

Let v(t) be four-prefix log coordinates, I_j the exact retained indicator in a fixed original owner/circuit. For original empty mask and each actual finite paired mask (not arbitrary E), choose nonnegative inner atom sum W_j with 0≤W_j≤I_j, support strictly inside legal branch, and bounded residual I_j-W_j ≤ 1_wall(v(t)) including mesh faces. Use a nonnegative inner cover of actual retained region, not arbitrary signedSmoothCover true which can be negative when subtracting outer removed rectangles.
| ID | Direct input | Output and derivation |
|---|---|---|
| P07.B20 | exact owner, all strict/weak mixed gates, finite mask | actual retained region expressed by a finite disjoint half-open cell/circuit partition; constant gates exact |
| P07.B21 | B20, innerCells wholly in region, disjoint ownership | each inner atom supported in region and ≤1; disjoint interior support |
| P07.B22 | B21 | W_j=sum inner atoms, 0≤W_j≤I_j; finite sum with no overlaps |
| P07.B23 | B22, source face/wall localization | I_j-W_j supported in closed wall/face union; no arithmetic equality deleted |
| P07.B24 | original U11Adaptive.weight≥0 | I_j*weight = W_j*weight +(I_j-W_j)*weight; exact |
| P07.B25 | B23,B24 | residual weighted count ≤ wall-indicator*weight by multiplication nonnegative |
| P07.B26 | B21, original same-Q sieve coefficient and valid cap | W_j times actual count ≤ corresponding smoothed ordinary majorant, pointwise within legal branch; retain same beta |
| P07.B27 | B26, P10–15 on smooth atoms only, no sharp boundary call | signed smooth AP≤requested reserve with enough local log-power savings |
| P07.B28 | B26,B11, actual density limit | smoothed main ≤ original selected kernel integral + reserve; signed density must be handled directionally, not assumed nonnegative |
| P07.B29 | B25 and independent positive wall count bound below | entire positive boundary residual ≤requested reserve |
| P07.B30 | B24,B27–29 and disjoint ownership | actual original terminal count upper, no sharp signed residual claim |
B20–B30 only candidate until weighted versions of original count reductions and mask identity are established. Avoid using E=False proof for general masked R02.

## 5. Positive wall-count candidate: explicit arithmetic bounds and independent supplier
For original positive quotient count, append cofactor primeFactorsList (with multiplicity) to four marked slots; preserve order/mark. Each word length k≤11 from p≥N^a, a=417/5000 and product≤N; rank4 corresponds unit cofactor and is treated separately. To overcount wall tuples, use nonnegative smooth outer envelopes of their prefix log coordinates and retained full word. Do not reuse zero-tag rankWeight without proving actual enlarged marked source. The final positive product theorem must be proved on smooth envelopes without using sharp PP residual being bypassed.
| ID | Direct input | Single output |
|---|---|---|
| P07.B31 | actual receiver→cofactor map; original quotient roughness | every positive source term injects into marked word+prime indicator, preserve labels/repetition |
| P07.B32 | original four bands and a>0, cofactor cutoff≥N^a | all k slots≥N^a, product≤N; k≤11 from 12a>1 |
| P07.B33 | rank4 (unit), original x≤d,y,z,w≤h | prefix choices≤N^(d+3h)=N^(173/250); no assertion unit count exactly zero |
| P07.B34 | B33, singularSeries lower>0 | rank4 count=o(H_N) via exponent margin 77/250 |
| P07.B35 | k≥5, fix prefix and first k-5 cofactor slots, product P | last prime lies in [N^a,N/P]; if N/P<N^a, no term |
| P07.B36 | B35, classical upper bound π(X)≤C X/log X for X≥2 | last-slot count ≤ (C/a)N/(P log N) for N large |
| P07.B37 | fixed a>0, PNT harmonic bound | ∑_(N^a≤p≤N) 1/p≤C_a uniform; fixed finite k |
| P07.B38 | B36–37 | word mass≤C'_a N/logN * ∑_prefix_wall 1/fullPrefix, after summing k≤11; dropping cofactor order only enlarges positive count |
| P07.B39 | closed wall strip mass theorem | actual prefix harmonic mass arbitrarily small for fixed widths and N large |
| P07.B40 | smooth outer cover of wall on enlarged bounded cube, lower endpoints≥a/2, finite multiplicity | nonnegative smooth weight dominates wall word carrier, with weighted prefix harmonic mass arbitrarily small; choose widths before N, prove derivative support |
| P07.B41 | B35–38 adapted to enlarged support of B40 | smooth word mass bound C'' N/logN times small harmonic mass; if padding changes product support, use upper cN and lower a/2 explicitly |
| P07.B42 | actual positive product majorant same Q/rho, coefficient density≤C S/logN; B40–41 | smooth positive main ≤ C''' H_N * small harmonic mass; no precision of K required for this error term |
| P07.B43 | actual smooth marked-word PP provider, full product range and small-output/centre correction | smooth positive signedAP and centre≤requested reserve; MUST NOT depend on P07.B16–17 sharp residual |
| P07.B44 | B42–43 | smooth positive count ≤r_wall H_N by choosing harmonic mass and error budgets |
| P07.B45 | B31–34,B40,B44 | actual boundary positive count≤r_wall H_N, including unit and all rank/mark contributions |
B40/B43 are open core obligations: actual product theorem may have complete-product or smooth-profile conditions, and actual Q/rho for enlarged family must be supplied. Cannot claim a rankWeight selector extension by simply setting fallback mask. A raw unweighted prime tuple bound B38 alone loses 1/logN and cannot pay H_N. If positive supplier cannot be established independently, keep B16/B17 blocked and return to sharp route. If changing P16 locked terminal would require new proof scope, do not do so; R01/R02 must accept the direct count proof via exact theorem signature.

## 6. Design/施工 gate
This document expands P07, not proof of P07. Current unresolved P07.B16/B17 and candidate P07.B40/B43, actual enhanced count E10, shared spectral/PP providers, n48 witness bytes and exact Lean types remain blocking. All exact source receipts, full direct and transitive inputs, parameter ordering, proof derivation and independent success signals required before freeze. No Lean construction, no compilation, no new axioms, no accepted-node duplication. Status NOT FROZEN / NOT READY.
