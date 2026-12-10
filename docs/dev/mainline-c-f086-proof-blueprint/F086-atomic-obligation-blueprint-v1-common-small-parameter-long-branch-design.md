# F086 v1 — common parameter selection and actual HB no-medium closure design

Baseline c7a12927c52258acd95e58b0c9e237a572cdc356. DESIGN ONLY. No Lean edits, builds or new formal credit. Phase S1 b=3/4, frozen F086 joint U10/U11 same minimum envelope on all 1,190,700 rows. Keep fallback compact coefficient separate from joint presieved coefficient. Source: frozen manuscript b09e5791235ea2249ebc100db9d728251b276efa, distribution-prime-product-completion-20261010.txt (5e59d2881181b29446e5786584d6442e7a96fe04) §1,4,6–10; direct-brun-long-branches-root-20261010.txt §3–6 explicitly uses zeta<=10^-6. Manuscript body lines 350–352 requires both long exponent budgets.

## 1. One original admissible parameter choice, not an inference about old zeta

Write z0=kappaMax(n,eta)/16, positive <=1/128 (P5ZU1011OriginalFifteenMediumNumericGates.lean 2f1d3adac0361c0fbebaa57605ade4ee341e414a). The original proof chooses zeta; existing Lean names are a particular, insufficiently constrained choice for the long branch. Choose z=min(z0,10^-6,a_star/200), s=z/2000, tau=z/1000, where a_star>0 is the common original prime lower exponent of the actual PP family (for original marked/fallback prime words the 417/5000 bound is available; other families must bind their own original a_star). Choose kappa>0 <= min(s/200, kappa_old,1/(2*K_mom)), kappa0>0 < min(kappa0_old,kappa/[4(1+kappa)]). These are proof parameters, not changes to the physical sieve or saved K. For joint presieved coefficient choose physical epsilon once before its density comparison, with nu*epsilon<tau/2. The coefficient must be the SAME in density and PP. Rebind existing endpoints with the chosen z; do not apply a theorem for z0 to the wider/different z-window. Generalize proof of query threshold and endpoint threshold, preserving the old theorems as corollaries. The already derived native reserve at z0 is stronger than required at z. Exact actual-mark witness export remains separately open.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.Z01 | eta>0, kappaMax_pos, kappaMax_le_eighth | 0<z0<=1/128 |
| P08.Z02 | Z01,a_star>0 | 0<z=min(z0,10^-6,a_star/200) by positivity of each argument |
| P08.Z03 | Z02, min projections | z<=z0,z<=10^-6,z<a_star/100 |
| P08.Z04 | Z02, s=z/2000 | 0<s<1/100 |
| P08.Z05 | Z02, tau=z/1000 | 0<tau<=10^-9 |
| P08.Z06 | Z04, original kappa_old>0, fixed K_mom>=1 | choose half of min(s/200,kappa_old,1/(2*K_mom)); positive and satisfies all caps |
| P08.Z07 | Z06, original kappa0_old>0 | choose half min(kappa0_old,kappa/[4(1+kappa)]); strictly positive and within both bounds |
| P08.Z08 | Z03,Z06,Z07 | kappa<=z/400000, kappa0<z/1600000; simple division, 1+kappa>=1 |
| P08.Z09 | Z03, selected cell reserve 1024*z0<=delta | 1024*z<=delta by monotonicity |
| P08.Z10 | Z03,Z06, kappaMax=16*z0 | kappa<=kappaMax |
| P08.Z11 | N>1,x>1,U>=x^(2z), A=U*x^(-z) | A>=x^z>=1 |
| P08.Z12 | U<=x^(1/3+z/2), A=U*x^(-z) | A<=x^(1/3-z/2) |
| P08.Z13 | Z08 | directly 1/3-z/2>0 and x<=C*N; exponent gap z/2>0 absorbs C^(1/3-z/2), hence eventually A<=N^(1/3) |
| P08.Z14 | existing actual_all16_reserved_factors at query A, Z10,Z11,Z13 | native 3 reserve inequalities at z0, actual a<=A, positive factors, product q |
| P08.Z15 | Z14,Z03,N>=1 | replace powers 1-4z0,2-4z0 by 1-4z,2-4z via rpow exponent monotonicity |
| P08.Z16 | Z08, z<=10^-6 | 1-4z<(1-kappa0)(1-3z), 2-4z<(1-kappa0)(2-3z) |
| P08.Z17 | Z16,x>=c*N^(1-kappa0), fixed c>0 | eventual chart transfer to x^(1-3z),x^(2-3z); reuse eventually_endpoint_power_in_chart proof |
| P08.Z18 | Z15,Z17,kappa>=0 | spectral exponent 7/32 <=7(1+3kappa)/32; obtain actual local reserves with N^(7/32) |
| P08.Z19 | Z05,N eventually large | 2*N^tau<=N^(2tau) by N^tau>=2 |
| P08.Z20 | Z19,N<=x^(1+kappa),Z08 | 2*N^tau<=x^(z/100); exponent 2tau(1+kappa)<=z/100 |
| P08.Z21 | Z18,Z20, a<=A=U*x^(-z), positive anchor factors, F_g<=N^tau a_g, D_g<=2F_g and D_g>=F_g>=a_g | existing endpoint_gates_of_reserves is already generic in z; yields all four NumericGates with s=z/2000 and D>=1 |
| P08.Z22 | Z02,Z05,nu>0, epsilonBudget_pos | positive epsilon ceiling min(epsilonBudget,tau/(2nu)) |
| P08.Z23 | Z22, original exists_common_beta_ordinary_density_comparison, positive reserve, same actual joint density model | choose epsilon<ceiling and keep same w=N^(nu epsilon²),B=N^(nu epsilon) in count/mean; existing endpoint-budget proof generalized in tau |
| P08.Z24 | Z23, nu>0 | ell=nu epsilon<tau/2 |
| P08.Z25 | Z24, fixed rough rank bound r<=Rmax, mesh=tau/(2*(4+Rmax)) | ell+(4+r)*mesh<=tau, mesh positive; actual rank bound must use this same epsilon |
| P08.Z26 | actual joint arithmetic support q0<N^(153/256), anchor assignment all three group upper endpoints, Z25 | product F_g<=N^tau*q0<N^(153/256+tau); total width paid once, not three tau |
| P08.Z27 | Theta=599/1000,Z05,Z08 | 153/256+tau<(1-kappa0)*Theta, Theta<3/5; rational slack at tau=kappa0=0 is 43/32000 |
| P08.Z28 | Z26–27,x>=c*N^(1-kappa0) | eventual complete relaxed modulus q<=x^Theta including repeated-prime tuples; fixed c absorbed by strict gap |
| P08.Z29 | Z03,Theta=599/1000 | 20z+Theta<=0.59902<1 |
| P08.Z30 | Z03,Theta=599/1000 | 40z+3Theta/2<=0.89854<1 |

Z14 is source-only, not proof of G24 anchor provenance. Z23 reuses source-only endpoint-budget model (blob 338e9712ae641afbf3ee5be36978e57790137abe); its proof already calls the original density comparison with a freely chosen positive epsilon ceiling. Must propagate the new same witness through exists_original_joint_presieved_reduction (408c91d5c6c1838ffbfcc310aa8988540e2ffbfb) and terminal exists_S1_joint_count_le_saved; cannot replace epsilon after existential elimination. Z26 uses exact total widths (all group widths sum <=(4+r)mesh+ell) rather than multiplying three per-group inflated bounds. Fallback compact q<N^(299/500) is a DIFFERENT coefficient; Z26 does not apply to it.

## 2. Actual original HB chart selection

Reuse source-only P5OriginalHBMediumChartReserves (ab4bfde5bd592464b408bc2984025a2c35721a01), P5ActualMultiGroupHBChartScale (eea4f638e580475b7f034db4fd608015e97f4bc7), with actual active coefficients. Their one-group result must be joined across all original groups. Let X=product R_i, k<=k_star, L_j>=1 dyadic lower lengths, each group at most six HB slots; lower product of a group >=R_i/128, whole lower product <=2^k X. Original lower/upper window X^(3z),X^(1/3+z/4). Deterministic first medium index on flattened list, not on selected integers. For actual group exponent, fixed constants can reduce a_star to a positive a (e.g. a_star/2), then use z<=a_star/200=a/100; strict a-18z>0.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P12.Z01 | actual original prime size >=c*T^a_star, p_i<=2R_i, X<=C*T, fixed constants | eventually R_i>=X^(a_star/2) |
| P12.Z02 | actual active chart group, whole_geometry | each group lower product>=R_i/128, total lower product<=2^k X, each has <=6 occurrences |
| P12.Z03 | Z03 of P08, a=a_star/2 | a-18z>0 |
| P12.Z04 | P12.Z01–03 | eventually X^(a-18z)>8192 and X^(3z/4)>2^(k_star+2), uniformly before charts |
| P12.Z05 | flattened list, no index in closed medium window | each L_j<X^(3z) or L_j>X^(1/3+z/4), disjoint |
| P12.Z06 | P12.Z02–05 | if group all short, product<X^(18z)<R_i/128, contradiction (unit slots permitted) |
| P12.Z07 | P12.Z02, L_j>=1, 3 long slots | product>X^(1+3z/4)>2^k X, contradiction |
| P12.Z08 | P12.Z06–07, k>=1 | exactly one or two long slots, k<=number long; if k>=3 a medium slot MUST exist |
| P12.Z09 | actual HB cube y³=2R_i, R_i<=2^k X, P12.Z04 | y<=X^(1/3+z/4) |
| P12.Z10 | actual active tuple, truncated mu slot integer<=y, lower L_j<=integer, P12.Z09 | a long slot is not mu; only one or log role |
| P12.Z11 | P12.Z08, <=6 slots/group | one long: at most 5 short; two long: at most 10 short |
| P12.Z12 | P12.Z05,11 | product short lower lengths<=X^(15z) or X^(30z), respectively; actual upper lengths add <=2^(6k_star) |
| P12.Z13 | P12.Z12, c1 X<=x<=C1 X from actual complementary scale | eventually short mass scale M<=x^(20z) or x^(40z), absorb fixed factors by positive exponent gaps |
| P12.Z14 | same comparison, long length >X^(1/3+z/4) | eventually long length >=x^(1/3) (or any fixed smaller exponent) |
| P12.Z15 | first medium selected on fixed chart, c1 X<=x<=C1 X | eventually x^(2z)<=U<=x^(1/3+z/2), absorb constant using positive gaps z and z/4 |
| P12.Z16 | P12.Z15, P08.Z11–21 | actual query and endpoint licence requested for this exact medium length; do not substitute commonQuery=max(N^kappa,x^kappa) |
| P12.Z17 | P12.Z08–14, actual separated profiles and complete short convolution | exact one/two-long coefficient interface; actual fibre equality and smooth majorants remain required, not inferred from lengths |

The no-medium branch result cannot rescue a modulus coefficient above the necessary Medium support cap when an actual chart has a medium slot. In particular original fallback rank weights can have >=4 original marked primes and hence >=4 HB groups. For those charts P12.Z08 forces Medium, so previous compact inactive-root obstruction is not bypassed by the long alternatives.

## 3. Exact asymptotic payment from existing long supplier types

Let L=1+log x, Dmod<=x^Theta, short absolute mass <=C*M*L^J, fixed divisor order Jq, y=zchart^(brunRank+1). Keep zchart (rough projector) distinct from z (small exponent). Use Part3BrunBudget.lean 3ddeb3d6becfc302dd18be28a92dc6be521f3bc4: eventually_brun_factorial_logAccuracy and eventually_brun_support_le_rpow. Use Part3LongSlotBrunTransfer 0197853ed440309e19c66d3dec84a3fde402164e and Part3LongSlotBrunNormalization 2d1d714b14042cd675db54e7b06a5fff5aeadbba; Part3TwoLongSmooth e493103b213788a27b912b64701bc8e84c78fdb8, Part3TwoLongRoughSigned e1ebe2d5fa05e890c04ec3ef3a90220e302f58a1, Part3E4PrimitiveMeanAssembly 7074b7476a1dd118978aeb81bcdc0312cb35f05e. Source candidates, not fresh receipts. One-long for actual complex profile needs exact real/imag decomposition plus positive majorant for signed rough loss, not applying a nonnegative real-weight lemma to complex weights.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P14.Z01 | P08.Z29–30,P12.Z14 | choose d>0 <= min((1-20z-Theta)/8,(1-40z-3Theta/2)/8,1/24) |
| P14.Z02 | actual chart rough zchart<=x^(2/(loglog x)^3), Z01, brunRank | y<=x^d eventually; coefficient count <=y, pair count <=y² |
| P14.Z03 | prime harmonic sum<=C loglog x, fixed desired log accuracy A', BrunBudget | epsilon_x<=log(x)^(-A'), choose before common threshold |
| P14.Z04 | one-long supplier, actual separated real/imag f and nonnegative envelope, short mass, divisor/totient means | bound C L^J'*(epsilon_x*x+M*y*Dmod), J' fixed for these profiles; prove exact source interface, not a new theorem premise |
| P14.Z05 | Z01–02,P12.Z13, Dmod<=x^Theta | M*y*Dmod<=x^(20z+d+Theta)<=x^(1-7d) |
| P14.Z06 | two-long smooth divisor expansion, actual f,g, genuine Fourier norm bounds, short mass | expanded upper-pair discrepancy <=C L^J' M*y²*Dmod^(3/2) |
| P14.Z07 | twoLongJointSignedError_rough_sub_upper_norm_le, same profiles, smooth positive envelopes, exact support and norm premises | rough-to-expanded difference <=C L^J'*(M*y²*Dmod^(3/2)+M U V epsilon_x+M(U+V)y+M*y²) |
| P14.Z08 | Z01–02,P12.Z13,Dmod<=x^Theta | M*y²*Dmod^(3/2)<=x^(40z+2d+3Theta/2)<=x^(1-6d) |
| P14.Z09 | x comparable to MUV, U,V>=x^(1/3), Z02 | M(U+V)y<=C*x^(1-1/3+d)<=C*x^(1-7d), since d<=1/24 |
| P14.Z10 | U,V>=x^(1/3), x comparable MUV, Z02 | M*y²<=C*x^(1-2/3+2d)<=C*x^(1-14d) |
| P14.Z11 | Z04–10, fixed J', choose A'>A+J'+recombination log order+2 | epsilon_x*x L^J' is arbitrary log saving; no x^o(1) multiplier |
| P14.Z12 | fixed d>0, fixed J', desired exponent A | all power terms x^(1-cd)L^J' eventually <=x log(x)^(-A) |
| P14.Z13 | Z11–12, fixed original chart/order count and Fourier L1 norm | uniform one/two-long bound, retaining signed discrepancy and primitive mean; actual profile instantiation must be audited |
| P14.Z14 | sharp individual interval approximation from original direct Brun §6 | boundary main mass O(delta*x*log^C x) with C independent of chosen strip accuracy B; derivative losses only on fixed power errors; coupled arithmetic walls excluded |

## 4. Terminal dependencies and stop

No change to P07 sharp coupled residual, P08.G24/P09.T12 same-witness exact tensor, actual chart-profile/Fourier mixed jets, medium P15.M14 actual signed spectral estimate, compact fallback licence, H248 actual arithmetic actions, n48 original numerical witness and terminal consumer. The parameter fix is a concrete derivation design, not a declaration that all these ancestors are proved. The existing source target RestrictedMediumObligation is a definition, not a proof. For terminal F086, both independent signed PP inputs in exists_S1_joint_count_le_saved and its actual density/endpoint must close on the same coefficients. No new axiom/sorry/admit/native_decide/unsafe. No formalization construction until full blueprint frozen. State DESIGN_OPEN.

