# F086 V12 — selected / W whole-box allocation and actual Medium gate algebra

Baseline 764a90a2be24673ccf5ec4fed402375c0f78d86f. Design only. Scope: MB20–21, ordinary marked charts for F086, not global upper tree fallback, not proof of local Medium estimate F041. Keep all original 15 masks + distinct W, all old slots, actual cutoff, source cap, H248 and B48. No Lean writes or builds. Source frozen paper b09e5791235ea2249ebc100db9d728251b276efa, distribution-coefficient-completion-20261010.txt §§3–7. Reuse source declarations (not verified receipts): ActualSelectedSubproductParameters.actualSelectedSubproduct_critical_iff; ActualSelectedPairFactorization.lean 609f3007f927794bf717d2e52031dc40581ab2c0 selectedPair_monomials (generic positive real factors, despite filename); ActualTwoFactorRepairMonomials.lean 30fde0ead8b7919e7e7f10e2f737761d8e2a59fc twoFactorRepair_monomials; ActualFrozenCapacitySlots.lean 73f0939f2b3c37347010df365533e1a9dd674ffb actualTwoCapacityGreedy_correct and slot trace; Part3ActualWThreeCapacityRun.lean b316e96ca986e0771efe79a948a4d904b1e060e4 run_spec, Trace.product, overflow_arithmetic, overflow_residual_squares; P5ZU1011OriginalW16NativeInitialization.lean 6020bdfaccf32b1dc7c3d8dd4cbae57fc2d4d57f and P5ZU1011OriginalW16FixedCellNative.lean 345e85cace0c731803670d9f984ff6126c11d04a W_fixed_critical. Their tuplewise runs are NOT whole-box runs; use generic weighted slot recursion on endpoint weights, not claim those declarations already give full PP. In particular the natural endpoint API actualFrozenCapacityFactors takes Nat endpoints; real exponent endpoints need generic real-weight greedy or separately paid rounding, not an unjustified type conversion.

## 1. Original selected gates and local rescaling

At each FIXED buffered marked chart, total physical level nu, original cap c(p,v), retained old and selected-remaining squares strictly below nu with margins. Choose auxiliary ell strictly between nu and inf cap (if needed refine compact boxes, preserve original owner and old branch), with all endpoint inflation and small beta budgets fixed as in V11. This ell only covers factorization; density still at physical Q=N^nu and its residual. At root cap for selected mass m is v(m)=min((1+m)/2,57/64-3m/2), W cap Lambda-3z/8. Lambda=153/256, mu=25/128. Descendants retain old selected subset and W first three slots, append smaller primes, new full/remaining-square tests by V9/11. Fixed endpoint labels in decreasing order (weak allowed). If original ordered slots straddle coarse intervals, refine into common disjoint half-open alphabet and retain exact marked multiplicities. No sorting new slots into different old marks. Apply at whole endpoint vector, not choose partition per actual integer.

Let x be local complete HB scale, qscale=log N/log x, theta=7/32, alpha_src=1+3kappa>=qscale after fixed scale transport. Define V=qscale*ell+2zeta, D=x^(V-2zeta)=N^ell. Denote critical bounds
 v0=2V-1,
 u1=(32-39V)/34,
 u2=(2-2V-theta*alpha_src)/3,
 u0=min(u1,u2).
At qscale=alpha_src=1,zeta=0 the selected cap is exactly the three-line cap:
 min((1+m)/2,(32-34m)/39,57/64-3m/2).
Proof middle line lies ABOVE min of the other two for all m>=0. For m<=25/128 use first line; difference=(25-107m)/78>=525/9984. For m>=25/128 use last; difference increasing with slope 49/78, agrees at intersection. Therefore strict physical cap margin ell<v(m) implies strict v0<m<u0 at zero perturbation by actualSelectedSubproduct_critical_iff. Both upper lines must be retained after rescaling. Explicit continuity reserve: for finite charts bound selected upper endpoint mass deviation by J*tau, let g>0 lower bound of affine slacks at nominal levels; choose zeta, local |qscale-1|, |alpha_src-1| and total endpoint deviations so each linear gate changes <g/2 (sum absolute coefficients times coordinate deviations). Compute g on actual compact closed boxes, not assume all ideal domains buffered. For local x in [c N^(1-kappa0), C N], qscale-> interval near1; for large N |qscale-1|<=2kappa0+o(1) (kappa0<1/4), alpha_src=1+3kappa covers qscale since kappa0<kappa/[4(1+kappa)]. Choose kappa after actual moment orders. Need original support <=N^ell with endpoint reserve, not V as new physical cap. Then 1/2<=V<=5/8, x>1, zeta>0 small, local selected sum b_exp lies in [v0,u0]. All conditions strict enough to choose fixed margins. At actual F086 root 15 selected bits cover nonempty subsets of four slots; one generic proof for all, including mask15 with empty unselected old list. Original descendant geometry retains selected mass of old marks exactly (not adding child slots to selected). Future ceiling checked independently.

## 2. Generic real endpoint two-bin proof

Let list of original slot labels have positive weights p_j>=1 (real endpoint x^t_j or N^t_j). Given capacities A,C>=1 and prefix-square tests P_{j-1} p_j²<=A C, maintain assigned bin products a,c>=1, a<=A,c<=C, a*c=P_{j-1}. Then p_j²<= (A/a)(C/c). If both bins reject, p_j>A/a and p_j>C/c, multiplication gives p_j²>(A/a)(C/c), contradiction. Prefer left if fits else right; repeat. Empty list leaves unit factors. Original slot list permutation and disjoint occurrence trace prove product identity; repeated endpoint weights do not identify slots. Works with initial nonempty bins a0,c0 by using remaining capacities A/a0,C/c0 and residual prefix tests after their original assigned products. Apply actualTwoCapacityGreedy_correct on real slot weights. For actual tuple lower than endpoint every factor product decreases (no recomputation), so endpoint factors bound entire convolution support. This is the common algorithm, not 16 proofs.

## 3. All 15 selected masks

Let B0=product of selected endpoint weights = x^b_exp. Set A=U*x^-zeta, where U is actual medium HB length, x^(3zeta)<=U<=x^(1/3+zeta/4). Thus x^zeta<=A<=x^(1/3-zeta/2) (indeed stronger lower 2zeta and upper -3zeta/4). D=x^(V-2zeta); D/A>=1 since V>=1/2 and zeta small. All unselected tests are B0 * (preceding unselected endpoint product) * p² <=D; these are exactly original selected remaining tests, including subsequent appended slots by V9 SP13. Complete full tests also hold. Let C=D/(A B0)>0.

C>=1: fix ALL selected occurrences in middle bin, run §2 on original unselected order with capacities A,C, since their square tests divide by B0. Outputs endpoint products a<=A, b=B0, c<=C; hence A b c<=D and b in [x^v0,x^u0]. Retain permutation and product. Actual factors bounded by these endpoint values. Use generic selectedPair_monomials with delta=zeta, V as theta parameter, alpha_src; no pair-only arithmetic lemma needed.

C<1: D/A < B0 <= x^u0. Run §2 on ALL original slots, not just unselected, capacities A,D/A, using full squares. Output a<=A, b<=D/A,c=1. No factor of capacity<1 introduced, old selected product not retained as middle factor. Apply generic twoFactorRepair_monomials with B=D/A. Include C=1 in first branch; empty unselected tail returns a=c=1 if first branch. This closes all selected masks in mathematics on actual endpoint gates.

## 4. W critical and initial capacity gates

At W source original largest three exponents t1>=t2>=t3=z>=0, t1<mu, (1+t1)/2<ell<Lambda-3z/8, all full squares with reserve. Hence t1<2ell-1. Also 2t2<=2t1<2mu and 1-ell-2mu>1-Lambda-2mu=3/256. This pays the second-slot initial square. Third gate BOTH lines:
 2ell-1+z <= (32-39ell)/34 iff 107ell+34z<=66;
 2ell-1+z <= (2-2ell-theta)/3 iff 8ell+3z<=5-theta=153/32.
The second follows strictly from original W cap; first because
 (66-34z)/107 - (153/256-3z/8)
 =525/27392+(49/856)z >0.
Check slope 3/8-34/107=(321-272)/856=49/856. These are the true t3 critical bounds, not only second line. At local V, qscale*t_i, alpha_src, same finite affine slack argument as §1 gives
 p1<=x^v0=B0,
 p2²<=x^(1-V-2zeta)=D/B0,
 p_j<=x^(u0-v0) for j>=3,
 and full squares <=D.
The original p1,p2,p3 refer to the first three labelled rough endpoints of the original decreasing marked slots; appended slots no larger than p3. Need positive margin at original t1<mu, not a W fallback beyond this domain. Use actual W_fixed_critical as source pointwise check, and endpoint reserve refinement; at local rescaling both lines retained. Define C=D/(A B0). Since A<=x^(1/3-zeta/2) and V<=5/8, C>=x^(1-V-2zeta-(1/3-zeta/2))>=x^(1/24-3zeta/2)>=1 for zeta<=1/36. B0>=1. Initialize middle with first slot p1, left/right place second slot by p2²<=A C (at least one fits). Initial product exactly p1 p2, original unread suffix p3,p4,... (retain p4 and all residual primes). Use Part3ActualWThreeCapacityRun.run on labelled real endpoint weights with A,B0,C and original order. No assumption of success.

## 5. W no-overflow and overflow continuation

If run completes, products a<=A,b<=B0,c<=C and exact occurrence trace. The actual b may be LESS than x^v0, so must NOT apply selectedPair_monomials to actual b. Instead bound by VIRTUAL endpoint B0 (and C). Monomials all have positive powers of b, so increasing b to B0 only increases them; virtual triple A,B0,C meets selected numerical inequalities because v0<=u0 from positive t3 and A B0 C=D. This is the source no-failure capacity bound, not a claim actual middle is critical.

If first overflow p occurs, current products l,b,c satisfy l<=A,b<=B0,c<=C, and l p>A,b p>B0,c p>C. By run_spec exact original prefix product is l b c, hence full square l b c p²<=D. Set b'=b p. Then b'>B0 and b'<=B0*x^(u0-v0)=x^u0. Also A b' c < l b c p²<=D by l p>A, so new right capacity C'=D/(A b')>c>=1. Keep current left/right labels and insert p into middle, now fixed. Every following suffix slot q obeys original full-square with prefix product l b' c times its previously appended suffix product. Divide by l b' c: residual square <=D/(l b' c)=(A/l)(C'/c). Run §2 on unread suffix with capacities A/l,C'/c, append returned labels to existing left/right bins. Products a<=A, b=b' in critical interval, final c_final<=C', product exact all original slots. This is complete continuation proof (existing overflow_arithmetic and overflow_residual_squares can be reused; no new spectral result). If unread suffix empty, final left/right unchanged. Branch selection on endpoint vector only. No assumption actual integer products give the same overflow decision; all actual products smaller and same slot partition bounds their monomials.

## 6. Exact exponent proof of all monomials

For selected C>=1 or W overflow, write a_e=log_x a<=A_e=log_x A, b_e in [v0,u0], c_e=log_x c and A_e+b_e+c_e<=V-2zeta. W no-overflow uses virtual b=B0,c=C, same proof for upper endpoints. theta=7/32. Let E1,E2,E3 exponents of original A-monomials:
 E1=2A_e+b_e+2c_e=2(A_e+b_e+c_e)-b_e<=1-4zeta.
 E2=theta*alpha_src+A_e+a_e+5b_e+2c_e
 <=theta*alpha_src+2(A_e+b_e+c_e)+3b_e<=2-4zeta (u2).
 E3=(1+2theta)A_e+a_e+(5-2theta)b_e+(2+2theta)c_e
 <=(2+2theta)(A_e+b_e+c_e)+(3-4theta)b_e
 <=2-(4+4theta)zeta=2-39zeta/8 (u1).
Use T^theta<=x^(theta*alpha_src). All exponents on factors positive; actual supports coordinatewise smaller. Exact same generic theorem selectedPair_monomials proves these on positive factors; use it once.

Repair C<1: b_e<=log_x(D/A)=V-2zeta-A_e <=u0. E1=2A_e+b_e<=A_e+V-2zeta<=23/24-5zeta/2<=1-3zeta (zeta<=1/12). E2 and E3 same algebra, substituting A_e+b_e<=V-2zeta, c_e=0 gives same second/third bounds. Use existing twoFactorRepair_monomials. Do not replace repair middle by selected B0.

Replace A by actual U=A*x^zeta, hold group endpoints fixed. Costs: E1+2zeta; E2+zeta; E3+(1+2theta)zeta=E3+23zeta/16. Therefore minimal raw reserve across all branches at the three monomials is zeta (repair first), remaining second >=3zeta and third >=55zeta/16. Q1<=A gives first M gate reserve zeta. The original source uses smaller conservative reserves 9zeta/16; our actual algebra is at least sufficient BEFORE small beta and local factor endpoint enlargement. Choose common additional exponent errors of each group <=zeta/100, including beta in group3 and any real/natural endpoint padding; then loss at E1 <=3zeta/100, E2 <=8zeta/100, E3 <=(1+5-2theta+2+2theta)zeta/100=8zeta/100. Q1 loss <=zeta/100. This explicit sufficient budget leaves >zeta/2 at all gates. If using separate padding per group and beta, constrain TOTAL each group rather than double-spend. With sigma=zeta/2000, 15sigma=0.0075zeta<zeta/2, hence strictly
 Q1 < U x^-sigma,
 U² Q2 Q3² < x^(1-8sigma),
 N^theta U Q1 Q2^5 Q3² < x^(2-15sigma),
 U^(1+2theta) Q1 Q2^(5-2theta) Q3^(2+2theta)<x^(2-15sigma).
Ensure support complete ceiling theta_* <=599/1000 in N scale by choosing all inflation <=0.001 beyond Lambda<=153/256 (Lambda+.001<.599). Then local Theta_loc<=theta_*/(1-kappa0)+o(1)<3/5 for sufficiently small kappa0. Pick zeta sufficiently small that 20zeta+Theta_loc<1,40zeta+3Theta_loc/2<1. Use actual moving residue N/x with c0*x<=N<=x^(1+kappa), uniform family fixed before N. Factor endpoints may include unit group (Q_i>=1). Dyadic upper or support rounding loss must obey budget. Aux SW, individual rough HB slot, exact coprime mean, collision removal, true PP and medium theorem itself remain F041/F043 tasks. This is actual geometric licensing math, not spectral proof.

## 7. Atomic design and handoff

| ID | direct inputs | single output |
|---|---|---|
| CG01 | actual fixed chart strict margins, original cap | auxiliary ell distinct from physical nu |
| CG02 | selected mask mass, two-line cap | third-line domination at alpha=1 |
| CG03 | actualSelectedSubproduct_critical_iff, finite affine margins, local qscale | both critical upper lines after rescaling |
| CG04 | MB06, all old/selected tests | endpoint full and selected squares |
| CG05 | two remaining capacities, prefix-square | one next bin must accept |
| CG06 | CG05 and original slot trace | generic two-bin allocation on endpoints |
| CG07 | selected B0, C>=1, CG04/06 | fixed 3 factors all 15 masks |
| CG08 | C<1, D/A>=1, full square | repaired 2 factors, third unit |
| CG09 | W gate (1+t1)/2<ell | first slot bound |
| CG10 | mu, Lambda, t2<=t1 | second-slot 3/256 margin |
| CG11 | W cap and affine algebra | both third-slot critical lines |
| CG12 | CG09–11, finite local reserve | actual W local initial and later bounds |
| CG13 | A window and V range | W capacities >=1 |
| CG14 | CG12–13, initial two slots | original initialization, true suffix |
| CG15 | run_spec and trace | done/first overflow exhaustive |
| CG16 | done, virtual B0,C, positive monomial powers | no-overflow valid envelope (not actual critical b) |
| CG17 | overflow, original square | critical b', new right residual capacity |
| CG18 | CG17, suffix square and CG06 | complete continuation preserving original labels |
| CG19 | CG07/16/18, critical b interval | E1 exponent <=1-4zeta |
| CG20 | same, upper line u2 | E2 exponent <=2-4zeta |
| CG21 | same, upper line u1 | E3 exponent <=2-39zeta/8 |
| CG22 | CG08 and A bound | repair E1<=1-3zeta, E2/E3 same |
| CG23 | A=U*x^-zeta, explicit group error budget | all four strict M size gates |
| CG24 | complete support and local scale, source parameter order | complete local gates, residue range |
| CG25 | MB16–19, CG23–24, real HB/SW/collisions | actual signed PP family license; F043/F041 still need proof |
| CG26 | CG25, V10/V11 ordinary count/main | actual H248 ordinary query supplier, pending shared proofs |

MB20/21 now have a complete local mathematical capacity/size derivation for actual buffered selected/W marked charts (subject to actual fixed chart refinement and source/Lean binding, not verified). Need retain actual finite charts and bound all chosen margins; cannot silently assume arbitrary modulus below cap is licensed. No new proof of F041, F043, or the positive U global upper fallback. Remaining F086-local: fixed chart integration/normalization, true H248 action certs incl WS44, n48 directed semantic bound. No new source code or kernel receipts. Construction LOCKED, F086 DESIGN_OPEN. No new axiom/sorry/admit/native_decide/unsafe.
