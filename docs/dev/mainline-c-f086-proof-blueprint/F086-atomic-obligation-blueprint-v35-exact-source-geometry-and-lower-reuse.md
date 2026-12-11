# F086 V35 — exact source geometry and existing lower attachment reuse

Baseline V34 658c14e94bbbd40283f61d2d3d25ff0b08693929. DESIGN ONLY; no Lean writes/builds, no certificate replay. Scope S1 E=false, original H248 and n48, K0=67619/10000 and B48 unchanged. The aim is source-level binding of V34 AW10, not a new distribution theorem. All statements below about existing Lean refer to inspected source declarations, not independent kernel receipts.

## 1. Correction to V29/V30: actual LOWER implementation already exists

ActualLowerSmallRoughAttachment.lean blob b5c985d642940f5fcb4a521af0e429220054480f directly defines:
 actualLowerSmallRoughModuli retainEven N cap w z =
   smallRoughModuli (actualSmallRosserSupport N cap w) (fixedEvenRoughSupport retainEven N cap w z)
 actualLowerSmallRoughRho retainEven N cap w z L =
   smallRoughRho (actualSmallRosserSupport N cap w)
     (fixedEvenRoughSupport retainEven N cap w z)
     (fixedEvenRoughCoefficient retainEven N cap w z)
     (actualSmallRosserPlus N cap w L) (actualSmallRosserMinus N cap w L).
Existing actualLowerSmallRoughRho_minorant, ...abs_le_one, ...ne_zero_factors, ...density_eq, actualLowerSmallRoughModuli_squarefree, ...coprime_target are the literal lower versions. No need to create a duplicate lower physical coefficient or duplicate pointwise proof. The generic V30 sign-reversal formula is equal to this swapped-beta formula by splitting on c>=0, c<0 (c=0 both zero) on every pair coefficient and using finite sum_neg. For rounded lower P use evenFirstExitPolicy retainEven; firstExitRetainedModuli and coefficient dictionary to fixedEvenRoughSupport/coeff need a source equality proof if not definitional. Then LR01–12 and much of LD03 use existing declarations. Preserve actual mask B*N if old-mark primes are excluded, not merely N; the common small beta equality is allowed only when every old marked prime exceeds w, as in manuscriptRows_beta_eq_mask. The ordinary count lower receiver still needs original row/sigma/AP/density binding, not a new generic pointwise attachment.

Further existing source: P2EnhancedSingletonCommonBetaShort.lean blob 0995f1aa1e4aaacb2a9018dc023fe9e52b77540d uses actualLowerSmallRoughRho and actual full modulus, finite label multiplicity, common short-modulus payment. P5U6ManuscriptSingletonAnalytic.lean calls it for three W2 windows and keeps complementary signed long sum. P5U6ManuscriptPhysical.lean blob d3898d3d676d74344d7f8e9053bca36987b1d5dc supplies manuscriptRows_lower_with_active_cost and active carrier upper bound <N^(599/1000) CONDITIONAL on actual rough support <=N^(153/256). These are reusable exact source components, not completed F086/F043. Do not reimplement short BV if its existing declaration and compiled dependency closure match.

## 2. Exact S1 n48 switched word geometry

Source CurrentChenUpsilon1011JointOverlapFiniteMean.lean c463a24e57d01724d0f25de449c7042e599d21a5: joint_carrier_order, joint_band_and_mask, exact union. QuotientChenSummedBridge.lean 0d4746f37db6b3766d619ac4ee9e3b3b74ffce09: chenAdditivePrimeCarrier N = (range N).filter (Prime and Coprime to N). Source P5ZU1011OriginalFallbackPositive.lean a555dac2cb58eec86ad28cda870ae371141caae5: cofactors, labels, primeWord, rank_support, rank_product_sum; generalized chosen subset S_N of jointSelector N false (not historic fallbackTuples n).

Let old four ascending primes (p0,p1,p2,p3)=(w,z,y,x) and suffix r1,...,r_j be canonical nondecreasing primeFactorsList of r, j=k-4, 4<=k<=11. Log coordinates t_i=log_N p_i, s_i=log_N r_i. For each fixed n48 switched row/microchart S use its actual half-open owner intervals on descending (t3,t2,t1,t0); exact chosen tag determined before N. The literal labelled source is exactly:
 (1) all slots prime, each old p_i<N and Coprime p_i N;
 (2) a<=t0<t1<t2<t3, t2<h=19/125, t3<d=59/250, a=417/5000;
 (3) fixed row/microchart owner constraints, original E=false;
 (4) suffix s1<=...<=s_j, each s_i>=t1;
 (5) total sum t_i+sum s_i<1.
For j=0 empty suffix and r=1 allowed. By unique factorization, forward from labelled t,r yields these predicates, and converse forms old pair tuple and r=prod suffix, positive, <=N/B by (5), all prime divisors>=p1 by (4). Canonical primeFactorsList agrees with nondecreasing prime list by uniqueness (bind exact List sorting theorem). Nat.cast and log iff use N>1 and positive primes. Source roughNumbers upper quotient test is redundant with strict total product, not a new wall. Every old prime p_i<N also follows from positive slots and total product<N. Under E=false fourth-prime OR-mask is always true, but all other carrier conditions retained. This establishes both membership directions and product identity, and rank bound from a*k<1 gives k<=11. Mark order is ascending in source, reversed only for geometry; no permutation or factorial loss. Each label has unique word because first four slots and suffix determine t,r. For any F product functional use same rank_product_sum proof with S_N subset; do not assert its exact equality without this generalized binding. To upper bound original actual quotient count use existing fallback_count_le_product argument generalized to S_N (it is an inequality, not equality). Preserve literal source normalization.

## 3. Arithmetic masks removable ONLY with quantified power payment

For any fixed rank k, all source primes>=N^eta, total product<N and bounded labelled multiplicity (<=tau(m)^k times finite occurrence bound), let B_N be the labelled tuples with a slot dividing N. Number of possible prime divisors of N above N^eta <=floor(1/eta), because their distinct product divides N. For each such prime p, m multiple of p and m<N gives <=N/p<=N^(1-eta) possible products. Fixed rank multiplicity <=C_eps N^eps by V31 divisor lemma; union and choose eps<eta/2 gives O(N^(1-eta/2)). Both positive prime-complement count and unsifted labelled mass of B_N bounded by this. Repeated slots similarly by V33 PB05. Thus deleting or relaxing these masks changes normalized count/H_N and mass/(N/log N) by o(1). No signed PP replacement for arbitrary arithmetic masks. This covers:
 - old p_i coprime N in n48;
 - seed/feedback primeCandidates p coprime N*oldProd: failures either p|N or repeated slot;
 - clean cofactor masks Squarefree(c*r), Coprime(b,c*r) in manuscriptCleanPositiveCofactors, since all failures require two equal prime slots, even if old b is allowed non-squarefree.
If additional arithmetic masks are not of these types, retain or prove separately; E=false only removes E. For V23 n48 use the relaxed affine domain to upper-bound original positive count and bind mass of original and relaxed domains up to o(N/log N). For lower use signed mask correction if needed; no dropping restrictions in a lower bound. No new numerical gain from these payments.

Combining §2/3 with V34 AW01–09 gives actual n48 positive smoothing: for each fixed h,delta smooth inner weights on the relaxed affine region and relative product boundary, omitted count/H_N and mass/(N/log N) <=C(h+delta) in limsup. Positive U on smooth family plus those errors implies original sharp upper count at unchanged K0 if that actual U supplier exists. This is geometric dictionary closure for n48 source, not F023/F037/F043 support/licence closure. In particular no equality of unenhanced fixedJointIntegral to H248 enhanced kernel.

## 4. Exact source WSeed and W1/W2/BH geometry

Inspected:
- CurrentChenP5U6CausalLevelGeometry.lean f013a3f836d232423bfab9a42c96770ec989fa87: physicalLevel(u,t)=if t<mu then max(v(t),max(v(t+u),B(a))) else v(t); v(s)=min((1+s)/2,57/64-3s/2), B(a) fixed. residual=physicalLevel-u-t; argument=residual/a.
- P5U6ManuscriptPhysical.lean: manuscriptRows=(sixthSupport N).filter(not E and 2<=argument); source box [a,h)×[h,d) via its exact boxTuples dictionary (preserve actual endpoints). P5U6ManuscriptAdmission.lean e1a59b16e9e1c9b692d89206b4de20c3e70196b8: manuscriptPrimeLevel=N^physicalLevel, actual child admission.
- P5U6ManuscriptBuchstabDensity.lean: manuscriptWSeedPrimes is singleChildren(.buchstab false argument) with additional buchstabArgument<=11/5, exact prime/coprime and physical ceiling.
- P2EnhancedLowerPrimeChildCarriers.lean 3fcf5244e3f80b114ce5c6685edda44609c1854e: parentWindow, primeCandidates, singleChildren, pairChildren, singleWord old++[p], pairWord old++[large,small].
- P2EnhancedTwentyOneSameQWeighted.lean 411e5907beaf6938a9c540ea924e9d7b670dc7b2: cutoff Q b s=(Q/b)^(1/s).
- P2EnhancedTwentyOneManuscriptWords.lean 53219d852c6205796b41e1c792310e1f31e78cbc: all 15 original occurrences 7..21, strict windows for 7,8; closed windows for 9..21; length and order. P5U6ManuscriptSwitchedProduct.lean ea944e4245ddc94b286b77f7a70137b82e670c67: exact word, occurrence-wise count equality, 9..21 tail only (7,8 already ordinary pair budget); positive floor a/(227/50). P5U6ManuscriptCornerMass.lean 0762e2cc1da68d32857660eab319d28dba22b5fc: exact clean masks.
- P5OriginalActionMassBound.lean 83ea6153a77cfaa3c35068704f6682196f894529 and P5OriginalFeedbackDomains.lean bdf75f74c32bd7b7422a925a5e7b556a3e9610e9: exact 70 W1, 36 W2 banks and profiles.

On finite affine branch of physicalLevel define nu=log_N Q, old S=sum marked exponents, L=nu-S>0 and physical ceiling chi>0. nu is affine on each branch by finite min/max splitting (choose deterministic branch for ties; physicalLevel's t<mu strict branch retained). For initial WSeed parent s=L/a, child mark z=log_N q. BH lower v=(L-z)/z, v>=s-1 iff z<=a; v<=11/5 iff L<=(16/5)z. Other actual parent tests Q<=N, S<nu, z<old ceiling, S+z<nu remain affine. In general with parent s=L/chi_cut, v>=s-1 iff z<=chi_cut; distinguish actual cutoff chi_cut from stored ceiling chi (do not reset original ceiling). BH upper additionally v>=2 iff 3z<=L; v<=5 iff L<=6z. Lower s>=2 iff L>=2chi_cut, upper s>=1 iff L>=chi_cut. At each new state L'=L-z or L-z-y remains affine, provided same total level Q, not reset. A child profile cutoff exponent is affine (constant times old L or new mark), by explicit source below; induction through fixed finite action graph.

W1 fixed i,j: relative u=z/L. W1Domain iff L/W1Anchor(j)<z<L/W1Target(i), child lower profile W1Anchor(j)(1-u)=W1Anchor(j)(L-z)/L, physical cutoff L/W1Anchor(j); threshold comparisons with any fixed table cell endpoints multiply by positive L. W2 fixed bank, singleton z: a0 L<z<b L,a2 L,a3 L respectively; child profile s0(L-z)/L and cutoff L/s0. Pair exponents z<y (small,large), write a0..a3 for original rational bank endpoints (not global a,h):
 D5+: a0 L<z<y<a2 L and y+2z<L.
 D6: a0 L<z<a1 L and a2 L<y<a3 L.
 D7: a0 L<z<y<a1 L.
 D8: a0 L<z<a1 L<y<a2 L.
 Fixed pair profile s0(L-z-y)/L for D5+,D6; cutoff L/s0. Moving pair profile (L-z-y)/z for D7,D8; cutoff z. Child residual L-z-y positive; all closed-cell comparisons are affine after multiplying by positive denominator. W2 eligibility parent s<=bank.s translates L<=bank.s*chi_cut. Source actual pairChildren also demands strict ceiling, ordered pair, prime/coprime, new product<Q. Preserve both labels and actual append [large,small]. Old selected set and W ceiling unchanged. Unchanged-prefix 4/5,1/5 atoms are not new marks. Edges' scalars 1,1/2,1/5 unchanged. This proves geometric form of fixed bank transitions, not their analytic or feedback inequalities.

For WSeed switched occurrence i, after adding seed mark q, L'=nu-S-z>0, five window endpoints have exponents L'/s_j, s_j=(227/50,353/100,29/10,61/25,11/5). For each entry (lo,hi) in manuscriptBox i, child mark u satisfies lower/upper endpoint L'/s_lo <=u<=L'/s_(hi+1) for i>=9, strict for 7,8. All marks strictly increasing in l; cofactor cutoff equals penultimate mark, each sorted suffix exponent >=that mark; total product<N. Retain exact original occurrence index even when boxes overlap. Clean masks paid by §3, positive floor and rank from existing switch_rank_support. The separate D5- corner (ordinary D5 pair complement y+2z>=L') is also affine, with actual fixed cutoff L'/(227/50), not counted in D5+; equality included in corner. Do not double-charge 7,8 with switched tail. Positive switched WSeed and fixed-bank action leaf geometry follows from these source window/predicate dictionaries and V34, once each actual occurrence's source dictionary is bound (actual generic recursively unrolled W1/W2 leaves are not yet proved equal to these templates). In particular if a variable profile is compared to another ratio rather than fixed bank/cell threshold, one must check cancellation or use separate proof, not automatically claim affine. Exact structural equality or fixed cutoff clamp retained.

## 5. Whole-box and external boundary

The preceding establishes source affine geometry and local mask payments. It does not prove actual coefficient compiler gates. Original coefficient completion §§3–7 requires complete support 599/1000, whole-box partition at every medium length, actual common beta, selected complement tests, separate W overflow and inherited ceiling; V12 gives the endpoint algorithm but its exhaustive application to actual positive Full87 and ordinary recursively chosen charts is still open. No arbitrary rho with support below .599 is licensed. Shared F041 non-diagonal uniform estimate and F043 full insertion still open; no substitute partial E1. K0 sharp same-rho positive U remains subject to F023/F037 (or proven actual K<=K0; do not replace with K1 silently). Recurrence actual count licence and certificate semantic verification still open. These are separate from affine dictionary.

Atomic binding order:
 GD01 actual joint carrier/order/mask -> old four log predicates.
 GD02 exact cofactor and sorted prime factorization -> suffix iff, including unit.
 GD03 row owner and rank -> exact chosen label dictionary & sum.
 GD04 old p|N count -> power payment.
 GD05 repeated slots -> power payment and clean masks.
 GD06 GD01–05,V34 -> n48 smooth-positive transfer.
 GD07 actual physicalLevel -> finite affine branches.
 GD08 actual BH domain/cutoff -> affine child tests.
 GD09 all70 W1 -> affine singleton tests and profiles.
 GD10 all36 W2 three singleton and four pair -> affine tests.
 GD11 exact WSeed 9..21 windows, D5- corner -> affine source template.
 GD12 cutoff/ceiling and residual transport -> finite fixed-bank affine induction.
 GD13 exact unrolled occurrence dictionaries -> AW10 binding (PARTIAL: n48/WSeed template established, recursive action leaves pending).
 LRreuse01 existing actualLowerSmallRoughRho -> V30 negative-sign formula equality.
 LRreuse02 existing lower minorant/density/active cap -> rounded lower instantiation with exact mask and support.
 LRreuse03 existing short-modulus singleton consumer -> no duplicate proof, retain genuine signed long remainder.
 GG01 actual whole-box selected/W licences for each compiled coefficient -> OPEN.
 GG02 actual shared F041/F043 and K0 density -> OPEN.
 GD01–12 explicit source/math derivations; GD13, LRreuse02/03 require source binding and dependency audit. No claim of compiled status. No new Lean, no numeric replay, no axiom/sorry/admit/native_decide/unsafe. F086 DESIGN_OPEN / construction LOCKED.
