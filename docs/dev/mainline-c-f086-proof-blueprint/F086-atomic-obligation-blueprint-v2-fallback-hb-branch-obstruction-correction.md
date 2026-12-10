# F086 v2 correction — actual fallback HB chart cannot be rerouted by a modulus cap

Baseline d4dc06028a112974de79f70ecf85ca79c9edbdb9. DESIGN ONLY. This corrects §1.1 and H14/P01/P08 of the integrated DAG c3511ed0c77c3eda2fbb71e86483f571e40dd4dc. It does not change F086, the coefficients, masks, n48 endpoint, K0 or any source hypothesis. No Lean edits or builds. The claim that high-support compact moduli *must be routed to the no-Medium branch* is invalid: the branch is determined by product-side HB lengths, not modulus size.

## 1. Source and exact root

Pinned paper b09e5791235ea2249ebc100db9d728251b276efa, proof-library/source/distribution-prime-product-completion-20261010.txt §§1–4, 6–10. Premise (iii) demands a whole-box M partition **for every medium length**. §4 explicitly says select a medium slot if present; if none, every original prime group must have a long slot. It also proves at most two long slots on the complete scale. The direct Brun estimates E4/E5 apply only when the remaining product has the stated short-product bounds, not merely when a modulus is too large for M.

Actual ImbalancedChen/P5ZU1011OriginalFallbackPositive.lean: primeWord contains four marked primes followed by primeFactorsList of the rough cofactor; rank_support gives k<=11, all primes >=N^(417/5000) and product<N. Directly from primeWord, every nonzero rankWeight also has k>=4. signedAP sums exactly these weights over k<12, against attachedUpperCoefficient and attachedUpperModuli of actualExtendedThirdCompactUpperPolicy e h m N false. The ordinary jointAP has a different coefficient and cannot substitute.

Actual ImbalancedChen/P5ZU1011OriginalCountIntegral.lean, exists_S1_joint_count_le_saved: fix e,h,precision,m,n,eta,nu; inputs hendpoint, hden, hswitch; then exists common beta b with implication hpp -> joint count. hswitch requires |signedAP n N (fun _ => False) Q rho| <= C*N/log(N)^3 eventually even N. This exact root is unmasked S1; original masked root not inferred. Beta is chosen inside the root before applying hpp; do not add a stronger arbitrary-beta premise if a theorem for that actual choice suffices.

## 2. Exhaustive source HB classification for fallback

Let k be a nonzero fallback rank. Source charts have scales R_i and X=product R_i, each original group has at most six HB variables and product of its lower dyadic endpoints >=R_i/128. Original prime lower bound gives R_i >= c*N^(417/5000); retained X is comparable up to fixed factors to a product between N^(1-kappa0) and N. Original medium window is X^(3*zeta)<=U<=X^(1/3+zeta/4), zeta<a_star/100 with a_star=417/5000. A short variable has U<X^(3*zeta), long has U>X^(1/3+zeta/4).

If no medium variable exists, any group containing no long variables has product of lower endpoints <X^(18*zeta). Since X<=C*N and 18*zeta<a_star, eventually X^(18*zeta)<R_i/128 uniformly for all fixed groups. Contradiction. Therefore every group has a long variable. But the product of all lower endpoints is O(X), so three long variables give >X^(1+3*zeta/4), impossible eventually. Since k>=4, no retained nonzero fallback chart can have no medium variable. This uses only the original HB chart theorem and actual rank support, not a new arithmetic estimate. Empty charts and discarded trim have their own existing treatment.

| ID | Direct inputs | Single output and derivation |
|---|---|---|
| H14.F01 | primeWord literal four-cons definition, rankWeight nonzero witness, length of List.ofFn | k=4+length(cofactor.primeFactorsList), hence 4<=k<=11 by rank_support |
| H14.F02 | original chart support and prime lower bound | each R_i>=c*N^a_star; fixed c>0 |
| H14.F03 | source X<=C*N, zeta<a_star/100 | X^(18*zeta)/(c*N^a_star/128) tends to 0; choose uniform eventual threshold |
| H14.F04 | no medium, a group with no long, <=6 short variables | group lower-endpoint product <=X^(18*zeta) (units cause no issue); contradict R_i/128 via F03 |
| H14.F05 | F04, finite disjoint original prime groups | at least k distinct long slots |
| H14.F06 | source complete lower-endpoint product <=C'X, all endpoints>=1, three long slots | X^(1+3*zeta/4)<=C'X, impossible eventually |
| H14.F07 | F01,F05,F06 | every retained nonzero actual fallback HB chart has at least one medium slot |
| H14.F08 | F07, original PP premise (iii) | all high-rank fallback modulus contributions on these charts need actual M licence (unless a different manuscript-valid proof is supplied); E4/E5 do not provide that licence |

No branch assignment dependent on q or its coefficient sign can change F07 without a new product-side decomposition and proof. In particular the no-medium long bounds do not estimate the missing medium contribution.

## 3. Fallback family is genuinely nonempty (not a vacuous guard)

For the S1 E=False mask, choose logarithmic coordinates (x,y,z,w) in the four disjoint rational intervals [230,231]/1000, [150,151]/1000, [140,141]/1000, [130,131]/1000 respectively. By the original prime interval input (PNT, or Bertrand on a sufficiently wide positive exponent interval), for every sufficiently large even N=2^j select a prime in each interval of powers N. All are odd, in the additive carrier, strictly ordered; w>=417/5000, y<19/125, x<59/250. Thus the actual jointSelector admits the reversed ascending tuple.

For every selected-mask policy with selected mass s, cap=min((1+s)/2,57/64-3s/2)<=153/256, because 3/4 of the first affine term plus 1/4 of the second is exactly 153/256. W cap=153/256-3z/8<=153/256. But fullSquare at j=3 is x+y+z+2w>=780/1000=39/50>153/256. Hence every one of the sixteen policies fails the required full square at the tuple itself. Nonzero chosenTag would give wholeBoxEligibleTest=true from boxPolicy_certificate and a valid point of the owned closed box, contradicting this strict inequality via the soundness of the whole-box gates. Therefore tupleTag=0 for any admissible fixed grid n (use actual owner/cell lemmas).

Let P be fullPrefix of the four primes. N^(.650)<=P<=N^(.654). Choose prime r in (N/(4P),N/(2P)) using the original prime interval input at scale N/P tending to infinity (PNT supplies open endpoints). Then r>N^.346/4>N^.141 eventually, so r is above the required second-smallest prime cutoff. P*r is in (N/4,N/2); strict product condition and roughNumbers hold. Consequently this is an actual fallback label of rank 5, and rankWeight=1. The smooth trim eta(P*r/N^(1-kappa0)) equals 1 eventually. In a nonzero original dyadic chart at this tuple the j=1 HB term in each original group has mu slot 1 and log slot the original prime, with the latter nonzero and rough. Its four marked log slots lie within the medium window for large N by their fixed exponents strictly below 1/3 and above 3*zeta. Thus at least one retained medium chart exists on the actual original fallback support; the F07 statement in fact applies to every nonzero retained chart.

| ID | Direct inputs | Single output and derivation |
|---|---|---|
| H14.F09 | four rational exponent intervals, original prime interval existence, even N=2^j | four distinct odd primes, bounds and strict order |
| H14.F10 | F09, actual jointSelector membership and E=False | literal joint tuple in carrier and band |
| H14.F11 | cap definition, 3/4 and 1/4 nonnegative sum one | every ordinary cap<=153/256; W cap<=153/256 since z>0 |
| H14.F12 | F09, fullSquare j=3 | >=39/50>153/256 by rational arithmetic |
| H14.F13 | F10–12, owner in cell, cell subset closed box, boxPolicy_certificate and sound wholeBox test | tag zero by contradiction; fallbackTuples membership |
| H14.F14 | F09, fullPrefix product | N^(.650)<=P<=N^(.654) |
| H14.F15 | F14, PNT on (N/(4P),N/(2P)) | prime r in this open interval, r>N^.141 for sufficiently large N |
| H14.F16 | F13,F15, cofactors/roughNumbers definitions | actual label with 1/4<P*r/N<1/2 and primeWord length 5 |
| H14.F17 | F16, rankWeight and actual labelled prime carrier | nonzero retained rank-5 original support after smooth trim |
| H14.F18 | F17, original dyadic partition and j=1 HB identity at prime, common rough cutoff | nonzero HB chart with medium slots; no zero/empty-family escape |

## 4. Consequence for the previously constructed high-support modulus

The earlier P08.FX01–16 witness uses a legal parameter example e=precision=1/100000, h=1/1000, m=20, N=2^j, with rho(q)=1 and q>=N^0.5978 on the inactive compact ancestor. The three original M gates force q<=C N^(153/256) for every licensed convolution, independently of chosen U. Since 0.5978>153/256, that coefficient cannot be recovered as a sum of M-licensed convolutions (the low-rank/classical part is also too small). Combine this with F07 and F17: the general whole-box PP route fails on these admitted parameters; the prior integrated claim that Brun covers the missing support is not a repair. The example is not a counterexample to hswitch, nor does it show that the parameter choice actually used by hden must be this example.

## 5. Corrected minimal design cut and exact reopening conditions

- Keep hendpoint, hden, hswitch and actual-beta hpp separate. Keep n48 reference result and original aggregate target unchanged. No numerics can repair the missing signed analytic licence.
- First test the actual common admissible parameter choice, not arbitrary supported moduli: require a proof that hden at fixed K0 and all original margins allow e,precision,h,m with 2e-precision>11/32000 plus local-scale and sigma reserves. This sufficient support-cap test follows from the existing q<N^(299/500-2e+precision) bound. It is not a necessary condition on every possible method, and a cap pass is not a factorization licence. If the source only proves hden by e->0, a fixed positive e cannot be justified by that limit. Do not change K0.
- If the chosen parameters pass the cap test, still require every high-rank inactive and active actual coefficient to have the four M gates on all retained medium charts, with the same rho and original actual scales. This is P08/FC11+FL08/FL09; no new generic wrappers. An actual bound may use a sharper support theorem instead of the coarse cap test.
- If the chosen parameters cannot meet the cap or whole-box requirement, P08 remains mathematically blocked under this insertion theorem. Find a source-authorized different treatment of the actual missing contribution, or report the gap; do not use no-medium Brun, arbitrary BV above 1/2, or an unsupported new axiom.
- M14/M15 shared spectral proof, H248 actual action/count licence, directed n48 aggregate and physical density connection remain separately open. Reuse existing proof/cache and prior numerical records; no new bulk check is launched.

Status: DESIGN_OPEN / CONSTRUCTION_LOCKED; 0 newly accepted Lean nodes, 0 new formula closures. This correction closes only the decision question whether high-modulus support can be rerouted to the original no-medium branches. It does not finish the F086 proof or the full blueprint. The source-level mathematical derivation above has not been formalized or independently kernel-checked.
