# F086 V7 — real Buchstab two-sided recurrence, closed cells, finite H248 induction

Baseline d936e80403eb181942198fb3ea97ba8dbe1a12db. DESIGN ONLY. Keep F086 locked, no Lean source changes/builds, no repeated table generation. Sources at paper b09e5791235ea2249ebc100db9d728251b276efa:
- proof-library/source/own-chen-table-insertion-chain-20261009.tex §2–3 (24→56→120→184→248).
- proof-library/source/new-finite-double-sieve-recursion.tex, finite operators (use actual table anchor 6, not preliminary M=10).
- proof-library/source/second-seed-certified-finite-feedback.tex, actual four-step seed; second-seed-stable-prefix-extension.tex.
Current branch exact source suppliers:
- P2EnhancedLiteralSieveError.literalCount_eq_markedQuotients, mem_literalCarrier_iff.
- P5OriginalActionMassBound.lean 83ea6153a77cfaa3c35068704f6682196f894529: actual 36 rational tuples, W1/2 feedback definitions, buchstabUpperDomain/buchstabLowerDomain.
- Part5RenewalTablePrimitive.lean 668c5530b9ba329b5930c74ab2508547c1ebc64d: tableTail_eq_finite_log, upperTransition/lowerTransition, their continuity. This is actual scalar integration, NOT actual count permission.
- Part5OriginalUpsilon5FloorKernel.floorKnotValue and floorStep, Part5UpperTableLookup.lean e23221849dc023139ffd5bd8d1a0f31b4f6ce041: upperFloor, upperRoot, min at knots. P5OriginalFeedbackTableKernels.weightedTable_integral_atom_sum is generic in actual old numerator arrays.
- P2SimultaneousTableIteration.lean 163fd1d888b628dcacfbcb73e2e08adce688aa2b and P2TableActionSoundness: existing rounded suffix integer algebra. Their Sound refers to wuImprovementLimit, NOT the actual manuscript marked families. Do not use that theorem as H248 licence; zero-seed ordinary bank remains zero. Reuse only integer arithmetic and index derivation, not the unrelated semantic conclusion.
- Part5AdoptedUpperTableData.H248Numerators and Part5AdoptedH248Data.adoptedH248Numerators are exact serialization, not proof of lineage. P5OriginalActualTableFeedback uses final H248 arrays, must not use them as old input for generation induction.
Source inspected, no compiled receipts verified in this turn.

## 1. Literal finite Buchstab identity at a real marked parent

Fix N even>=4, B>0, Q<=N, R=Q/B>1, X=N/B, a fixed nonnegative marked box weight. Write C_B(z)=literalCount N B z. For y<=z and y>=2, use markedQuotients and Q_a(c;n) from V6. For each n>=1,
 Q_1(y;n)=Q_1(z;n)+sum_{q prime, y<=q<z} Q_q(q;n).
Proof: if n not y-rough, every term zero because a prime <y survives removal of any q>=y. If n z-rough, LHS=first RHS=1 and no q in band divides n; includes n=1. Otherwise n y-rough has a least prime factor q in [y,z); dividing it once leaves factors>=q, so Q_q(q;n)=1. Any other selected prime q'>q would leave the smaller factor q and fail roughness; q'<q does not divide n. Repeated q is allowed, hence no squarefree assumption or square exception is needed for THIS identity. Sum over actual markedQuotients; literalCount_eq_markedQuotients identifies each term, with p<N and exact strict/half-open boundary. Obtain exactly
 C_B(z)=C_B(y)-sum_{q in [y,z)} C_{Bq}(q).
The marked labels remain in the finite sum even if two labels produce identical Bq. Multiplying by nonnegative sigma and summing preserves equality. This identity is for literal mask 1; to apply ordinary source estimates at B or Bq, pay existing literal/source mask error separately, or reuse a proven literal actual ordinary supplier. It does not presume signed distribution.

## 2. Actual child and normalized Jacobian

For 2<=s<=5 set z=R^(1/s), y=R^(1/6). Let t_i be actual old exponents and T=sum t_i, L=nu-T, alpha=(1-T)/L>=2. For q in band define w=log(R/q)/log q. Then
 q=R^(1/(w+1)),  s-1<w<=5,
 L'=L*w/(w+1), alpha'=1+(alpha-1)*(w+1)/w=alpha+(alpha-1)/w>=2.
The child actual cutoff is q, its residual argument is exactly w, same total Q. q<z<=N^chi so retained ceiling and all old full and selected-remaining tests persist. New square test T+2L/(w+1)<nu for w>1; at s=2 the lower endpoint w=1 is not in the finite q band, but buffered compact interior avoids a zero margin. The source ordinary residual atoms still require the already specified merge/factorization supplier; bare prefix geometry alone does not prove signed PP. For classical Q<N^(1/2-margin), BV as in V4. For future-third branch retain chi<=c, not merely chi<=last slot. Parent anchor argument 6 is legitimate because R^(1/6)<=z. At child w<2, for upper bound compare to cutoff (R/q)^(1/2)<=q, A(w)=A(2)=1; ordinary zero defect valid. For lower bound w<2 use only count nonnegativity a(w)=0, h_old(w)=0. Old H(w) for w<2 is used only if prior generation has proved it at that actual state by cutoff comparison (seed or W action), not by ordinary upper sieve at w<2.

For u=log q/log R=1/(w+1), the child normalization relative to parent is 1/(1-u), times reciprocal-prime measure du/u; exact algebra of log(Q/Bq)=(1-u)log R. Derive du/dw=-1/(w+1)^2 and u(1-u)=w/(w+1)^2, so du/[u(1-u)]=-dw/w. Retain singular/totient factors: on fixed positive boxes new primes>=N^eta, their product ratio tends to 1 uniformly except divisor-of-N exceptions paid by reciprocal mass, as original source §2. Use exact marked PNT/reciprocal-sum supplier on compact boxes, not a statement for each B. Original ordinary mean licence and actual reciprocal supplier remain open; this is the exact bridge to them, not replacement by an abstract improvement function.

Choose finite child partition with all compact pieces strictly inside square/cap gates, fixed before N; remove tiny strips around boundaries and scalar table knots in varying w, then approximate by one-sided integrals. For an upper bound on parent, subtract lower child sums on compact subsets (child counts nonnegative on removed pieces); for a lower bound on parent, subtract UPPER child sum over full finite carrier, including strips. Their positive contribution must be upper bounded, not simply dropped: use ordinary upper with the admissible w>=2 cutoff or compare at w=2 on [1,2], and/or positive product bound for the small strip with same actual labels. For each fixed compact strip use finite positive mass and source estimate; at a cap equality require source buffered level and actual upper license on the full domain. The exact w=1 endpoint is excluded; arbitrary strip approaching it cannot assume uniform signed factorization. Concrete boundary-strip alternative: for q in the strip and cofactor rough at q, use V5 rough nonunit bound <=(1+eps)*Y/log q, unit q count <=R^(1/2) since alpha>=2. The fixed-floor labelled product family fits U if parent does; then strip mass normalized <=const times reciprocal log width (q exponent>=1/6), so o_width(1) uniformly after N. This is a legitimate positive upper substitute, pending same U. Do not apply a lower estimate to a removed positive child when deriving the lower parent.

## 3. Actual two-sided Buchstab improvement

Let normalized ordinary multipliers A,a be original linear-sieve functions, not the user-defined exponent a. On the actual old-generation licensed states assume:
 - upper child C<= (A(w)-H_old(w)+o(1))*Theta_child,
 - lower child C>= (a(w)+h_old(w)-o(1))*Theta_child for w>=2, and C>=0 below 2.
Both are averaged statements on fixed admitted labelled charts. For anchor at 6 use ordinary upper/lower only (discard old correction); actual physical cutoff and total level unchanged. The ordinary normalized differential identities are A'(s)=a(s-1)/(s-1), a'(s)=A(s-1)/(s-1) for s>=2, with initial linear-sieve values (source input; bind actual supplier, not an assumed new theorem). Integrate from s to 6 and substitute w=s'-1:
 A(s)=A(6)-int_{s-1}^5 a(w)dw/w,
 a(s)=a(6)-int_{s-1}^5 A(w)dw/w.
In first identity a(w)=0 on [1,2]. Applying finite identity with anchor upper minus child lower gives actual upper parent
 Phi_s <= [A(s)-int_{max(2,s-1)}^5 h_old(w)dw/w+o(1)]Theta_Q.
Applying anchor lower minus child upper gives actual lower parent
 Phi_s >= [a(s)+int_{s-1}^5 H_old(w)dw/w-o(1)]Theta_Q.
No sign change hidden: positive h increases a subtracted lower child and positive H decreases a subtracted upper child. Both feedback integrals have nonnegative kernel. This recovers exactly P5OriginalActionMassBound's original Buchstab operators and Part5RenewalTablePrimitive.upperTransition/lowerTransition after old-array binding.

## 4. Closed cell soundness and exact integer suffix

Let g_i=1+i/50, i=0..200; cell i is [g_i,g_{i+1}]. Q80=2^80 (not total sieve level Q). The induction invariant is a bound for EVERY eligible physical s in the closed cell, not just its right endpoint. H is nonnegative on [1,5], h nonnegative on [2,5], outside supported range use zero defect and ordinary licensed baseline. At s<2 lower defect zero. For each cell i>=50, choose r=g_{i+1}. Since h_old,H_old>=0, raising integration lower bound decreases integral; for any s in cell, upper candidate at r <= upper candidate at s, and similarly lower. Thus no assumption that actual defects are monotone and no transport of A(s) by count monotonicity for s>3. The latter would be invalid without a baseline difference. For W1/W2 target s_*<=3 and any cell right endpoint<=s_*, monotonicity of raw count at smaller comparison cutoff s_* suffices because A(s)=A(s_*)=1 on [1,s_*]. If a cell below 2 is given a positive H by comparison at 2, require target physical cutoff <=ceiling and retain comparison; A=1. The cell crossing at s=2 is represented by two closed cells with lower data below 2 zero, so existing floorKnotValue min may conservatively give zero there. Do not silently change min to max or half-open lookup for pointwise consumers. At s=1,5 use unique adjacent cell. At an interior knot choose min of adjacent values, which is <= each independently licensed bound; exact support guard remains. Clamped four-prefix root max(2,s) can place a whole positive-volume box at knot 2, so do NOT erase those atoms using a scalar almost-everywhere identity.

For r=g_{i+1}, r-1=(i+1)/50=g_{i-49} (i>=50). Upper start k=max(50,i-49), lower start k=i-49. At scalar integral, endpoints measure zero, so exact integral of old step table on [g_k,5] is sum_{j=k}^{199} X_side[j]/Q80 * log(g_{j+1}/g_j), via tableTail_eq_finite_log. This is not a claim about a pulled-back constant knot. Let L_j be saved nonnegative integer with L_j/Q80<=log(g_{j+1}/g_j). Then
 e_j=floor(X_side[j]*L_j/Q80)
 implies e_j/Q80 <= (X_side[j]/Q80)*log(g_{j+1}/g_j).
Proof nonnegative X preserves log inequality, Q80>0, Euclidean floor <= rational; sum gives the directed integer suffix candidate. Existing P2SimultaneousTableIteration.suffixNumerator matches these exact indices/per-product floors; roundedProduct_le and its cast algebra may be reused independently of wuImprovementLimit. Actual archived L_j lower endpoints must bind to original certificates, not zero weights. If archive differs by one-floor-per-sum vs per-product floors, preserve original exact evaluation, not this conservative substitution. Need inspect stage records to confirm the actual ABI and final arrays; no replay performed here.

## 5. Concrete finite-depth floor and seed induction

Read actual 36 tuples in P5OriginalActionMassBound. Exact rational min s=101/50 (4th tuple); independently parsed all 36 in this turn. Therefore W2 ordinary pair retains L' >= L*(1-2/s)>=L/101; singleton retains >=L*(1-1/s)>=51L/101. W1 singleton retains >=7L/12. Buchstab retains >=L/2. All old branch ceilings are preserved as above, and any added prime has exponent >=L/6 (W1/W2 a0>=1/5, Buchstab w<=5). For a tree with at most D successive ordinary descents, induction L_d>=L_root/101^d, hence all new ordinary and switched prime slots at each terminal have floor >=L_root/(6*101^D). Add the old marked floor and all finitely many strict buffers, choose eta below the min, e.g. eta=min(oldFloor,L_root/(12*101^D)) on a fixed buffered root with exact L_root lower bound. If applying separate seed subtree/anchor comparisons, D must include its depth, not assume D=248. This enormous theoretical denominator is not a numerical workload, not a chosen production precision and not a uniform-in-D theorem. Each generation has finite choices, one finite partition; positive cutoff theorem chooses HB precision after actual D/family fixed. It may expose genuine mainline B licence failure; no claim that fixed positive floor alone proves enhanced PP. Distinct old and new primes follow strict below-old-ceiling interior; boundary costs as §2.

Seed actual J2^omega at K=6.81 requires W2F/WS coarse action and ordinary suppliers at literal second-seed parameters (11/5,227/50,353/100,29/10,61/25), source lower endpoint 24479824718463837928127/2^80 >20249/10^6 >1/50. Nonzero J0=1/50 comes from zero-feedback W2 action on every admitted state with seed comparison cutoff<=ceiling. No variable-kernel saving required for this initial seed. Prior upper H_J on [1,S], S=11/5, produces h_J(w)=J log(S/(w-1)) on 2<=w<=1+S via real lower Buchstab identity. For child v in [w-1,S], its seed comparison cutoff exponent L*v/((v+1)*S)<=L/(v+1), by v<=S, so actual comparison below its new smallest prime. Thus h_J needs only parent physical cutoff admission, NOT an extra parent seed cutoff L/S<=ceiling; the child comparison license is proved at child. This resolves potential circular overrestriction. Source lambda>13/100 from first feedback certificate, all supports exactly source. Apply W2 at S with old H_J and derived h_J, nonnegative feedback; Jnext=20249/10^6+13J/100. Recomputed exact four values using rational BigInt:
 J1=22849/10^6,
 J2=2321937/10^8,
 J3=232675181/10^10,
 J4=23273777353/10^12 >2327/100000 by 3777353/10^12.
The strict gap follows integer difference. At every step use old J only, first derive lower, then upper; compare at S for smaller physical arguments using A=1. These are mathematical implications and rational computation, not a checked numerical interval or proof of actual signed/positive inputs. Initial table fill uses downward-rounded 2327/100000 for upper cells whose right endpoint<=S and zero lower and other upper cells, unless original archive has an additional proved initial option; do not assert exact historical seed bytes without inspection. Only the directed true value is permitted; exact initial data and lambda certificate still to bind.

## 6. Generation induction actual invariant and terminal

For each fixed stage record n, invariant: each actual supported old cell entry divided by Q80 is a valid lower defect for actual upper/lower count on any admitted FIXED positive marked chart at same physical level, with all margins in §2 and finite depth; zero defect outside support via ordinary baseline. Quantifiers: fix chart, target cell, action, all precision choices first, for every eps>0 choose threshold; no uniformity over arbitrary moving families or infinitely many depths. On an action's child partition, use old-generation invariant on its finitely many fixed compact boxes; choose common threshold max for each finite collection of error payments. For parameter varying within closed cell, lower integral at right endpoint and continuous ordinary A/a and finite box partitions give entire-cell estimate; equality knots/structural clamps use actual min and comparison rather than discarding. Scalar integrals in W feedback use actual old array, not H248Numerators until final. Numeric coefficient enclosures weighted by nonnegative old ints, downward rounding <= analytic action. For each cell new entry is max(old, all licensed candidates, zero). Each is an available real upper/lower bound at the same state, so max of defects remains valid; choose max threshold over finite actions. Do NOT add overlapping candidates or read partially updated new table. All 400 entries hence preserve invariant. Induct on the actual 24→56→120→184→248 sequence (increments 32,64,64,64 after first 24); each stage's literal action bank, K and base recost must be exact. V4–6 give ordinary/switching algebra; V5 WS44 still missing saved variable gains. The original H248 table arrays cannot substitute for a proof that all preceding stages satisfy this invariant. Once exact numerical replay/record comparison is bound, invariant yields the final real H248/h248 licences, then instantiate F086 ordinary four-prefix families at their own Q, ceiling and clamp; source P5ZU11ActualH248Ordinary existing finite-atom integration may be reused but supplies no real count permission by itself.

## 7. Atomic obligations (new local route; no duplicate frameworks)

| ID | Direct inputs | Single output |
|---|---|---|
| BC01 | literal rough n, y<=z | nonrough and z-rough cases of identity |
| BC02 | least prime factor q and quotient divisibility | unique summand for remaining case, including repeated prime |
| BC03 | BC01–02, literalCount_eq_markedQuotients | exact count identity |
| BC04 | nonnegative finite labels | weighted identity retaining multiplicity |
| BC05 | q in half-open band, log positivity | w relation and domain s-1<w<=5 |
| BC06 | BC05, same Q and alpha>=2 | L', alpha', physical cutoff q |
| BC07 | BC05–06, old gates, ceiling | new square margin on interior and old branch preservation |
| BC08 | child w<2 | actual upper comparison at 2, lower zero, no invalid ordinary theorem |
| BC09 | log residual identity, reciprocal PNT, original local factors | exact child-to-parent measure, real supplier binding open |
| BC10 | elementary derivative and BC09 | change du/[u(1-u)] to -dw/w |
| BC11 | positive counts and compact inner partition | correct lower child approximation |
| BC12 | fixed positive family U and rough envelope | upper payment of removed boundary strip; U licence open |
| BC13 | original ordinary differential identities | two baseline cancellation identities at 6 |
| BC14 | BC04–13, ordinary upper anchor and prior lower child | real upper Buchstab bound |
| BC15 | BC04–13, ordinary lower anchor and prior upper child | real lower Buchstab bound |
| BC16 | nonnegative integrands, s<=cell right endpoint | sound full closed cell, not defect monotonicity |
| BC17 | g_i rational formula | exact two start indices |
| BC18 | tableTail_eq_finite_log | exact finite sum for old array |
| BC19 | actual directed log endpoints, floor arithmetic | sound suffix candidate (ABI binding pending) |
| BC20 | licensed neighboring cells, floorKnotValue | conservative actual lookup at knots |
| BC21 | 36 exact tuples, W1/Buchstab gates | residual floor 1/101 and new prime floor L/6 |
| BC22 | BC21, fixed finite recursion depth D | explicit positive cutoff eta for all descendants |
| BC23 | W2 coarse seed actual count, exact J2 lower endpoint | actual H_{1/50} (analytic/numeric licence still open) |
| BC24 | BC15, H_J, v<=S | actual h_J and child seed cutoff proof |
| BC25 | seed feedback lower coefficient, BC24 | exact next J, previous-generation only |
| BC26 | four rational steps, seed comparison | actual short-support seed 2327/100000 conditional on prior licences |
| BC27 | BC14–20, V4–6 and exact action records | all candidate cell bounds from old generation |
| BC28 | BC27, finite candidates, max threshold | new 400 entries valid simultaneously |
| BC29 | BC26–28, exact 5 stage chain and final array identity | actual H248/h248 licenses; upstream and archive incomplete |
| BC30 | BC29 and actual four-prefix state eligibility | real H248 upper option in F086, root not closed |

Before: Buchstab actual two-sided count derivation and induction incomplete. After: explicit finite identity (no square error), exact child normalization and endpoint, two directed recurrences, closed cell proof, exact finite floor and seed causality/round values. Still missing actual ordinary signed supplier and reciprocal integration (BC09/13–15), positive U boundary licence (BC12/23), certificate bytes/ABI (BC19/23/25/29 and WS44), actual n48 endpoint and ordinary jointAP. No newly accepted Lean nodes/formulas. Original and S1 F086 OPEN; construction LOCKED. No replacement of original formula or table, no bulk run. 
