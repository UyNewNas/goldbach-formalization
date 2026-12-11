# F086 V48 — full historical n48 replay binding, literal H248 data and strict-box chord proof

Baseline V47 2c07c0abfdcb4499a7e4aa7e81c299dda5fa8854. DESIGN ONLY. Preserve E=false, ALL16, n48, H248, K0/K*/Kseed, B48. No new axiom, Lean edit/build, full numerical replay, priority/paired deletion/slope credit, or scope expansion. Correct V47's missing historical full-row numerical evidence: actual earlier independent replay exists. This round read pinned source reports and compared exact fields and all 400 literal table integers; no claim of a new per-row integral replay, original archive byte verification, or Lean acceptance.

## 1. Actual full historical replay, cross-version binding

Paper repo UyNewNas/chen-imbalanced-semiprimes at audit pin 0b77063575b7e8fad97659906952e25ba5420c33:
- verification/data/independent-sharp-248-four-min48-replay-20261008.json blob ec504df4ee1557ecc89df5ee68308aa70ecb800c. Status PASS_INDEPENDENT_ALL_1190700_FOUR_MIN_FLOORS_GEOMETRY_AND_COST_REPLAY. 112-bit interval, 48 rational atanh terms, 8192 omega mesh, elapsed 165.622s, no author numerical imports (shared independent engine explicitly recorded).
- verification/data/sharp-248-four-min-48.json blob 4df82c2505be54b6d198c0608eecb678a186eb14. Original author's n48 summary, Q80, K0=67619/10000, omega mesh4096, exact B48.
- proof-library/source/sharp-248-four-min48-independent-review-20261008.tex blob 222f3f6beb76446a880496db43cb1258fa3ace53. Actual per-row mathematical procedure: all 16 vertices for each saved ordinary method, full/selected/W gates, residual range, closed H-cell minimum, separately convex reciprocal majorant on strict rectangles; tied simplex constant reciprocal upper bound times exact mass; switched actual argument interval and Buchstab envelope.
- audit/20261130/06-paired-parent-round8.md and round8_parent_scan.py. Frozen 1106 record-0638 actual full row stream obtained and checked in that audit. This later audit did not independently replay every remaining floor but its canonical stream is identical to earlier complete replay.

Current-turn exact comparisons (BigInt): all_rows_checked=1190700, floor_shortfalls empty, all three historical reports' row stream SHA256 identical 16e119b67306906b7b0d033c7df5c6e739238c22aa2742a21c196d98870ebf17. Original and independently usable total gain exactly 5008990161747276788863/75557863725914323419136. Independent total lower 344215937776596284257597246363985/5192296858534827628530496329220096 strictly exceeds stored gain. Two individual original gain fractions sum to exact total; original U10_U11_cost_upper equals locked B48 by cross multiplication. Counts of methods exactly sum to row totals and ordinary counts match author summary. Historical minimum geometric integer slack 768>0, minimum scaled floor slack 3119120389000413495701102724644864>0. (Neither is a global analytic error reserve.) All these comparisons actually executed and pass. No fresh row scan.

                         U10       U11        Total
 rows                    249900    940800     1190700
 strict rectangles       194580    830208     1024788
 tied simplices           55320    110592      165912
 ordinary saved          105655     67796      173451
 switched saved          144245    873004     1017249

Historical original methods:
 U10 {1:7656,3:1354,5:1167,6:14311,9:2367,10:18277,12:60523,0:144245};
 U11 {1:29651,6:10653,10:12731,12:14761,0:873004}.
Thus only saved masks 1,3,5,6,9,10,12 occur (7 selected masks) and no saved W tag 16. This does NOT delete any of the 16 original candidate policies, alter the original row winner data, or allow dropping W from an ALL16 envelope implementation. It means the saved row witness consumer, once raw records bind, does not require an actual W-selected row at the n48 ROOT. Descendant inherits the actual root policy, hence if building strictly this saved-method consumer rather than a different ALL16 argmin, no W-root descendant is needed; retain the whole W design for scope and for other actual callers. Do not claim that historical absence proves W is globally ineligible or never gives better bounds.

Historical original witness SHA256 4a7e02a9179da1016a69472ee1f439dc3caf9d06bd45f9e4d1a7e22162c0900d differs in file bytes from 1106 record-0638 historical SHA256 93bd7215e120cf7f3611249ab65830234d9ea570307d2514ab0b60fd8f612e6e. Canonical seven-column stream hash binds the row payload, not enclosing JSON byte identity. Original historical script hashes are recorded, scripts not found in this pinned repo tree. Original raw record-0638 not read in this turn: Workspace 429 and alternate Slava task c9ad7e806440455fa7940f9637e5a7b8 succeeded with empty output. No inference that files are absent in all environments. Full historical numeric replay is a retained external computation receipt, not a theorem premise that may be introduced as an axiom. Current design can specify deterministic proof certificate extraction with exact original rows, no new multi-million cell generation.

## 2. Exact original table-source text binding (actual current check)

Read paper verification/data/expanded-w2-midpoint-table248-v1.json blob b5df1fe8c616b26204892f6f646f33cf79603d1b. This is the historical adopted 248 array (184+64, K_W2=6.7619, K_W1_retained=6.7633), the precise filename bound in both n48 historical reports. Read current formalization:
 ImbalancedChen/Part5AdoptedUpperTableData.lean blob 05cb106e895c37867be8de12520019db30d3c7e5, H248Numerators;
 ImbalancedChen/Part5AdoptedH248Data.lean blob 0167f87b1f2e521259930c34974868be6e2e599d, adoptedH248Numerators (lower h).
Parse literal integer vectors, compare exact strings to corresponding JSON arrays, all 200 H + all 200 h entries equal. Denominator 2^80 exact, all 201 grid endpoints equal 1+i/50 by rational cross-multiplication, all 400 integers in [0,Q80]. Also check actual H indices 50..99 nonincreasing (not assume global monotonicity of h or all H). H49=H50=37051106177624312459104, root clamp at 2 has exactly this numerator; H minimum among indices49..99 is11707530690634435213465. All comparisons pass. Blob identities read, raw historical file SHA256 from historical receipt not freshly computed; do not imply cryptographic verification of original release ZIP. Historical V44 recurrence audit established frozen stored 248 <= freshly replayed 248. Do not replace the adopted array by stronger 430 or a reinitialized recurrence. Exact current 400-entry data binding removes source-table substitution ambiguity, not analytic validity or Lean kernel acceptance.

## 3. Root actual parameter bounds, no extrapolation

For every point of actual U10/U11 ordered domain S>=4a, all coordinates>=a, lambda<=Lambda=153/256. Then 2lambda<=2Lambda<1+4a<=1+S, giving (1-S)/(lambda-S)>=2 for L>0. Full square at fourth slot forces L>w>=a. For selected mask with k selected slots, L=lambda-S <=(1+b)/2-S =1/2 - b/2 - (S-b). If k<=2 this is <=1/2-(4-k/2)a<=1/2-3a=.2498. If k>=3, use other cap plane L<=57/64-3b/2-S<=57/64-(4+3k/2)a<=57/64-(17/2)a=.1826625<.2498. W branch L<=Lambda-3a/8-4a<.2498. Hence L/w<=.2498/a=1249/417<3, exactly the root parameter range in independent review. This proof uses all16 candidate dictionary, not assumption that chosen root always one mask. With actual s=max(2,L/w) in [2,1249/417], ordinary A_+=1. H table only needs cells49..99 at these ROOT queries; recurrence still uses full table up to 5 for descendants. No new extrapolation. Check at a closed-cell knot by min of adjacent entries, and root clamp min(H49,H50), both literal. Because verified adopted H indices50..99 nonincreasing and H49=H50, the minimum over any closed subinterval of this root range is its literal H at right endpoint. Can use direct scan of intersecting closed cells instead, no assumed monotonicity. If near-cap lowering/rounding gives slightly larger argument, freeze common precision and use expanded reachable range for physical parameter; at a fixed endpoint knot closed-cell min pays either side. No replacing actual sharp H by a corner atom. Finite positive compact refinement and V45–46 supply the arithmetic bridge conditional on analytic inputs.

## 4. Actual original strict-rectangle directed reciprocal majorant

This is the missing mathematical implementation detail of V47: ordinary stored gains on strict rectangles are NOT necessarily supported by constant 1/L_min. Historical actual source uses separately convex reciprocal majorant integrated against product logarithmic measure.

For saved mask p or W, L(v)=min over its affine residual planes (one for W) l_j(v)=capPlane_j(v)-S(v). All strict gates checked on the entire closed rectangle by evaluating each signed affine cap-minus-gate at all 16 vertices. In particular L>=w+reserve>0. W requires x<mu and W>(1+x)/2 when x<mu; original W gate v(x) is the same on that interval. For both selected cap planes, l_j>=L>0. Thus f(v)=1/L(v)=max_j 1/l_j(v). Along each coordinate independently, affine positive l_j yields convex reciprocal (second derivative 2 coefficient^2/l_j^3>=0); finite max of convex functions convex. Hence separately convex. Iterating 1D chord inequality on rectangle B=prod[l_i,h_i], define u_i=(v_i-l_i)/(h_i-l_i). Then
 f(v)<=sum_(e in {0,1}^4) f(vertex_e)*prod_i (u_i if e_i=1 else 1-u_i).
Proof by four successive chord inequalities, nonnegative coefficients at every step. This is not claiming globally joint interpolation equality.

Define exact log mass J_i=log(h_i/l_i)>0 and
 W_i0=(h_i*J_i-(h_i-l_i))/(h_i-l_i),
 W_i1=((h_i-l_i)-l_i*J_i)/(h_i-l_i).
These are int_l^h (1-u)dt/t and int_l^h u dt/t, hence nonnegative and sum to J_i. Independently integrate the multilinear chord against product dmu4; obtain
 int_B dmu4/L(v) <= sum_e (prod_i W_i,e_i)/L(vertex_e).
Use rational interval log bound for each W, directed upper endpoints after the signed subtraction; weights mathematically nonnegative, clamp a lower interval endpoint to 0 only when direction sound. Because each L(vertex)>0 rational, products of upper W and sum of nonnegative terms give a rational upper bound. Multiply by 4(1-H_low) with H_low valid throughout B; numerator nonnegative. This reconstructs the ACTUAL historical strict ordinary cost method, tighter than constant max reciprocal. No factorial applied to this nonconstant rectangle majorant. For tied-index simplex B_ord use f<=1/L_min (min over all full-box vertices and both affine planes), exact log mass from V47, as historical checker. Tied block includes strict chamber only, not repeated primes. At root actual H reachable range can be computed by the original conservative residualLower/Upper divided by w upper/lower (with positive guard), or exact tighter ratio via affine pieces. Do NOT use tighter alternative to claim original witness match without verifying direction. For signed affine fractional bound ratio l_j(v)/w(v), each value lies between vertex ratios: multilinear weights a_e>=0, sum=1, numerator sum a_e*l_j(e), denominator sum a_e*w(e); rewrite as weighted average with weights a_e*w(e)/w(v). For min of planes, lower=min of all vertex ratios and upper=min_j max_e ratio_j safe. No claim max min equals max vertex of min. Historical checker may use coarser full range; both are valid if actual directed saved gain comparison holds.

## 5. Actual switched directed gain and proof-checker consumption

Use actual frozen switched argument interval (1-S)/z in [77/38,8], omega upper bound on whole cell. Existing source-only P5ZU1011OriginalSixteenTightSwitchedBoxes.lean blob 3b744decbe98b9de67da09cc3a0674b89ef75154 proves generated interval suppliers at currentK; must specialize numerator omega bound and multiply by literal K0*Z_C, not use currentK as K0. For tied or strict use exact Z_C from V47. For both methods use baseline lower A_C^- <=K0*C_omega Z_C, and cost upper U_C^+ from section4 or switched. Check integer saved g_C>=0 and g_C/Q80<=max(0,A_C^- -U_C^+). If gain>0 this yields actual row bound by chosen valid method; if gain=0 use baseline regardless of candidate. All quantities directed, not subtracting actual lower counts. Witness tag selects one method; no need to establish minimum is achieved at same method everywhere or to equate static corner winner to saved tag. No priority or slope gain here.

Existing source-only reuse:
 P5ZU1011OriginalSixteenCorrelatedBoxCertificates.lean f3745fd71e7c2d8d3effff376f4d1c36764bbac4: strict signed affine cap-minus-gate checks, both W gates.
 P5ZU1011OriginalSixteenOrdinaryBoxBounds.lean a69369449f54a5d4a8f6e641e7c1c4e3d45aec2f: actual literal full scalar interval extrema, residual positive guards.
 P5ZU1011OriginalSixteenTightRationalIntegralCertificates.lean 3f041b6ef32c2a7ff4f4faaa821364ea6ac69331: true minimum rational upper/lower program soundness on a DIFFERENT generated grid; its finite check not evaluated and its coarse rectangular weighting not historical n48 chord. Reuse component bounds, not assert a passing instance at B48.
 P5ZU1011OriginalSixteenStaticCellWinner.lean frozen corner H does not by itself yield original saved row or interval minimum; do not require this unnecessary equality. Use literal saved method dispatcher and actual whole-cell closed H range.

The final deterministic certificate construction has fixed row list input (original record-0638), fixed literal H array input now text-bound, original log and omega interval proof, all16 gate circuit, strict/tied mass formulas, chord formula, integer floor comparisons. Output per row A_C-g_C/Q80 upper bound on the true limiting count, with conditional actual arithmetic suppliers OW16/RC07/H248. Fold exactly once over disjoint row owners, compare fixed sum to V47 B48 identity. Historical independent full replay proves that the original numerical algorithm had all 1190700 passing comparisons, but raw rows and exact numerical certificates must still be imported and checked by Lean proof, not admitted as external axiom. If any implementation uses different precision or bound and fails a comparison, use original directed algorithm or certified refinement inside that row; no new gain and no change of B48. Do not bulk re-enumerate data before design; reuse saved certificate stream.

## 6. Atomic ledger and stop boundary

FB01 pinned full October replay and frozen November row stream identity — CHECKED current report comparisons.
FB02 exact original gain totals, B48, method counts and positive margins — CHECKED current report comparisons.
FB03 200 H + 200 h literal Lean-to-JSON equality, denominator/grid/range — CHECKED current text data.
FB04 root alpha>=2 and exact s<3 bound — explicit mathematical derivation.
FB05 verified root-range monotonic H, closed knot/clamp — CHECKED current data and lookup reasoning.
FB06 separately convex reciprocal (positive affine) and 4D chord — explicit derivation.
FB07 product logarithmic chord weights — explicit derivation.
FB08 directed strict ordinary cost, tied constant reciprocal, cap-minus-gate and scalar lookup — explicit design using original saved algorithm; historical full numerical replay evidence.
FB09 switched omega*Z and nonnegative gain check — explicit design using original supplier.
FB10 actual row-method consumer (no corner equality requirement), finite sum V47 — conditional on real count suppliers and exact certificate.
FB11 original raw row/certificate byte import and kernel-certified proof checks — OPEN, implementation not started.
FB12 actual ordinary/switch analytic count suppliers and H248 valid on actual families — OPEN (F041/F043/F023/F037, original singleton nonmedium, beta/raw density).
FB13 final F086 theorem — OPEN.

Numerical portion now HISTORICAL FULL REPLAY PASS, with current 400-entry source and report binding. Earlier V47 statement that remaining original row floors had no verified historical evidence is superseded. No fresh full replay or Lean validation. No need to keep inventing numerical proof subtasks. Still need actual analytic shared inputs and same-rho count/recurrence supplier; distinguish proof design of certificate consumer from actual exact witness import/checking. F086 DESIGN_OPEN / construction LOCKED.
