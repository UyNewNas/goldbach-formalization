# F086 V54 — exact marked seven-window depth-four feedback adapter (design only)

Baseline V53 4b0fa2a6820075ca8a5b3bee706a5d3d75d6141f. Scope: original short Seed branch only, E=false, same Q, same ALL16 selected marks, same H248/n48/K0/B48. No new theorem assumptions presented as facts, no Lean edits/build, no numerical row replay. This is a precise consumer/producer separation for the actual descendant families; not a substitute for H248 over all other s intervals.

## 1. Actual source contracts read at V53

ImbalancedChen/P5ZU1011OriginalSameQSeedFeedbackCounts.lean:
* cell_short_seed_root_admission: for literal ordinary root t in its fixed cell, under the actual short inequality, returns fullPrefix identity, selectedProduct identity, coprimality, both IntegerSquareGates, Q/b>1, residual log floor 417/5000, and cutoff Q b (11/5)<slot3.
* seed_feedback_child_admission: for actual occurrence kind in Fin 3 + Fin 4 and pair r, returns two primes in strict order, largest below ceiling, d=b*r.1*r.2 positive coprime N, next=appendUnselected old [large,small], selectedPrimes next=selectedPrimes old, both integer gates, residual floor aPrev/5, and next cutoff strictly below small.
* seedFeedbackSum sums seven labelled occurrence windows, not distinct products. seedFeedbackSeedCount is exactly this sum applied to literalCount at each child's 11/5 cutoff.
* eventually_seed_literal_feedback_and_mass: for all admitted b,Q with positive residual floor and all prime factors above cutoff, gives 5 C(b)<=R(b)+T C(b)+epsilon Theta_b and (5*13/100)Theta_b<=T Theta_b at a common eventual threshold.
* eventually_seed_descendant_feedback_average is the one-generation sum of these two inequalities; does not assert an analytic bound on signed R for any descendants.
* exists_cell_feedback_remainder_upper: root-only actual ordinaryTuples filtered cell, density hypothesis for actual attachedUpperCoefficient, six explicit signed AP summands plus reserve. Its upper main term is (5*(1-20249/1000000)+epsilon) times root Theta MINUS the three extracted masses. It is not a descendant-family theorem.
* exists_cell_short_seed_feedback_step: root upper-count assembly using an explicit child-defect hypothesis and same signed AP terms; its output is U11Adaptive.weight at the original short cell. Do not apply this root theorem to a synthetic Four tuple formed from a longer descendant.

## 2. Occurrence family and exact source admission

Fix an original short ordinary root family S, fixed rational ell and Q=N^ell. F_0=S with literal root slots. F_{i+1} is the dependent disjoint union over F_i of (kind,r), where kind is Fin 3 + Fin 4 and r belongs to its original seedFeedbackSingles or seedFeedbackPairs. The state at each occurrence contains old marked list, b=prod, ceiling (last prime), residual lower bound a_i, and both square gates. Preserve occurrence labels even if products coincide across windows or roots. Never replace F_i by image of product. Root mass identity with Theta of S.image fullPrefix uses the actual root injectivity/Theta additivity (must bind exact existing lemma or prove via sorted distinct primes and unique factorization); at descendants do not require injectivity.

D01 initialize using cell_short_seed_root_admission.
D02 for each labelled edge use seed_feedback_child_admission with aPrev=a_i and ceiling=last prime.
D03 set next ceiling=small, next old=appendUnselected old [large,small], next a=a_i/5; take returned strict cutoff, selected list equality, full and selected gates, Q unchanged.
D04 all old and new prime factors >= new cutoff: old primes >= prior ceiling by descending list; next cutoff < small < large < prior ceiling. For arbitrary p|next product use Nat.Prime.dvd_mul and prime divisor of a prime; for old factor use previous invariant. For Q/b>1 and log N>0, residual <=1 follows Q<=N and integer b>=1. No extra sieve admissibility premise.
D05 induction i=0..4 yields at most 12 marked slots, all distinct, fixed positive a_i=(417/5000)/5^i; a_4=417/3125000. This is a mathematical design using actual returned fields, not a compiled declaration. Each depth has finite number of occurrences for fixed N, but their number can grow with N.

## 3. Aggregate inputs, including the unresolved analytic producer

For fixed N define M_i=sum over F_i of Theta N Q {b} (fun _=>1), C_i=sum of literalCount N b (cutoff Q b (11/5)), R_i=sum of seedFeedbackRemainder N Q b, for i>=1. C_0 denotes original short root count, not an assumed pointwise literalCount identity. M_0 is root Theta after D01 and root mass identity. At every level keep all multiplicities. For positive tolerances and sufficiently large even N:
(A) 5 C_i <= R_i+C_{i+1}+u_i M_i (i=0..3). For i>=1 sum eventually_seed_literal_feedback_and_mass using D04; for i=0 use eventually_cell_short_seed_feedback_split and actual clean-to-literal upper comparison, exact root extracted masses.
(B) M_{i+1} >= (13/20) M_i. Sum the second source inequality for i>=1; root uses the actual cell_feedback_extracted_mass_ge identity (private; reuse inside same module or expose exact wrapper after design close). Dependent sum rearrangement only. Threshold independent of b,Q given fixed a_i; intersect four eventual thresholds, not one threshold per growing occurrence.
(C) R_i <= [5*(1-A)+v_i] M_i - M_{i+1} + e_i H_N, where A=20249/1000000. For i=0, use actual exists_cell_feedback_remainder_upper then close the signed AP expression; for i>=1 this is the unresolved aggregate producer for each marked descendant level. The latter is NOT an application of the root-only theorem. Each negative complement, corner, long and signed tail must preserve its exact coefficient and sum over the actual marked family. A shared F041/F043 provider must cover those actual families, with F023/F037 same-rho density. No assumption of nonnegative R or of pointwise AP/defect. The error e_i may be taken arbitrarily small only once that producer is proved. No new standalone uniform arbitrary-packet theorem is required.
(D) Leaf seed C_4 <= (1-J_seed) M_4 + e_4 H_N, J_seed=1/50, required from the actual original seed licence for these F_4 occurrences, not merely numerical seed witness or root licence. Do not assume it until same-Q actual marked analytic count is bound.

All M_i>=0, H_N>=0 eventually. Relative errors u_i,v_i may be absorbed at their own level; no upper bound on M_i/H_N is needed for this algebra. Absolute e_i must already be on the common H_N scale from the actual producer, not e_i per occurrence.

## 4. Exact backward induction; no positive mass division

Set D_i=M_i-C_i, j_4=J_seed. Combining (A) and (C) gives
D_i >= (A-(u_i+v_i)/5) M_i + D_{i+1}/5 - e_i H_N/5.
Choose j_i=A-(u_i+v_i)/5+(13/100)j_{i+1}. If j_{i+1}>=0, (B) gives
D_i >= j_i M_i - E_i H_N,
where E_4=e_4 and E_i=(e_i+E_{i+1})/5.
This uses only multiplication of (B) by nonnegative j_{i+1}/5, then linear arithmetic. Includes empty families and M_i=0; no normalization by M_i.
Unroll absolute error:
E_0=e_0/5+e_1/25+e_2/125+e_3/625+e_4/625.
With all e_i<=epsilon, E_0<=157/625 epsilon<epsilon. Relative loss can be made arbitrary; for example choose (u_i+v_i)/5<=1/1000000 for each i, then the loss versus zero-error J4 is <=(1+13/100+(13/100)^2+(13/100)^3)/1000000. All j_i positive by A>1/1000000 and positive leaf.
Exact rational no-error forward values:
J0=1/50; J1=22849/1000000; J2=2321937/100000000; J3=232675181/10000000000; J4=23273777353/1000000000000.
J4-2327/100000=3777353/1000000000000>0.
Loss example 1149097/1000000000000 <3777353/1000000000000, so directed threshold survives. No new numerical certificate or interval table. Arithmetic gives a conditional actual short-cell upper count, NOT entire H248.

## 5. Atomic execution contracts and remaining stop

D06 define labelled F_i, T, mass and count sums; expand one dependent sum by distributivity; prove TC identity by seedFeedbackSeedCount unfolding; preserve occurrence multiplicity.
D07 apply root and descendant eventual comparisons; intersect four thresholds with fixed floors; prove (A),(B). Source reuse/design only.
D08 bind root signed six-term budget and descendant R_i producer (C); exact marked families, actual same coefficients; OPEN shared analytic inputs and descendant generalization.
D09 bind original actual leaf seed licence (D); OPEN.
D10 prove backward scalar lemma by adding (A),(C), substituting C_{i+1}=M_{i+1}-D_{i+1}, dividing by positive 5; apply nonnegative mass bound, unfold j and E. Complete mathematical inference design.
D11 four explicit rational evaluations, margin and error coefficient; exact rational arithmetic complete design.
D12 export short actual count upper on root, then use only original H248 branch transition whose hypotheses match; do not claim J4 alone is H248. Remaining H248 interval transitions and original certificates must be bound separately.
D13 feed actual whole H248 to V53 CT04–CT07 when all suppliers close; OPEN.

State DESIGN_OPEN. Local depth-four consumer algebra explicit. Source-only declarations not accepted. Root-to-descendant analytic R producer, actual leaf licence, all other H248 states, F023/F037/F041/F043, and original witness checker remain OPEN. construction_ready=false; kernel_accepted=false. No enlarged research target, no change to original terminal, no numerical replay.
