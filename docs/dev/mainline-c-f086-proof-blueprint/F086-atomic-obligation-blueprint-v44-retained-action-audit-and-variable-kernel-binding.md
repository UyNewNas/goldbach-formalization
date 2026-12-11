# F086 V44 — retained original action audit and variable-kernel binding

Baseline V43 5d29a8bd979fa7a38f0305716d379f554ed1b43b. DESIGN ONLY. E=false, ALL16, original H248/n48/K0/B48 and all original action constants retained. No Lean modifications/builds, numerical bulk replay, new axioms, or changed manuscript. This round resolves the omitted historical variable-kernel interface in V43, reuses actual retained audit evidence, and specifies exact per-action proof design. The original finite-construction-data.json and certificate-map.json bytes were not retrieved in this turn; do not claim a new original-data replay or Lean acceptance.

## 1. Retained frozen audit, exact pins and boundary

Source manuscript repository UyNewNas/chen-imbalanced-semiprimes, audit/20261130 head 0b77063575b7e8fad97659906952e25ba5420c33; the audit itself uses the frozen 1106 source 3ffa2d159c9974e2ca6d5f930c0f2c16baa0135e. Read actual files:
- audit/20261130/05-actual-certificate-round7.md: 47 original finite-data members checked against internal MANIFEST, 106 actual targets and 36 gates, independent 248/312/430 recurrence, official finite-data checks. No whole ZIP SHA comparison.
- audit/20261130/08-seed-actions-round10.md: independent actual seed, 70 W1 bases, 1858 W1 feedback weights, 216 W2 base components, 468 closed-form masses, 9902 W2 feedback weights, all 200 Buchstab log weights; final W2 base initially conditional on variable gain.
- audit/20261130/09-variable-kernel-round11.md: regenerated actual 24-bin variable-kernel gains, literal ledger and independent per-box lower bounds; closes the retained variable-gain numerical condition. Original historical NPZ absent, not original NPZ byte acceptance.
- audit/20261130/round10_actions.py blob fcdd703e3088a68df38676ee3a3a1c5c77f81020; round11_variable_kernel.py blob ff46fc8ef37699a4385a0b1a1c242d46345e2ea9; replay_round7.py blob 59bb19ecd8846301694b8f7a46b4ed44e89ab1ae.
- audit/20261130/round11_results.json blob 02ea15b5628e98bf2349928dc41681c22c87d912. Read full JSON this turn.
Historical original source directory /workspace/audit-1106-20261130/range-files/numerical-supplement. Original finite-data/finite-construction-data.json historical SHA256 45491a8bec6323dca8c6155c67debe0d436e677338a05dfa096bb8a86ee706dd; certificate-map.json 6597c9b48209d88e8d55c36924b1c1ede5e5604ad1b1ca898400c62157fc937f. These are recorded historical hashes, not freshly checked on unavailable bytes. Workspace Compile returned 429; Slava read-only search task c9ad7e806440455fa7940f9637e5a7b8 queued, no results at time of writing; local environment DNS could not resolve Zenodo. No reason to redo the historical multi-million box replay simply to obtain design.

## 2. Current-turn exact stored-result audit (actual computation)

Parse the entire retained round11_results.json and use exact rational comparison with BigInt, not float. For all 36 parameter tuples verify every frozen sv:two-step-gates inequality, every positive margin, each term's independent_Q80>=literal_Q80, action count sums and exact gain relation. 396 term records (11 terms Gamma9..19 for each of 36), visited=6780312, literal accepted=6648710, independent_positive=6649355. For every action verify
 literal_seed_gain=(67619/10000)/20 * (sum literal_Q80)/2^80,
 independent_seed_gain=(67619/10000)/20 * (sum independent_Q80)/2^80.
All comparisons pass, no mismatch. Minimum recorded gain margin occurs at action 35, exactly 1344313/241785163922925834941235200000>0, equal to global stored minimum. This verifies retained report internal arithmetic and all 36 actual W2 gate tuples now, not individual original 6.6M boxes or original finite-data fields in current turn. Historical original endpoint comparisons are established by the pinned audit and programs, not claimed as new runs. All 70 W1 target range and feedback checks remain HISTORICAL-REPLAY-PASS rather than fresh raw-data verification.

## 3. Important simplification from ACTUAL action parameters

Historical round7 reads all 106 original actions and finds W1 target s in [12/5,3], W2 in [101/50,14/5]. Every target right endpoint <=s. Thus A_+(s)=1 for all action target arguments and all smaller arguments >=1. On SAME parent Q and marks, smaller argument increases physical sifting cutoff, so Phi_t<=Phi_s for t<=s. The action comparison cutoff at s is no larger than the admitted physical cutoff at t, preserving stable ceiling and inherited branch. Therefore the same defect transports by monotonicity ALONE for the actual action set. The more general V41 BT09 baseline subtraction is sound conditional on ordinary lower child licences but unnecessary for the 106 actual action-target transfers; do not introduce those extra proof dependencies. Seed S=11/5 uses the same rule. Positive Buchstab transitions still genuinely use ordinary baselines at 6 and signed children.

For W1 actual s>=12/5, t0=(2-u1-u2-u3)/u2>=2s-3>=9/5. C_omega=70893/125000 satisfies C_omega*(9/5)>1 exactly, so omega<=C_omega throughout. With a0=1/s0,b=1/s, V42 primitive T gives original exact majorant
 Ibar=C_omega[(s0+s)log(s0/s)-2(s0-s)].
Unit gap alpha-3/s>=3/4. Actual W1 singleton square has uniform reserve 1-2/s>=1/6 (no s=2 strip required for these actions). This replaces V43 generic 3D rectangular checker for the ACTUAL 70 W1 actions by one closed form, and its lower feedback weights are exact one-dimensional log differences.

## 4. Per-action directed integral geometry (actual historical algorithm)

For cell C_j=[l_j,r_j], W1/W2 singleton rho=s0(1-u) gives u in [1-r_j/s0,1-l_j/s0], intersect actual singleton domain. Lower feedback only j>=50; for nonempty interval [l,r], mass = log(r/l)+log((1-l)/(1-r)); W1 includes factor 1/2, W2 prior to /5. No dependence on unknown parent B. Point lookup in actual closed cell sufficient for a lower bound at a knot; the prescribed envelope min is safe, and a separately proved whole-cell bound is also valid at its included endpoint. Do not silently substitute interpolation.

For pair domains D5+/D6, rho=s0(1-u-v) lies in C_j iff
 v>=1-u-r_j/s0 and v<=1-u-l_j/s0.
For D7/D8 rho=(1-u-v)/u (u>0), exact affine walls
 v>=1-(1+r_j)u and v<=1-(1+l_j)u.
Combine original affine gates, split D5 at v+2u=1, NEVER allocate D5- feedback. Sort all rational wall intersections in u; on each resulting open interval active upper and lower affine walls fixed by their relative order (midpoint identifies order ONLY after exact intersections). Integrate v analytically:
 int_{v_lo}^{v_hi} dv/[u v(1-u-v)]
 = log(v_hi*(1-u-v_lo)/(v_lo*(1-u-v_hi)))/(u*(1-u)).
Check v_lo>0, v_hi<1-u at endpoints and directed positive width. Excluding zero-area affine boundaries is valid, structural constant knots handled separately. Use round10_actions.py interval Taylor/160-bit rational algorithm with explicit geometric-series and log tail, or equivalent verified quadrature; historical all 1858+9902 weights checked. Generic Lean certificate proof needs only rational wall coverage and directed integral inequality, not duplicating the historical Python arithmetic. Numerical proof remains dependent on original exact data import.

## 5. Restore actual W2 variable-kernel gain (required for original final bases)

V42 coarse Mhat and V43 generic base alone do NOT imply actual 36 final integer action bases; historical audit shows they consume extra variable-kernel gains. For Gamma9..19 (rank3/4) actual upper domain sum<=4/s<2. Unit branch negligible by fixed gap. Let U=sum u_j,w=u_(r-1). On nonunit t=(alpha-U)/w>=1, alpha>=2, omega envelope yields
 k_alpha(u)<= max(C_omega/w, 1/max(w,2-U)).
Where t<1 actual nonunit density is zero, and same nonnegative majorant remains valid. Do not erase region because t at alpha=2 is <1.

Rank3 original old k=C_i/w. On each original 24-grid strict ordered box B, S_hi=sum hi_j, w<=w_hi; C_B=max(C_omega,w_hi/max(w_hi,2-S_hi))<=C_i. Then new k<=C_B/w; directed reduction
 (C_i-C_B)*(1/w_lo-1/w_hi)*prod_(j!=r-1) log(hi_j/lo_j).
This is a same-domain difference of valid majorants, not subtraction of unrelated actual count bounds.

Rank4 old k=1/w_global_lo. Set A=2-sum_(j!=r-1) hi_j. On B,
 max(w,2-U)>=max(w,A-w).
Exact minimum of max(w,A-w) over [w_lo,w_hi] is
 m_B=w_lo if A<=2*w_lo; A-w_hi if A>=2*w_hi; A/2 otherwise.
Proof: left branch A-w decreases, right branch w increases; minimizer is projection of A/2 onto interval. New k<=E_B=max(C_omega/w_lo,1/m_B)<=old constant. Directed gain (old-E_B)*prod log(hi/lo). Original replay uses weaker decoupled denominator max(w_lo,2-S_hi)<=m_B; preserve original stored floor, do not spend additional improvements. Strict increasing 24-bin indices within each ordered band; across bands original half-open intervals. Each box disjoint except null boundaries; uncovered same-bin order region retains old majorant. Gamma terms distinct occurrences, no double charging within same term; no changes to Gamma5-,20,21 or unit payments. Total gain in defect units is K/20*sum mass reduction (positive-product factor K/4 then divide by 5). Rescale original K0-gain to K_* once by K_*/K0. Coarse switched cost is linear in K and may be transported from original Ksrc in {6.81,6.7619} to K_* using same positive mass; apply only the exact stored directed base computation. No use of K0 as action upper density.

Historical round11 regeneration independently proves mathematical numerical endpoint for all 36 actual gains, with no original NPZ bytes. Current stored-result audit above binds the positive sign and exact K0/20 factor of all action/term sums. For formalization use existing source witnesses plus generic bound proof, not new production proof based solely on historical report.

## 6. Atomic status and remaining work

CA01 locate/read pinned actual historical audit and source programs — DONE.
CA02 full retained 36-action result JSON parse, exact gates — CHECKED CURRENT TURN.
CA03 396 term ledger direction, count sums, K0/20 relation, min margin — CHECKED CURRENT TURN.
CA04 actual target s<=3 simplification — mathematical proof; W1 range supported by historical actual audit.
CA05 actual W1 closed-form majorant and uniform square reserve — mathematical proof.
CA06 singleton cell preimages and exact log weights — mathematical proof.
CA07 pair affine preimages and exact inner primitive — mathematical proof.
CA08 rank3 same-domain majorant reduction — mathematical proof.
CA09 rank4 correlated denominator exact minimum — mathematical proof.
CA10 original 24-grid disjointness and K/20 directed restoration — mathematical proof.
CA11 original numerical seed/106 actions/recurrence evidence — HISTORICAL REPLAY PASS per pinned rounds7/10/11; original JSON raw bytes not currently retrieved.
CA12 actual recursive ordinary marked-family and switched positive coefficients, same-rho density and PP — OPEN (shared F041/F043/F023/F037 and actual coefficient licences, not solved by numerical audit).
CA13 formal source/witness connection to exact original H248 lower entries — OPEN. No new numeric replay necessary if retained inputs bind correctly; no Lean acceptance.
CA14 actual n48 root row method/endpoint/owner semantic connection — OPEN.

F086 DESIGN_OPEN / construction LOCKED. Do not count historical numerical replay as complete mathematical or Lean proof. The next work should address actual recursive marked-family supplier/ceiling closure and original n48 row semantics rather than repeat W1/W2 arithmetic or generic certificate interfaces.