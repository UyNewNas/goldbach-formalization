# R280 — reverse cubic crossing yields genuine power coverage and exact quotient mass normalization

Baseline R279 997e48d06f323f9af699e33777f152da14e5a09e; branch compared identical. Design only. Read ActualExtendedThirdIdealCap 52958aa3d12026a589ec0a2f55dad9d8f4752a9b, R264 90306206e3b9a0b265858bc017fd39b84784039d, Part3Gamma0FiniteCarrierExactMeasure cfa516a5055e3c2a54a0e214c83da81aac303650, Part3Gamma0QuotientCellPushforward b4dd9676b09aaf4b9d7b68bf20a6f05014ba036f, and R274–279. Reuse actual third frozen policy and thirdPrefixTheta=299/500, thirdPrefixRho=19/96 verified R274/275. Preserve frozen 1106, literal rho/keep/tag, raw hTail, four gates/eight ClassicalInputs. No new external analytic input, production edit, compilation or acceptance.

## A01 Exact actual quotient mass and normalization audit

Part3Gamma0QuotientCellPushforward defines carrierPushforward as pushforward of canonical hyperbolic volume restricted to actual gamma0Carrier, and cellPushforward_univ gives its exact mass. Part3Gamma0FiniteCarrierExactMeasure.gamma0Carrier_measure_eq_index proves actual carrier volume equals Gamma0 index times volume modularFD; file header source-only/uncompiled, no independent acceptance claim. Ordinary modular domain is |x|<=1/2 and y>=sqrt(1-x²), null boundary already in source. Canonical hyperbolic density dxdy/y² gives integral over y =1/sqrt(1-x²), and integral from -1/2 to 1/2 = arcsin(1/2)-arcsin(-1/2)=pi/3. Thus actual total mass V_z=(pi/3)*index(Gamma0 z), finite positive. Exact Lean adapter still needs imports and chart integral binding, no claim compiled.

If a registered classical source explicitly uses probability measure mu_prob=mu_actual/V_z, then a probability-normalized orthonormal representative U_prob becomes actual-normalized U=U_prob/sqrt(V_z), since actual inner product is V_z times probability inner product. Same actual Fourier row scales by 1/sqrt(V_z) using R279 radial anchor; products/packet energy scale by 1/V_z. Conversely if already classical hyperbolic area norm, no factor is inserted. Cannot infer equality of measures merely from equal total mass: source must actually use same area measure on a fundamental domain (or demonstrate equivalence by existing quotient pushforward and conull section). Do not assume all spectral references probability-normalize, or change canonical trace constants or continuous/holomorphic normalization silently. For probability-normalized Maass family, completeness unchanged under scalar rescaling, but trace/sieve/continuous pieces must each be verified with the correct convention. This audit supplies a concrete normalization gate, not a spectral completeness or non-diagonal estimate. All eight canonical source proof items still open.

## B01 Reverse canonical cut on literal high compact retained history

Scope as R278: selected dense high one-free e=1, n~X, const N^.49<=X<=C sqrt N, q~Q, const N^.52<=Q<=C N^.6, K~N/Q, all original q,t/owner/Brun tags retained. Restrict to verified literal compact third-ancestor frozen upper policy (not arbitrary Full87 tagged coefficients), with fixed original epsilon>0, s<N^epsilon<=N^(1/384), rough primes p1>...>pk in original universe p_i<=N^(19/96), actual fixed owned third cell with level R<=N^(299/500) and all odd cubic tests at ranks >=3 valid. Tail third-coordinate branch is subhalf already R274; no inactive/fallback scope asserted. Literal history q=s*prod p_i; fixed epsilon gives bounded k, actual fixed/subpower labels needed for R278 restoration.

Set eta=1/5000=.0002 and T=(Q/X)N^eta (constants allowed). Start at s and multiply rough primes from smallest end (reverse processing order). Choose unique first crossing A=s*prod_(i=j..k) p_i>=T. Let A0=A/p_j<T, B=prod_(i<j) p_i=q/A. Since s<T for large N and q>T, exists. B<=C X N^-eta. Also A<=T*N^(19/96), so at R277 H_c=ceil(c N^.14), M=n c0,
 4 H_c S/M <= N^(.14+.11+eta+19/96-.49+o(1))=N^(-.0418833+o(1))
for dyadic scale S~A, actual c=d c0,d=N^o. Thus rational collision condition survives. j>=3: if j<=2, A0 contains all but at most two largest rough primes, so A0>=q/N^(2*19/96)>>T since X>=const N^.49 and 2*19/96+eta<.49. Contradiction. Prefix B nonempty, suffix A nonempty. No occupancy assumption.

## B02 Use actual odd cubic tests to control overshoot, not generic prime cap

If j odd (>=3), actual frozen test at rank j is
 (prod_(i<=j)p_i)*p_j² < R.
Since prod_(i<=j)p_i=q/A0 (A0 includes s), get p_j² < R A0/q. Hence
 A=A0 p_j < A0^(3/2) sqrt(R/q) <= T^(3/2) sqrt(R/q).
If j even (>=4), actual frozen test at rank j-1 is
 (prod_(i<j)p_i)*p_(j-1)²<R.
Since prod_(i<j)p_i=q/(A0*p_j) and p_(j-1)>p_j, get p_j < R A0/q. Thus
 A < A0² R/q <= T² R/q.
Both bounds on literal arithmetic history; no replacement of actual policy by ideal cap, use only verified actual R<=N^.598. Odd/even refers to selected prime rank j in original decreasing processing order, not reverse rank. Strict inequalities preserved; dyadic scale S may be up to a constant times A, harmless fixed power slack.

## B03 Exact reverse-cut coefficient separation

R274/275 dominance construction applies with roles swapped. Prefix P now product B, last prime p_(j-1), suffix A=s*rough suffix. Fix j,k, actual third owned cell, actual parameters, small Rosser sign chosen by fixed total rough parity. Unique small/rough factorization keeps prefix and suffix record products injective; coefficient on suffix includes actual small weight, other side bounded one. Both sides enforce original prime ranges, squarefree and unit masks; global strict ordering enforced by last prefix prime > first suffix prime. Canonical reverse crossing A>=T, A/p_j<T is suffix-only, unlike forward cut. Third-cell coordinate conditions split by positions; if prefix has only two primes (j=3), add p1³<R (prefix-only) at new frozen level and retain original initial first-stop test. Otherwise prefix already valid through its rank at R. Suffix signature M_suf=max(rough suffix product, active odd cubic cumulative products) as R274; global continuation equivalent to B*M_suf<R and order, final total cutoff included. Physical q interval gives A B range, actual S_I from long owner node union of <=2 intervals. Each suffix record queries three prefix coordinates (B,last prime,B) with level/product/order intervals; use R274 rank-tree decomposition, or merge duplicate B coordinate. Each side membership <=O(log³N). Swapping which side owns small factor changes no collision proof because R278 only needs actual signed separated A~S and B~L_B, and two-sided membership bound. Do not omit any extra Full87 keep/tag; if arbitrary masks cannot be expressed by verified separable predicates this result is not licensed. R278 has N^o restoration only for fixed or verified subpower group counts (including actual cell mesh), not arbitrary labels.

## B04 R278 power bound pays all odd crossings, even crossings below .575

Use R278 actual mixed-modulus bound on selected factor-scale groups:
 |E_c| <=N^o [sqrt(N X L_B/d)+ X^(5/4) sqrt(Q S)].
First term <=N^(1-eta/2+o) from L_B~B<=C X N^-eta, d>=1. For odd j, S<=C T^(3/2) sqrt(N^.598/Q); substitute T=(Q/X)N^eta:
 second term <=N^o X^(1/2) Q N^(.1495+.75eta)
 <=N^(.9995+.75eta+o)=N^(.99965+o).
For even j, S<=C T² N^.598/Q; second term <=N^o X^(1/4) Q N^(.299+eta). If Q<=C N^.575 this is <=N^(.9992+o), since .125+.575+.299+.0002=.9992. So both terms in these sectors <=N^(.9999+o), strict fixed saving 1/10000. Restore full literal c family and fixed/subpower group counts, long nodes etc by N^o; for sufficiently large N, arbitrary fixed log precision. No need apply R279 frequency tail estimate or harmonic c envelope to this whole selected physical factor-scale sector; do not multiply independent gains. Original R271–277 gap, smoothing and high-frequency payments charged once in same scope. If selecting by actual j parity, do so on q-only support before gap or exact rectangle split; positive gap envelope still valid. All Q in stipulated high range paid for odd crossing; all crossings paid when Q<=C N^.575. Remaining even j with Q>N^.575, any additional masks, other policies/quotients/scales remain open; R278 may still pay some of those actual scale groups and R279 their frequency tails. No assertion remaining even sector empty or all actual labels bound; no occupied census performed. This is a new deterministic coverage result (not merely a hypothetical good factor interval), within verified compact-history coefficient scope, not entire F043.

## Terminal

F041 exact mass/normalization gate source-located and mathematically evaluated; same-family classical suppliers and Lean bindings remain open. F043 reverse canonical crossing uses original cubic constraints, gives strict power payment for all odd crossings and all crossings at Q<=N^.575 on stated verified literal scope. Remaining even high crossings and full actual tag binding, other carriers, exhaustive hTail and log-17 open. Full87 last 27408/32768 not re-censused; construction_ready=false. No production Lean edit, compilation, kernel replay, acceptance, new external axiom or A/C/G19 changes.
