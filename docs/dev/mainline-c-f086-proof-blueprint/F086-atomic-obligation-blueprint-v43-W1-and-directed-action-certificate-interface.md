# F086 V43 — W1 pointwise proof and directed action certificate interface

Baseline V42 5c85f4f07509942e78d0628b1afe5758e054618b. DESIGN ONLY. Preserve original E=false, ALL16, H248, n48, B48, K0=6.7619, K*=6.761767 and Kseed=6.81. No Lean changes/build, no new axiom or numerical bulk replay. Frozen sources: sieve-appendix.tex sv:one-step-operator, sv:one-step-mass, sv:omega-envelope, sv:finite-seed; numerical-appendix.tex num:action-map and table-seed; manuscript ref b09e5791235ea2249ebc100db9d728251b276efa. V41 normalization and interval transport; V42 W2 and unit payments. The actual 106 action data and certificate-map are in the separately distributed 225601793-byte Zenodo archive according to the frozen release README; not inspected in this round. Do not invent action ids or claim numerical acceptance.

## 1. W1 exact pointwise supplier

For an actual marked parent B, R=N^L, 2<=s<s0<=5, let a0=1/s0,b=1/s. For a squarefree R^a0-rough quotient n let k count its prime factors in [R^a0,R^b). On this support Phi_s0=1 and Phi_s=1_(k=0). The singleton term is sum_(R^a0<=q<R^b) Q_q(R^a0;n)=k. The triple term is sum_(R^a0<=q1<q2<q3<R^b) Q_(q1q2q3)(q2;n)=(k-2)_+, because q1,q2 must be the two smallest factors, by V42 ordered-prefix lemma. On the complement of rough support all terms vanish; n=1 is in both Phi terms and no marked child. Thus
 2 Phi_s <= 2 Phi_s0 - Gamma_single + Gamma_triple
pointwise, by 2-k+(k-2)_+=(2-k)_+>=2*1_(k=0).
All occurrences retain the actual nonnegative marked weights. Remove repeated prime/old-mark collisions by the absolute large-square bound V42 W204; all contributing primes are >=N^c for fixed c>0. Gives o(H_N), hence o(Theta_Q) only on fixed positive-mass families.

## 2. W1 ordinary lower child licence and endpoint

Same parent Q, cutoff R^a0; appended q has exponent Lu, L'=L(1-u), alpha'=1+(alpha-1)/(1-u), child argument t=s0(1-u). Full square is 2u<1; for s>2 reserve 1-2/s>0, and cutoff R^a0<=q. Selected-complement square equals full after all selected old slots; old geometry and stable ceiling inherited on actual admitted piece. At s=2 restrict u<=1/2-epsilon, then let epsilon->0. Because Gamma_single has negative sign in upper estimate, the omitted strip can be ignored without claiming an upper estimate for it: use only lower bounds on retained children. Its candidate ordinary contribution lost is O(epsilon) since u>=a0>=1/5, 1-u>=1/2, t in compact [1,4] and A_-,h bounded. In fact if s0<=4 then near u=1/2 argument <=2 and baseline A_-=0; do not assume h positive below 2. For all t<2 use lower bound zero, not the table extension by an upper defect. If t=2, actual endpoint lookup is min over adjoining closed cells and lower array extension is zero below 2. Positive lower candidate can be omitted on any unlicensed piece only if its certified weight is also omitted; original table requires actual coverage or directed equivalent endpoint. V41 exact normalization yields
 liminf Gamma_single/Theta_Q >= integral_a0^b (A_-(s0(1-u))+h_m(s0(1-u)))/(u(1-u)) du.
This is conditional on actual ordinary lower supplier and preceding generation, not a new distribution estimate.

## 3. Triple switched mass (no unit surface)

The three appended primes are ordered, u1<u2<u3 in [a0,b], w=u2,U=u1+u2+u3. Their remaining factors >=N^(Lw), hence rank bounded by floor(1/(ell*a0)) if L>=ell>0. Their unit residual has U<=3/s<=3/2<2<=alpha: fixed positive power saving N^(-ell/2) before normalization by N/(B L log N); exact old weights and fixed divisor multiplicity as V42. For nonunit t=(alpha-U)/u2>=1, equality only on relaxed boundary at s=2,alpha=2,u1=u2=u3=1/2. V42 W208 uniform rough estimate and threshold-strip argument apply with r=3: bound a small argument-1 strip by fixing u1,u2 and varying u3 (uniform reciprocal interval measure); if t<1 nonunit mass zero. Thus actual unsifted normalized mass <= I(s,s0,alpha), and positive product transfer using SAME actual unmarked rho_N^up gives Gamma_triple/Theta_Q <= K*I/4+o(1) (with K denoting actual upper constant; use K_* for action budget). This is conditional on actual recursive positive family admission and F041/F043/F023/F037. The V40 mandatory-Medium shortcut is ROOT only and cannot be used here.

Uniform envelope t0=(2-U)/u2. Since alpha>=2, actual t>=t0; omega(t)<=omega_env(t0), with c_omega=70893/125000 and extension 1 below 1. The integrand is nonnegative. For a rational rectangular subbox [l1,h1]x[l2,h2]x[l3,h3] in the positive full cube, t0=(2-u1-u3)/u2-1 decreases in all coordinates because 2-u1-u3>=1. Therefore t_min=(2-h1-h3)/h2-1 gives a directed constant upper envelope on box. Multiply omega_env(t_min) by exact rectangle integral
 log(h1/l1)*(1/l2-1/h2)*log(h3/l3).
For crossing order faces, use full rectangle as positive outer bound, or clip exactly; disjoint mesh ownership avoids duplicated integrals. Directed upper logs preserve cost direction. This is a sufficient checker construction for the original certified W1 I endpoints; NOT an assertion that this particular coarse partition attains their exact precision. For convergence refine positive compact cube; omega_env continuous at 1 and Lipschitz on positive compact intervals, order boundary has zero volume, denominators bounded away from 0. Thus can make enclosure arbitrarily tight if there is strict numerical slack. If original certificate uses a tighter envelope or a distinct directed partition, bind its original source rather than overwrite its endpoint.

## 4. W1 sign assembly

Use actual ordinary upper count Phi_s0 <= (A_+(s0)-H_m(s0)+o(1))*Theta_Q, the directed singleton lower and switched upper. Divide pointwise inequality by 2:
 Phi_s/Theta_Q <= A_+(s0)-H_m(s0)
 - (1/2) integral (A_-+h_m)/(u(1-u)) du
 + K I/8 + o(1).
Rearrange against A_+(s) to get the original W1 base + positive defect feedback. Use V41 BT09 for action target cutoff transport (not mere monotonicity when A_+ changes). At every fixed precision retain the same rho in pointwise inequality, density and distribution; no signed wall error derived from positive mass. W1 never consumes current generation.

## 5. Exact seed scalar audit (not analytic seed acceptance)

Frozen seed_base endpoint b0=11672890052052913/2^59 and feedback endpoint f0=75057365825327405/2^59. By integer cross multiplication:
 11672890052052913*10^6 >20249*2^59;
 75057365825327405*100>13*2^59.
These two comparisons were actually checked by exact integer arithmetic in this round. Starting J0=1/50, four exact rational applications of J->20249/10^6+13J/100 give J1=22849/10^6, J2=2321937/10^8, J3=232675181/10^10, J4=23273777353/10^12>2327/100000; exact checked. This confirms only scalar arithmetic on the stated endpoints. It does not certify that the endpoints bound the analytic seed base and feedback; those need source rows and V42 actual count suppliers. Seed comparison below appended prime is V42 section 6. Maintain Kseed for seed, K_* for array actions, K0 for original root reference only. K0>K_* so F037 must provide actual K<=K_*, not merely K0, for unchanged action certificate. Original frozen K=6.7617368<K_*<K0<Kseed.

## 6. Directed action certificate contract, per original action

Let Qnum=2^80. For each actual action id read parameter tuple, divisor d, signed base b_int, point pairs (j,multiplicity), lower and upper feedback integer weights, target cells and source enclosure references. Do not infer these values from count of actions.

(A) Parameter gates: W1 2<=s<s0<=5; W2 every literal sv:two-step-gates; retained parent total Q and actual physical cutoff/ceiling. Verify K actual <=K_*. (B) Base: b_int/Qnum <= analytic base computed with K_* (or a conservative directed lower endpoint). For W1 use sign A_+(s) lower, A_+(s0) upper, A_- integral lower, I upper. For W2 use V42 J2^0 signs and unit terms; never replace D5- by ordinary feedback. Do not divide b_int again if already normalized by d. Signed floors must be true mathematical floor. (C) Point coefficients: each point index refers to a cell containing actual argument. At knot use prescribed min of adjacent entries, or prove separately that recorded lookup is safe from both closed-cell bounds. W1 point multiplicity 1; W2 unchanged-prefix total multiplicities 4 and 1 before /5. (D) Feedback mass: partition actual singleton/pair domains into disjoint measurable pieces; for each assigned j, actual argument throughout piece must lie in C_j and be an admitted lower/upper child respectively. At a genuine constant knot use the prescribed min or split as a point lookup. Nonnegative integer weight divided by Qnum must be <= sum of directed LOWER measures of its assigned pieces. Do not double assign overlapping pieces to multiple j. W1 lower weights include 1/2; W2 weights before division by 5. W1 upper pair weights zero unless actual source explicitly has a permitted term in original formula (it has none). W2 lower singleton and upper pair masses use V41 exact measures, only four good pair regions. (E) At every target i, right endpoint <=s_action, and actual whole closed-cell state admitted; BT09 transfers same defect to smaller argument after baseline subtraction. (F) For any nonnegative prior arrays representing true admitted defects, multiply each certified weight by its corresponding prior entry; integer floors preserve lower direction. Divide by positive d and floor. Add signed directed base. Max with previous and other valid candidates (not sum). This yields the exact original num:action-map as a lower defect, conditional on actual source/certificate checks.

Crucial distinction: a finite recurrence checker accepting stored arrays does not validate A–E. Actual source envelope certificate and original action weights must be bound once, then generic proof handles all 248 generations without repeating analytic proof at every cell. Numeric data not inspected this round: release README states separate Zenodo archive, finite-construction-data.json, certificate-map.json and verify-finite-data.py. The action contract is a sufficient proof interface, not a fabricated record of all 106 passing.

## 7. Atomic ledger

W101 ordered band count + V42 prefix lemma -> exact W1 inequality.
W102 large-square divisor estimate -> absolute omitted collision error.
W103 parameter gates -> child length, alpha, square and physical cutoff.
W104 negative sign + endpoint strip -> valid directed singleton lower candidate (conditional ordinary supplier).
W105 alpha>=2 and 3/s<=1.5 -> unit power saving.
W106 V42 threshold-strip uniformity -> triple nonunit mass.
W107 monotone omega envelope and rectangular integration -> directed W1 numerical cost method.
W108 true recursive positive and ordinary suppliers -> W1 actual signed assembly (conditional).
W109 BT09 -> action closed target transport (conditional).
AC01–AC02 seed base and feedback rational comparisons, exact four scalar steps (checked).
AC03 original per-action parameters/base -> directed certificate checks A/B (actual records OPEN).
AC04 actual point and integral weights -> checks C/D (actual records OPEN).
AC05 actual target and inherited geometry -> check E (actual records OPEN).
AC06 floors and prior arrays -> generic F transfer (conditional on AC03–05).
AC07 actual seed/count suppliers + original action correspondence -> H248 arithmetic induction (OPEN).
AC08 actual n48 branches + RA15 + H248 -> F086 (OPEN).

No Lean compilation or proof closure claimed. Shared signed PP and actual rho/density, recursive source admission and actual ordinary gates, action/seed and n48 source binding remain open. F086 DESIGN_OPEN / construction LOCKED.
