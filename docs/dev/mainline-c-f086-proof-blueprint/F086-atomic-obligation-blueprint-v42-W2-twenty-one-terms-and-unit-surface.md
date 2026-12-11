# F086 V42 — W2 twenty-one-term combinatorics, directed switched masses and unit surfaces

Baseline V41 57136e9f9d67dc1b2981c9162b3f43420ff1264b. DESIGN ONLY. E=false, ALL16 ordinary root, H248, n48, K0/B48, original K*=6.761767, Kseed=6.81, 70/36 actions unchanged. No Lean edits, numerical replay or new axiom. Source: frozen sieve-appendix.tex lines 638–873, argument.tex positive-product proposition (paper ref b09e5791235ea2249ebc100db9d728251b276efa); V39 uniform rough estimate, V41 marked normalization. Goal: explicit directed mathematical suppliers for the W2/Seed switched base and signs, not merely a restatement of the action map. Actual signed ordinary and positive-product distribution licences remain shared obligations.

## 1. Exact combinatorial supplier on the original marked family

Fix parent B, R=N^L, same total Q, positive outer weight sigma(B). Use a0=1/s0<a1=1/phi1<a2=1/phi2<a3=1/phi3<b=1/s, half-open prime bands [R^a0,R^a1), ..., [R^a3,R^b). Let A,B',C,D be band counts on a squarefree R^a0-rough residual n. For residual not R^a0-rough all 21 terms vanish: every selected prime is >=R^a0 and the cutoff in every term is >=R^a0. The original target 5 Phi_s also vanishes. For n=1 the band counts all vanish and Gamma1=5. For R^a0-rough residual, Phi_s is the indicator A+B'+C+D=0, including n=1.

General ordered-prefix lemma: for distinct selected primes q1<...<qr and a squarefree n, Q_(q1...qr)(q_(r-1);n)=1 iff q1,...,q_(r-1) are the r-1 smallest prime factors of n and qr is another larger factor. Forward: any unselected prime below q_(r-1) contradicts roughness, and q_(r-1) is already selected, so exactly the preceding r-2 factors must occur below it. Reverse: after removing these factors all remaining primes exceed q_(r-1), regardless of choice of qr. The same statement for pair cutoff q1. For constant cutoff R^a0 all selected slots simply choose arbitrary distinct factors in their bands. This is the entire proof of the band-count dictionary; no factorial overcount.

Write t_+=max(t,0) and binom(t,2)=t(t-1)/2 for nonnegative integer t. From the constant cutoff rule:
 Gamma1=4+1_(A=0), (Gamma2,Gamma3,Gamma4)=(A+B'+C+D,A+B',A+B'+C);
 Gamma5=binom(A+B',2), Gamma6=A*C.
From the ordered-prefix rule:
 Gamma7=(A-1)_+, Gamma8=1_(A>=1)*B',
 Gamma9=1_(A=0)*(B'+C-2)_+,
 Gamma10=1_(A=0,B'>=2)*(C+D),
 Gamma11=1_(A=0,B'=1)*(C-1)_+,
 Gamma12=1_(A>=2)*D,
 Gamma13=1_(A=1,B'>=1)*(C+D),
 Gamma14=1_(A=1,B'=0)*(C+D-1)_+,
 Gamma15=1_(A=0,B'=1,C>=1)*D,
 Gamma16=1_(A=B'=0)*(C-3)_+,
 Gamma17=1_(A=B'=0,C>=3)*D,
 Gamma18=1_(A=B'=0,C=2)*(D-1)_+,
 Gamma19=1_(A=0,B'=1,C=0)*(D-2)_+,
 Gamma20=1_(A=B'=0,C=1)*(D-3)_+,
 Gamma21=1_(A=B'=C=0)*(D-5)_+.
For each ordered-block domain in frozen sv:switch-domains, the prefix lemma tests the band of the first r-1 factors, then counts the eligible last factors left in the permitted final band(s). For Gamma9, the first two factors are in B' or C, so the remainder count is B'+C-2; Gamma19 forces one B', followed by two D in the first three positions, so D-2. Gamma21 forces first five in D then D-5. This rule covers all 13 switched entries, including equality of band endpoints via half-open ownership.

Let E=Gamma1-Gamma2-Gamma3-Gamma4+sum_5^21 Gamma_i. The first-four contribution is 4+1_(A=0)-3(A+B')-2C-D. For A>=2, contributions 7,8,12 give (A-1)+B'+D; adding 5,6 leaves (A+B'-2)(A+B'-3)/2+(A-2)C, nonnegative since A+B'>=2. For A=1,B'>=1, add 5,6,8,13 to first-four: binom(1+B',2)-2B'+1=(B'-1)(B'-2)/2. For A=1,B'=0 add 6 and 14: 1-C-D+(C+D-1)_+=(1-C-D)_+.
For A=0,B'>=2 add 5,9,10: binom(B',2)-2B'+3=(B'-2)(B'-3)/2.
For A=0,B'=1,C>=1 add 9,11,15: 2-2C-D+(C-1)+(C-1)+D=0. For A=0,B'=1,C=0 add 19: 2-D+(D-2)_+=(2-D)_+.
For A=B'=0,C>=3 add 9,16,17: 5-2C-D+(C-2)+(C-3)+D=0. If C=2 add 18 to get 1-D+(D-1)_+; if C=1 add 20 to get 3-D+(D-3)_+; if C=0 add 21 to get 5-D+(D-5)_+. All cases nonnegative and E=5 iff all zero is sufficient (not assert iff; E can equal 5 elsewhere). Thus 5 Phi_s<=E pointwise. Sum over actual nonnegative parent occurrence weights.

To pass from squarefree/no-collision count to original marked count, any relevant repeated prime is >=N^c with c fixed positive, because all old/new marked primes and the rough cutoffs are fixed positive. Count integers m<=N divisible by p^2 for p>=N^c: <=N sum_(j>=N^c) j^-2=O(N^(1-c)); fixed-rank labelled multiplicity at most a fixed divisor power N^o(1), uniformly bounded weights. Hence absolute O(N^(1-c+o(1)))=o(H_N). Do not assert small-square payments for arbitrary nonrough residuals; terms vanish there unless the offending factor is removed by the prefix, in which case that selected prime is itself large. For positive mass fixed parent use V41 Theta/H_N>0 to obtain o(Theta_Q), zero mass uses absolute error.

## 2. Ordinary child geometry and coefficient signs

Use frozen sv:two-step-gates, literal total Q and inherited stable ceiling. Same-prefix Gamma1 compares s0,phi1>s, thus physical cutoff decreases. Negative singleton domains (a0,c), c=b,a2,a3: 2u<1 because b<1/2; argument s0(1-u)>2 by s0(1-b)>2 and <=s0-1<=4. Its physical cutoff R^a0 lies below appended q. V41 singleton weight applies. Ordinary lower bound A_-+h_m is inserted with MINUS sign, so both baseline and nonnegative defect decrease upper bound for E.

Positive good pairs D5+,D6,D7,D8: 2v<1, v+2u<1 imply full square of each appended prime at same total Q; selected-complement equals full after old last selected mark. Residual 1-u-v>u>=a0. For fixed cutoff a0, rho=s0(1-u-v) in (1,s0-2]<=3; for cutoff q1, rho=(1-u-v)/u in (1,s0-2]<=3. Therefore A_+(rho)=1 on all good pairs; use upper defect from previous generation, and no defect outside its actual licence. For rho<2 ordinary count can compare to smaller cutoff at argument 2; this does not transport a defect unless its state and comparison are actually licensed (BT09). The parent/child cutoff below the stable ceiling is automatic only where parent s admitted; old actual selected/W capacities still must be supplied. D5- has no ordinary pair claim. The exact decomposition D5=D5+ disjoint union D5- is retained.

## 3. Uniform nonunit rough mass, including threshold at argument 1

Let old parent exponent S_B=log_N B, L=lambda-S_B>=ell>0, alpha=(1-S_B)/L>=2 (<=1/ell). For each switched domain D_i, r prescribed new primes q_j=N^(L u_j), u_j in [a0,b], w=u_(r-1), U=sum u_j. For fixed B and tuple, X=N/(B prod q_j), y=N^(L w), t=log X/log y=(alpha-U)/w. Nonunit rough count is Phi(X,y)-1 when X>=1; it vanishes for t<1 (if y prime, at t=1 a prime may occur; handle boundary). For t>=1+eta, uniform V39 rough formula gives
 #nonunit <= N/(B prod q_j L log N) * [omega(t)/w+o(1)]
uniform in B, since t<=1/(ell a0), y>=N^(ell a0). If 1<=t<=1+eta with eta<1, nonunit count <=pi(X) (endpoint t<2), <=(1+o(1))*X/log X <=C X/(L w log N), uniform as X>=y. The strip condition 0<=alpha-U-w<=eta*w restricts u_r (not w) to an interval of length <=eta b for each other coordinate; all reciprocal-prime measures on u domains converge uniformly by V41, hence normalized contribution O(eta)+o(1), uniformly in B. This also pays exact threshold equality. Away from strip, directed integral convergence uses fixed finite mesh in u plus uniform continuity of omega on compact positive t, and strip around moving affine boundary alpha-U-w=0; the same reciprocal interval bound is uniform even as alpha depends on B. Thus for each B, nonunit contribution is at most
 N/(B L log N) * [ integral_(D_i intersect U<=alpha-w) omega((alpha-U)/w)/(w prod u_j) du + o(1)]
in the uniform directed limiting sense (eta->0 after N). Do not drop the moving boundary without proof, nor claim uniform rough asymptotic at t=1. For D5- use same argument with w=a0 and r=2: t>=s0(2-2a2)>2, omega<=c_omega and 1/w=s0; unit residual negligible since U<2a2<1<alpha.

For i=9..15, the lower bounds m_i in frozen sv:switch-mass-bounds follow by writing t=(alpha-w-other sum)/w >= (2-other sum)/w_max-1; numerator positive since two other slots each <1/2. Use the other-slot upper bounds from the bands:
 i9 w_max=a3, other sum<=2a3;
 i10 w_max=a2, other sum<=a2+b;
 i11 w_max=a3, other sum<=a2+a3;
 i12 w_max=a1, other sum<=a1+b;
 i13 w_max=a2, other sum<=a1+b;
 i14 w_max=b, other sum<=a1+b;
 i15 w_max=a3, other sum<=a2+b.
Substitute a_j=1/phi_j,b=1/s, yielding all seven listed m_i. By the original omega envelope, omega(t)<=C_i=max(c_omega,1/max(1,m_i)) on t>=1; remove domain U<=alpha-w in upper integral only because the majorant is nonnegative.

Define J(l,h)=log(h/l). Exact elementary integration primitives on positive l<h:
 P(l,h)=int_l^h log(v/l) dv/v^2 = 1/l-(1+J)/h;
 R(l,h)=int_l^h log(h/v) dv/v^2 = (J-1)/l+1/h;
 T(l,h)=int_l^h log(v/l)log(h/v) dv/v^2 = (1/l+1/h)J-2(1/l-1/h).
P and R by integration by parts; T by integrating product once then using P,R (derivative of product=(log(h/v)-log(v/l))/v). Ordered k-block with measure prod du/u has mass J^k/k!, since permutation chambers are disjoint except zero-measure diagonals. Then:
  M9<=C9*T(a1,a3);
  M10<=C10*P(a1,a2)*J(a2,b);
  M11<=C11*J(a1,a2)*R(a2,a3);
  M12<=C12*P(a0,a1)*J(a3,b);
  M13<=C13*J(a0,a1)*(1/a1-1/a2)*J(a2,b);
  M14<=C14*J(a0,a1)*R(a2,b);
  M15<=C15*J(a1,a2)*(1/a2-1/a3)*J(a3,b).
For i16..21, use omega<=1 and w>=a2 for 16,17, w>=a3 for 18..21. Product ordered-block log masses give EXACTLY the nonunit portions of all six frozen upper endpoints. These are directed mathematical inequalities, not a claim to have checked numeric action weight certificates.

## 4. Unit quotient: rigorous upper bound without an unproved surface asymptotic

For i<=19, U<=4b<2<=alpha, so prod q_j <=N^(1-S_B-L(2-4b)), fixed positive gap for each fixed action. Fixed-rank prime tuple count <= N/B * N^(-ell(2-4b)+o(1)), hence unit mass negligible uniformly (relative to N/(B L log N)). Unit cannot be declared absent pointwise. For i20 and i21, product may approach N/B and power-saving does not follow. We need only the directed upper bounds, not a full equality with a surface integral.

i20: q1 in [N^(La2),N^(La3)), q2<...<q5 in [N^(La3),N^(Lb)). Fix q2..q5, let P=prod_(2..5) q_j and T=N/(BP). If T below N^(La2), zero q1. Otherwise all eligible q1 <=T and log T>=L a2 log N. Uniform PNT upper pi(T)<=(1+o(1))*T/log T gives at most (1+o(1))*N/(B P L a2 log N). Discard q1 upper band and ordering constraints for this upper bound only. Sum over the four ordered remaining primes with reciprocal measure. The ordered distinct sum <=(sum 1/q)^4/4! exactly by symmetry (diagonal terms only increase upper bound); uniform interval convergence yields unit normalized upper <=phi2*J(a3,b)^4/24.

i21: fix first five ordered q1..q5 in [N^(La3),N^(Lb)); sum q6<=T=N/(B prod first five), discarding q6 lower ordering/upper band for upper bound, but if any eligible q6 then T>=N^(La3). PNT gives <=(1+o(1))*N/(B prod first five L a3 log N). Ordered reciprocal sum yields unit normalized upper <=phi3*J(a3,b)^5/120. These are precisely the second summands of frozen Mhat20 and Mhat21. No arithmetic product=N assumption, no differentiation of a singular surface, no uniform equality claim at degenerate surface. The pivot bound directly counts actual unit residuals with product<=N/B, even at cap walls. If one wants the original exact surface interpretation it is an optional stronger asymptotic, not a prerequisite for these original directed upper endpoints.

## 5. Transfer to true parent normalization, no extra factor

For each fixed positive family, sum the bounds of sections 3–4 with sigma(B)>=0:
 X_i <= (N/log N)*sum_B sigma(B)/(B L) * [Mhat_i+o(1)].
By V41, Theta_Q/H_N=(4+o(1))*sum_B sigma(B)/(B L), using C_BN/C_N=1+o(1), phi(B)/B=1+o(1) uniformly. Positive-product proposition applies to actual fixed labelled family (not a separately evaluated arithmetic count at every B): residual nonunit factors q>=N^(ell a0), rank <=floor(1/(ell a0)) fixed, product<=N, order/roughness restrictions in original admitted geometry; residual repeats retained as ordered prime factors or paid absolutely if original squarefree count. Unit branch is a separate positive labelled family, no residual factors. The original rho_N^up is used, not marked ordinary sigma. Actual recursive positive source admission (not V40 root-only Medium shortcut), shared F041/F043 and F023/F037 remain necessary. At each fixed precision apply positive transfer with K<=K* (actions) or K<=Kseed (seed). Then Gamma_i <= (K/4*Mhat_i+o(1))*Theta_Q on positive mass families; for zero mass use absolute o(H_N). D5- similarly K*c_omega*s0/4 * double reciprocal integral. No extra L or factor 4, no double charge of unit surfaces or D5-.

## 6. Sign assembly and causal seed supplier

From section 1, insert Gamma1 upper with defects -(4H_m(s0)+H_m(phi1)), three lower terms with minus sign and -integrals h_m, four good pairs upper with minus H_m integrals. D5- and all i9..21 positive costs remain in J2^0 only. All weights positive, divide by 5. This gives original W2 action J2^0+P2[H_m,h_m] with exact signs. Use V41 target transfer, prior generation only. Seed uses same W2 proof with Kseed and original rational base/feedback endpoints; seed numeric certificates remain to be matched to actual source, not recomputed or asserted verified. Seed lower child comparison has L'v/S? literal notation: appended exponent L/(v+1), residual L'=Lv/(v+1), seed comparison L'/S<=L/(v+1) whenever v<=S, hence below inherited ceiling. At w>=2, subtract upper defect in lower Buchstab identity to obtain h_J(w)=J log(S/(w-1)) on [2,1+S]. Four scalar steps precede array generation zero; no read of current generation.

## 7. Atomic ledger and boundaries

W201 parent roughness and half-open bands -> vanishing outside support, target indicator.
W202 ordered prefix lemma -> exact 21-term band-count dictionary.
W203 split A,B',C,D cases -> pointwise signed inequality.
W204 fixed positive cutoff + divisor bound -> absolute square/prefix-collision error.
W205 frozen two-step gates -> singleton squares/arguments and signed lower insertion.
W206 frozen pair gates -> four good-pair child squares/arguments and A_+=1.
W207 D5 split + omega bound -> directed D5- positive cost (mass).
W208 compact uniform rough formula + threshold strip -> directed nonunit integral uniformly in B.
W209 seven slot maxima -> all m_i inequalities.
W210 elementary P,R,T primitives + ordered log-block factorial -> Mhat9..19 and nonunit Mhat20..21.
W211 U<=4b<2 -> unit payment i<=19.
W212 pivot q1 PNT -> unit upper Mhat20.
W213 pivot q6 PNT -> unit upper Mhat21.
W214 V41 normalization + positive-product supplier -> K/4 mass transfer. CONDITIONAL: shared analytic licences and recursive switched family admission.
W215 W201..214 + actual ordinary lower/upper suppliers -> signed W2 feedback. CONDITIONAL: actual coefficients, square/ceiling gates, source/density.
W216 seed analytic and numeric endpoints + causal induction -> J4. OPEN source/certificate binding.
W217 original 70/36 action weights and BT09..13 -> H248. OPEN source/certificate binding.
W218 n48 branch semantics + H248 + V40 root switched bound -> F086. OPEN.

W201..213 explicit derivations with identified manuscript classical inputs (no new theorem assumed); W214..215 conditional only, W216..218 open. In particular V42 avoids requiring exact unit surface asymptotic to establish the frozen directed endpoints. Remaining: actual recursive positive PP and ordinary signed rho, shared F041/F043 and F023/F037, W1 source and numeric correspondence, all action/seed certificate correspondence and root n48 binding. F086 DESIGN_OPEN / construction LOCKED. No Lean verification, no full proof claim.
