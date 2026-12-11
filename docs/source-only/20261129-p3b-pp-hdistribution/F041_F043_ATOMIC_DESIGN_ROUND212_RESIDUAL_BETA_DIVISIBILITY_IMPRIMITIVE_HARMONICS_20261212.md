# R212 — residual beta divisibility and exact imprimitive physical harmonic dispatch

Baseline 33162b6164928c6dc3b95d053619360e5af250df (R211); branch comparison identical. DESIGN ONLY. Preserve frozen 1106, original rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. Read R209–R211, R67 original localized multiplicity, R60/R61 actual one-free return and taggedPhysicalIntegerRho pushforward source. No new external theorem, axiom, Lean edit, compilation or acceptance. No claim that a pushforward identity or |rho|<=1 implies the sparse squared mass in R211. This round gives new exact tuple-subsector and harmonic-subsector payments; neither generic dense complement is proved.

## A01 Residual divisor in the true original beta tuple, including the h variables

Retain the literal original ana:beta-definition:
 z=s1*s2, y=f*(h1*s1-h2*s2)!=0,
 s_i~S positive, f~F signed nonzero with fixed sign, 0<|h_i|<=H, original bounded complex weights, original z and y dyadic support and all existing masks. H<=S on the actual medium geometry. All quantities polynomially bounded in x. Write g=gcd(s1,s2), s1=g*u,s2=g*v,gcd(u,v)=1; k0=h1*u-h2*v!=0, so y=f*g*k0 and z=g²*u*v. Put
 d0=gcd(abs(y),z),
 dres=d0/gcd(d0,abs(f)*g²).
Then dres|u*v and dres|k0. Indeed d0|g²*u*v and d0|abs(f)*g*abs(k0); removing gcd(d0,abs(f)*g²) removes at least the prime valuations removed by either g² or abs(f)*g alone. The claims follow prime by prime, or from the elementary d|AB -> d/gcd(d,A)|B identity and divisibility. Since u,v are coprime, split dres=d1*d2 with d1|u,d2|v, gcd(d1,d2)=1. Reducing k0 modulo d1 and d2 then gives
 d1|h2, d2|h1.
This is an additional exact constraint beyond R211's use of d1|u and d2|v. It includes prime powers, signed f,h_i and nontrivial g. In particular dres may be 1 even when d0 is large; do not identify dres with d0.

Select all original tuples with dres>=T, T>=1, and denote by beta_res(y,z) the original coefficient sum RESTRICTED TO THOSE TUPLES. This is a tuple-level selection, not a condition solely on y,z. Different f,s1,s2 decompositions of one coefficient pair can lie in different sectors. Define beta_other by the exact complementary tuple selection; beta=beta_res+beta_other. Neither part is a new coefficient chosen independently of the literal beta.

## A02 Strict residual divisor energy, no H/S floor

At fixed nonzero y,z, at most tau(z)tau(abs(y)) choices of s1,s2,f occur; by finite Cauchy the absolute square of beta_res is bounded by x^eps times the sum of squared original h-pair counts at each such decomposition. The selection dres depends only on y,z,f,g, so once these are fixed it is independent of the h-pair within the exact k0 equation. For fixed y, f divides y and g divides y/f, so both have selectable divisor counts. The integer d0 divides y and dres is determined by d0,f,g. The coprime split d1,d2 also has at most a selectable divisor count. All these choices concern nonzero polynomial-size integers. Summing later over y does not introduce a count of free z: z is recovered from s1,s2.

At fixed y,f,g,d0,d1,d2, count actual tuples with h1*u-h2*v=k0=y/(f*g), where k0!=0. The choices of h1 divisible by d2 and u divisible by d1 number O(H/d2)*O(S/(g*d1))=O(HS/(g*dres)). No additive unit term: h1 is nonzero, u positive, both have fixed dyadic upper endpoints or centered nonzero ranges. For each such choice the integer h2*v=h1*u-k0 must be nonzero on the actual carrier; the number of signed h2, positive v factorizations is x^eps. The extra conditions d1|h2,d2|v and the true coprimality/support only reduce that count. There is no divisor count of zero. Thus the first tuple count is <=x^eps HS/(g*dres).

For the squared h-pair count at fixed s1,s2,k0, the second h pair differs by (j*v,j*u), j integer, so its number is <=C(1+H*g/S). Include the identical pair j=0. Multiplying gives <=x^eps HS/dres*(1/g+H/S). In the selected sector this is <=x^eps HS/T*(1+H/S). Sum the genuine divisor choices at fixed y (as above), then O(Y) nonzero y in the actual block. This proves
 E_res=sum_(y,z)|beta_res(y,z)|² <= x^eps HS Y (1+H/S)/T.
Under the original H<=S, E_res<=x^eps HSY/T. Unlike R211's d0 gate, there is NO additive H/S floor in the saving factor, because both free h and s indices in the nonzero product count have enforced divisibility. The bound is on the actual selected tuple coefficient, not all coefficients with gcd(y,z)>=T; dres can be small for those. No inference from cancellation between beta_res and beta_other. The original R67 localized multiplicity remains an alternative bound on either coefficient piece by its actual positive tuple count.

## A03 Return to original non-diagonal W4 on the genuine residual-large sector

Apply R209's original complete-b signed kernel estimate (separate y) to beta_res. It applies to any b,c-independent coefficient piece; the new tuple selection is independent of b,c. On actual W4 dyadic D,C,Y,Z it gives
 |K_res| <= x^eps C sqrt(D Y (1+D/C)(C+Z)) sqrt(E_res)
          <= x^eps C Y sqrt(D(1+D/C)(C+Z) H S /T).
This pays a true additive part of the original signed W4, not a subset of a different squared expression. If combined with R211/R210, first partition original tuples by dres, then split the complement by d0 as needed; no multiplication of separate savings or assertion of independent masks.

At R209 nominal scales D=x^.401955995, S=x^.196084005, C=x^.598040000, Z=x^.392168010, W*=U²R²S³=x^1.392164005, H<=S, choose Y<=x^.14 and T=x^.10. The envelope exponent is <=.59804+.401955995/2+.59804/2+.196084005+.14-.10/2=1.3841220025. Strict W4 reserve .0080420025, adequate after the original square-root return and single phase cost on the indicated tiny-sigma regime. This is a new direct payment for the actual residual-large tuple sector at this nominal wider intermediate scale without R211's extra H/S<=x^(-.0025) premise. No assertion such tuples exist or exhaust any block. The exact complement dres<T includes all generic coprime coefficient pairs and large d0 absorbed by f or g². At maximum Y~x^.392 the generic estimate remains insufficient. This does not close original same-family signed W4, A10/A14/A19/A21, S01–S08 or any new accepted root.

## B01 Exact reduction of original nonprimitive additive harmonics

Use exactly the R61/R62/R208–R211 verified one-free rectangle, with original actual c=N^o(1) fixed Brun divisor, n positive in actual support <=C X, J the literal positive integer free interval with Jlen=#J, original q-independent short coefficient a_n, E_a=sum|a_n|²<=N^eps X, L=#support(a)<=C X. N any positive even integer, original physical q in actual shell q~Q<=C N^.6 with gcd(N,q)=1, actual rho unchanged and |rho(q)|<=1. Own-unit gcd(cn,q)=1 makes the original congruence and primitive mean both zero if it fails. All original rough-gap, owner, free-role/profile and Abel gates still mandatory. No squarefree or CX<Q premise. The exact zero harmonic and primitive correction are separately paid as in R209; q=1 original discrepancy zero.

For each actual nonzero centered representative k mod q, define g=gcd(abs(k),q), m=q/g, h=k/g. Then m>=2, h nonzero centered mod m with gcd(h,m)=1 and identical signed midpoint convention. Conversely for fixed g and q=g*m, every primitive nonzero centered h mod m gives exactly one such original k. This is a disjoint exact partition of all nonzero original harmonics; g here is unrelated to part A. On original own units (cn,q)=1, equivalently (cn,g)=(cn,m)=1, inverse reduction gives
 e(k*N*inv(cn mod q)/q)=e(h*N*inv(cn mod m)/m).
The original sharp interval coefficient obeys EXACTLY
 dJ_q(k)=(1/g)*dJ_m(h),
 dJ_m(h)=(1/m) sum_(v in J)e(-h*v/m).
For this fixed g use a_n^(g)=a_n*1_((cn,g)=1), a coefficient independent of m,h, with E_g<=E_a,L_g<=L. Use physical weight rho_g(m)=rho(g*m) on its genuine actual quotient support. This is a reindexing inside the original signed nonzero harmonic sum, NOT a replacement of physical rho or of the original primitive mean by the primitive mean at m. In particular the g-dependent coefficient mask must be retained: applying a reduced-modulus estimate without it is not the same sum. The actual gcd(N,m)=1 follows from gcd(N,q)=1. The new kernel at m contains only primitive h, but R209/R210 short-square bounds permit arbitrary actual harmonic subsets by positive enlargement.

## B02 Full large-harmonic-gcd payment, with actual weight and interval length

Fix g for which some actual q=g*m is present. Then m~Q/g=:Q_g, m>=2, and actual count M_g<=C Q/g, weight mass W_g=sum_(actual m)|rho(g*m)|²<=M_g. For each such g apply precisely R210's full nonzero-frequency bound, now on modulus m, literal same J, actual coefficient a^(g), restricted to primitive h. Its proof via separate dyadic Cauchy works for this subset because the joint short energy may be enlarged to all h; it does NOT need signed cancellation when enlarging. Thus the original g-piece has bound
 |E_g| <= N^eps/g * sqrt(W_g E_g^short) [sqrt(M_g) log(2Q_g)+sqrt(L_g min(Q_g,Jlen))],
 where E_g^short=sum|a^(g)_n|² (distinguished from signed E_g).
This is only the nonzero harmonic piece; no extra reduced-modulus zero correction or artificial mean is inserted. The original primitive mean remains exactly as before.

Since W_g<=M_g<=C Q/g, E_g^short<=E_a and L_g<=L, the preceding bound is at most
 N^eps [Q sqrt(E_a)/g² + sqrt(Q E_a L) g^(-3/2) sqrt(min(Q/g,Jlen))],
 absorbing log. Sum over all genuine positive g>=T, T>=1. The first term sums to O(N^eps Q sqrt(E_a)/T) (including T=1 with fixed constant). For the second use either min(Q/g,Jlen)<=Q/g or <=Jlen and the convergent series over g:
 |E_(gcd(k,q)>=T)| <= N^eps [ Q sqrt(E_a)/T
      + sqrt(E_a L)*min(Q/T, sqrt(Q Jlen/T)) ].
No bound on the number of prime factors of q, or assumed small physical weight mass, is required. This is the complete selected harmonic sector of the ORIGINAL actual physical rectangle, including low, middle and high representatives for every selected g. It can be combined with R209/R211 on its exact complement by their arbitrary harmonic subset permission (fixed-k Cauchy in R211 permits additional q-dependent deletion before nonnegative enlargement). Do not multiply bounds for different decompositions. If T exceeds all possible g, the selection is empty; all estimates remain upper bounds.

At X<=N^.5,Q<=N^.6, E_a<=N^eps X,L<=C X, take T=N^.11. The first term has exponent <=.6+.25-.11=.74 and the Q/T alternative of the second <=.5+.6-.11=.99. Hence the entire large-harmonic-gcd sector is O(N^(.99+eps)) without the sparse W_Q gate of R211, with strict .01 reserve before original selectable losses. More generally the second bound with literal Jlen may improve this on shorter actual free intervals. This does not say typical harmonics are imprimitive or that gcd(k,q)>=N^.11 covers a fixed fraction of the original carrier. At g=1 the estimate returns the dense R210/R211 problem. The exact generic primitive and small-gcd low-middle-frequency complement remains OPEN; no claim of complete wider dense row. Actual tagged pushforward identity only preserves signed sums, not the sparse weight mass. No new rank or P01/P13/P57/P62 exhaustive coverage.

## Terminal

A01-A03 prove a strengthened divisor gate for original beta tuple contributions, exploiting d1|h2,d2|h1 in addition to the true s-factor divisibility; strict local W4 payment at residual-large nominal Y<=x^.14,T=x^.10. B01-B02 give an exact imprimitive-harmonic decomposition with actual g-dependent own-unit short mask and interval coefficient 1/g, then a complete large-gcd harmonic sector estimate on actual one-free rectangles without sparse weight assumptions. Neither generic maximal-scale W4 nor generic dense small-gcd physical low/middle harmonics are proved. Original same-family spectral bindings, actual full raw hTail and exhaustive consumers remain OPEN. No new external theorem/axiom, production Lean edits, compilation, kernel replay or formula acceptance. Complete paid Full87 ranks remain 27408/32768. construction_ready=false. A/C/G19 untouched.
