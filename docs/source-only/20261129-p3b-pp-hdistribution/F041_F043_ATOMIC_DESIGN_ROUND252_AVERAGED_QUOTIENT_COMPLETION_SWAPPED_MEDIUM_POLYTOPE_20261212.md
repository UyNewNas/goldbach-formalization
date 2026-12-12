# R252 — averaged original quotient completion and exact swapped medium scale polytope

Baseline 381a7d83f5bb6d95727538676d31cf49aa5d9c08 (R251), branch compared identical. DESIGN ONLY. Re-read frozen argument.tex blob 90234d94460f1d7d59982635d7bf54c9b19250da prop:current-medium, coefficient-appendix.tex blob 10f3e2efb2074a9b97148a5151956e1d450be13f, and R251. Preserve frozen 1106, literal rho/keep/tag, original S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. Reuse R251 full prime-power completion, R249 original quotient coordinate, original d smooth block bound D<=y²=x^o(1) from app:medium, R226 divisor moments, R251 exact primitive internal expansion/medium return. No added external theorem/axiom, production Lean edit, compilation, kernel replay, acceptance or occupied census.

## A01 Average the actual bad prime-power cost over the entire original quotient

Use exactly R249–R251 original W3 before discarding n1=n2 mod df, original c=n1*M, M=r2*s_*, n1,n2~U, r1,r2~R, s_*~S, b=n2*r1 unit c, original f sign and |f|~F, 0<|f|<=2U/(d q0). n1>1 so u=(n2-n1)/(df) nonzero, |u|<=C L, L=U/(dF). Actual nonempty dyadic blocks L bounded below by a fixed positive constant. At fixed u and outer n1,r1,r2,s_* the original f interval remains consecutive and the actual r1,n2 unit masks are as R249. Full original inner vector h,s independent of f at these fixed outer parameters except phase. Let m=M/gcd(abs(a0),M), independent of u and f; R251's d0=gcd(abs(d*u),m_bad)=gcd(abs(d*u),m), since the good factor is coprime to t0=d*u. The actual per-u complete cost is
 Delta(u)=sqrt(m*d0)*min(1,sqrt(1/d0+1/H)).
R251 bound on the full original f inner square is
 sum_f |I(f,n2)|² <= x^eps F S² [H/S+H²/m+H² Delta(u)/F].
No assumption gcd(n1,M)=1, t0 unit M, or d0<=H. Blocks with gcd(t0,n1)>1 are empty and only omitted in the following positive upper sum. Bounded constants for H>=1, otherwise the original nonzero harmonic support is empty.

For fixed m,d, gcd(d*u,m)<=gcd(d,m)*gcd(abs(u),m) by prime valuations. For each divisor v|m, #nonzero signed u in |u|<=C L divisible by v <=2 C L/v (with no extra 1, zero if v exceeds support). Hence
 sum_(0<|u|<=C L) sqrt(gcd(abs(d*u),m))
 <=sqrt(gcd(d,m))*sum_(v|m) sqrt(v)*(2 C L/v)
 <=x^eps L sqrt(gcd(d,m)).
Also Delta(u)<=sqrt(m)*(1+sqrt(d0/H)) from sqrt(1+d0/H)<=1+sqrt(d0/H). Consequently
 sum_(actual u) Delta(u) <= x^eps L sqrt(m)*(1+sqrt(gcd(d,m)/H)).
This is an actual average in the original quotient coordinate, not a uniform pointwise claim. In frozen app:medium d=st is the smooth part product, D<=y²=x^o(1) and d~D, so sqrt(gcd(d,m)/H)<=x^o(1) for nonempty H>=1. Absorb this in selectable x^eps. Therefore for fixed n1,r1,r2,s_*:
 sum_(actual f,u) |I(f,n2)|² <= x^eps F L S² [H/S+H²/m+H² sqrt(m)/F].
This pays the complete original quotient range on such a block whenever the displayed gate is strict, even when some individual d0>>H. If d not in the frozen smooth range retain the exact gcd factor above, not an unconditional assertion. No arbitrary f-dependent deletion; an actual positive subcarrier can be enlarged to the original full f/u square for a positive upper bound.

## A02 Average the effective mean modulus over the real r2,s_* outer product

R251 exact zero frequency bound uses 1/m=gcd(abs(a0),M)/M, with nonzero k only. At M=r2*s_*~RS, phase a0!=0 polynomial-sized, for every v|abs(a0), the number of pairs r2~R,s_*~S with v|r2*s_* is bounded by
 sum_(v1*v2=v) #r2(v1|r2) #s_*(v2|s_*) <= C RS tau(v)/v.
Indeed any pair satisfying v|r2*s_* admits a distribution of prime powers v=v1*v2 with v1|r2,v2|s_*; choose exponents up to those of r2 then remainder in s_*. Positive overcount allowed. Count positive multiples on each dyadic interval <=C R/v1 and C S/v2, including empty intervals. Then gcd(abs(a0),M)<=sum_(v|abs(a0),v|M) v gives
 sum_(r2,s_*) gcd(abs(a0),r2*s_*) <= C RS sum_(v|abs(a0))tau(v) <=x^eps RS.
Thus sum_(r2,s_*) 1/m <=x^eps, and sum_(r2,s_*) sqrt(m)<=C RS sqrt(RS), since m<=M. This avoids an artificial lower bound on individual m or arbitrary truncation of gcd(a0,M). Use A01, sum actual n1,r1 O(UR), and all r2,s_* with positive upper counts. With F L=U/d and Wstar=U²R²S³:
 W3_(actual F,n1>1) <= x^eps (Wstar/d) [H/S+H²/(RS)+H² sqrt(RS)/F].
This is a uniform whole-quotient, whole-r2,s_* bound for this original dyadic W3 block, not a pointwise sufficient gate requiring m or d0 bounds. Original d smooth and a0 nonzero polynomial-sized as frozen. Original n1=1 bounded U case is outside this quotient argument (in frozen nonempty medium U>x^sigma, eventually n1>1). Original H,S,R,U scales and unit masks retained in the proof. All selectable losses uniform for frozen polynomial scales. In particular a sufficient strict block gate is
 H/S+H²/(RS)+H² sqrt(RS)/F <= x^(-4sigma).
Can take minimum with other valid whole-block estimates; do not multiply gains. Frozen H/S<=x^(-9sigma+eps) handles first term, but does not imply the last two are strict. Small F and large H can still fail. This is genuine averaging improvement over local R251, not proof of all actual dyadic blocks. E2/E3 return and actual eight-field same-family construction still require the locked proof. No claimed occupied rank.

## B01 Exact swapped medium exponent conditions

R251 B03 returns an actual primitive internal term (after original charged corrections) to Delta_(a*c0)(q,v) at residue -N', where c is an actual Brun upper divisor, d_c=gcd(c,N), c0=c/d_c, N'=N/d_c, t=d_c*v. Original q~Q, v in exact inherited signed interval, |t|>=K/log^D N after charged short-harmonic deletion. At fixed dyadic |v| block and any actual admissible separation of the two convolution variables into factors, let x=U V be their product scale, a_res=abs(N'), r_res=log_x(a_res), w=log_x U. Let q_i=log_x Q_i, and m=log_x(Q1 Q2 Q3) be total modulus scale exponent (a*c0 up to fixed interval constants). All variables are real log-scale numbers, not actual integer factors; no assertion a decomposition exists. Since c,d_c=N^o, Q~N^q, |t|~N/Q up to logs, x=N^(1-o(1)), r_res=1+o(1), and at dense a~sqrt N we have m=1/2+o(1). Exact strict margins absorb fixed interval multiples only when verified. Require original c_* x<=a_res<=x^(1+kappa), kappa<=sigma/100 (at positive fixed kappa and long harmonics possible, not assumed for all blocks).

Set delta=w-q1. The first frozen inequality Q1<U x^-sigma is exactly delta>sigma. Nonnegative q_i require 0<=delta<=w, q2>=0, q3=m-w+delta-q2>=0. Substitute q1=w-delta, q3=m-w+delta-q2 into remaining three original strict exponents (theta=7/32):
 2w+q2+2q3 = 2m+2delta-q2;
 theta*r_res+w+q1+5q2+2q3 = theta*r_res+2m+delta+3q2;
 (1+2theta)w+q1+(5-2theta)q2+(2+2theta)q3
 = (2+2theta)m+(1+2theta)delta+(3-4theta)q2.
Thus the four strict medium inequalities are equivalent to delta>sigma and
 q2 > 2m-1+8sigma+2delta,
 q2 < [2-15sigma-theta*r_res-2m-delta]/3,
 q2 < [2-15sigma-(2+2theta)m-(1+2theta)delta]/(3-4theta),
 along with nonnegative q_i and q2<=m-w+delta.
This exact polytope reduction is independent of the conjectured analytic cancellation. Endpoint equality on a strict bound is not permitted. A fixed actual alpha scale w and integer factorization determine delta, q2; they are not free continuous tuning parameters. Additional original hypotheses (individual rough SW alpha, divisor beta, three independent actual gamma_i, unit target, actual weight separation, same-family eight classical inputs, original rough return) remain necessary.

## B02 Dense half-scale obstruction and feasible scale example

At m=1/2+o(1), r_res=1+o(1), delta>sigma:
 q2>10sigma+o(1) (more precisely q2>2m-1+10sigma),
 q2 < (1-theta-16sigma)/3+o(1)=(25/32-16sigma)/3+o(1).
The third upper bound must also hold. Since q1,q3>=0 and q1+q3=m-q2, both q1,q3 < 1-m-10sigma (exact bound, using q2>2m-1+10sigma). With 0<sigma<.01, at dense endpoint the q2 upper bound <=.261+o(1) is smaller than .5-10sigma for sufficiently large N. Thus every prime factor of the actual modulus ac0 must lie in some actual Q_i box and have exponent at most .5-10sigma+o(1). In particular any actual prime factor p of ac0 with log_x p >= .5-9sigma (fixed extra sigma margin) makes ALL possible factorizations into the three integer groups fail the frozen strict scale inequalities, regardless of choice of w or alpha. Fixed endpoint constants in Q_i~q_i(actual integer) are o(1) in log scale. A prime a~sqrt N, even with c0=N^o, is a special case of this genuine arithmetic obstruction. More generally if ac0 has no divisor in the strict q2 exponent window above (allow endpoint multiples with actual margin), no medium group assignment can work. These are necessary obstruction statements for the swapped R251 medium route, not counterexamples to F043 or a claim these actual sectors are occupied.

The scale polytope is NOT empty in general. Example fixed theta=7/32, sigma=.001, m=.5,r_res=1,w=.25,delta=.01,q1=.24,q2=.10,q3=.16. Then original four tests have delta=.01>.001, second expression .92<.992, third 1.52875<1.985, fourth 1.445625<1.985. Thus an actual factorization with these strict margins would meet numeric tests. This is only an illustrative scale point, no assertion of a true occupied integer tuple, rough SW or coefficients. In particular q physical factors have actual retained history/attachment; arbitrary factorization of a numerical length is insufficient. If a is a large prime there is no way to achieve this example by splitting that prime across groups.

## B03 Exact factorization of the original internal divisor weights on admissible product boxes

Use original ordered complementary tuple g=(n_1,...,n_k) of R251 with all literal normalized role factors, n=prod n_i squarefree, unit slots fixed at 1, and actual selected primitive e=1. Then actual factors n_i pairwise coprime. Each internal divisor a|n has a unique a_i|n_i decomposition a=prod a_i, a_i=gcd(a,n_i). Write b_i=n_i/a_i, b=n/a=prod b_i; all nonunit prime supports disjoint. Conversely tuples of such a_i,b_i with squarefree combined n and the original owner/role restrictions correspond exactly to the internal expansion. R251 coefficient a*lambda(n/a)/n, lambda(b)=mu(b)*b/phi(b), factors as prod_i lambda(b_i)/b_i, by multiplicativity on the actual squarefree disjoint b_i. If original tuple coefficient is the product of normalized occurrence weights f_i(n_i) (including fixed legal independent phase twists), its literal internal coefficient is exactly
 (a/n) lambda(n/a) prod_i f_i(n_i)
 = prod_i [ lambda(b_i)/b_i * f_i(a_i*b_i) ].
At fixed actual b_i, the one-variable factors in a_i are independent on a genuine rectangular product of their original supports. Each constant |lambda(b_i)/b_i|=1/phi(b_i)<=1; original normalized f_i bounded by 1. Group any disjoint slot sets J1,J2,J3 and attach fixed c0 to one factor: the actual convolution coefficient on a group product is divisor-bounded with fixed order, from positive assignment count. The original medium proposition needs one-bounded gamma_i; that stronger normalization and all associated errors/returns must be verified (e.g. on genuinely one-slot boxes, or a separately paid truncation and fixed log normalization on group convolutions; no general claim here). Coprimality of combined n, target unit and original role cutoff must not be silently dropped: on a box where they are already enforced by independent slot conditions, product factorization is literal; on other boxes retain cross conditions, or charge a valid separate decomposition. Likewise actual owner I_g can couple a_i; must be separated by an authorized exact owner/profile expansion, not discarded because the arithmetic coefficient factors. This is a precise factorization identity on the original internal divisor, NOT proof of the actual independent gamma_i medium interface on all rows. For a=n, all b_i=1, identity reduces to original product coefficient. For fixed b_i>1, summation over actual b_i and upper divisors still needs true budget. No invented new modulus family.

## B04 Terminal limitations and next actual target

The R251 swapped route has exact discrepancy return and paid correction mean, now B01-B03 give exact necessary/sufficient numerical inequalities for a given real scale tuple, a large-prime obstruction, and the true factorization of internal coefficient on compatible rectangular boxes. Neither the actual factorability of all owner/retain masks nor a valid rough SW factor of the swapped q or v is proved. No claim the original physical q support is freely factorizable or that v or Z(j) satisfies rough SW. Calling medium as completed would be circular while F041 same-family spectral provider remains open. Original Brun term count N^o cannot be absorbed by per-term fixed log saving; need actual joint return or power reserve. Hence F043 raw hTail log-17 and exhaustive actual consumers remain open; independent unexpanded R249 local B<k/2 (max B<5.5) unchanged. In the large-prime obstruction sector use a different original analytic route, not mere regrouping; no occupancy census performed. A01-A02 genuinely return R251 completion through whole quotient and outer product averages, eliminating pointwise bad-modulus restrictions but not proving generic strict W3. Full87 prior record 27408/32768 not re-censused; construction_ready=false. No added external theorem/axiom, production Lean edit, compilation, kernel replay or acceptance. A/C/G19 untouched.
