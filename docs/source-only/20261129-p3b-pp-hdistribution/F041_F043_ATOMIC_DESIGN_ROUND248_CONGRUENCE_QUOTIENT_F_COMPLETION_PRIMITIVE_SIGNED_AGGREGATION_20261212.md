# R248 — congruence quotient removes f from the n1 phase; primitive-only signed complement aggregation without Brun

Baseline a46b6dd67ee74dd55a927e1b1f93cceefb161168 (R247), branch compared identical. DESIGN ONLY. Re-read literal frozen ana:W3-definition and scale substitution from analytic-appendix.tex blob 7cf3bbb16cd8924565eb439e474e0674f04631da. Re-read P3BCausalTailSignedPayment.lean blob 23d7633c64b0e862ecca20c3890c9f78a52cd396 (actual squarefree target-unit modulus, rho history s*history.prod and bounded small factor), and P3BSameRhoSmoothUpperTerminal.lean blob 0098bf59da82c7d93304dd7beef8ae2c233a7983 (same physical coefficient at consumer). Reuse original registered ordinary complete Kloosterman Weil bound, R226 fixed divisor moments, R228 log-free sieve, R229 original rough occurrence profile, R232-R234 direct switch, R246 exact physical product character return, R247 rough physical energy. Preserve frozen 1106, original rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. No added external theorem or axiom, production Lean edit, compilation, kernel replay, formula acceptance or occupied census.

## A01 Exact quotient coordinate on original W3 (not W4)

Return to frozen original positive W3 before dropping n1=n2 mod df. Fix sign and actual dyadic |f|~F within original 0<|f|<=2U/(d q0). Actual n1,n2~U, r1,r2~R, original outer s_*~S, c=n1*r2*s_*, b=n2*r1, (b,c)=1. Full original inner s~S unit a0*c and nonzero signed h with |h|<=H, bounded original lambda'_s and fixed signed interval omega_h; independent of f,n2 at fixed c and r1 except actual displayed phase. Denote square-expansion variables s1,s2, z0=s1*s2, k=h1*s1-h2*s2. The original phase is e_c(a0*f*k*inv(z0*r1*n2)). Let M=r2*s_* and restrict exact positive outer sector n1>1, gcd(n1,M)=1. Define integer u=(n2-n1)/(df), with d original positive small-factor parameter. Since n1>1 divides c and n2 unit c, n2=n1 impossible, so u!=0, |u|<=C U/(dF)=C L. Nonempty original outer blocks have L bounded below by a fixed positive constant; count nonzero signed u by O(L), with no added artificial unit term. At fixed u,n1,r1,r2,s_*, original f interval intersected with n2=n1+dfu~U is an actual interval of length O(F) (fixed sign). Keep all original b,c unit conditions. For this route further select gcd(du,M)=1, a restriction on fixed u and c, not on f. No assumption the full original W3 carrier satisfies either coprimality. Since gcd(n2,n1)=gcd(df u,n1)=1, block empty unless gcd(du,n1)=1, and remaining f must satisfy gcd(f,n1)=1.

By CRT at c=n1*M, factor the original phase into its n1 and M factors, with exact additive CRT unit scaling. Modulo n1, n2=dfu, so f*inv(n2)=inv(du), independently of f. Modulo M use
 f*inv(n1+du*f)=inv(du)*(1-n1*inv(n1+du*f)).
Thus the complete f-dependent phase has only one inverse term modulo M. All constant phases have modulus one even with original complex tuple weights. This is exact on original f,n2 congruence, not the invalid assumption n2 independent of f.

## A02 Reduced effective modulus and all original extra unit masks

Set m=M/gcd(abs(a0),M), potentially much smaller than c or M. After exact reduction of the M additive phase by gcd(a0,M), it is a constant times e_m(B*k*inv(n1+du*f)), with B a fixed unit mod m: factors are a0/gcd(a0,M), -n1, inv(du), inv(z0*r1), CRT additive scaling by inv(n1), all units. Keep f unit n1, r1 unit c, z0 unit c, and n2 unit M. If m=1 inverse phase is constant, bound trivially O(F) (the gate below has 1/m term and does not assert strict payment there).

For m>1, expand original f unit n1 by finite Mobius on squarefree e|rad(n1), impose f=0 mod e. Expand extra n2 unit conditions at primes p|M absent from m by squarefree j composed of these primes, impose n1+du*f=0 mod j. As du unit M and n1 unit M, this is one residue class mod j. e,j coprime because gcd(n1,M)=1. Thus each mask term gives exactly a fixed progression f modulo e*j, of step unit m, intersect the true f interval. In this progression, n1+du*f runs through a progression of step unit m, with original unit m mask retained. Count length O(F) on nonempty f block (F>=constant); sum both original Mobius masks at selectable divisor-subpower cost. No completion with discarded nonunit denominators. At fixed nonzero k, the complete zero mode is Ramanujan divided by m, bounded by gcd(k,m)/m (B unit). Each nonzero completion frequency is ordinary complete Kloosterman modulo m, bounded by originally registered Weil <=tau(m) sqrt(m gcd(k,m)). Finite Fourier interval normalized nonzero l1 O(log(2m)), since complete periods vanish and residual interval geometric coefficients have reciprocal centered-frequency bound. Consequently the actual signed f sum at fixed u,n1,r1,r2,s_*,h_i,s_i satisfies
 |sum_f phase| <= x^eps [F*gcd(k,m)/m+sqrt(m gcd(k,m))].
This formula remains an upper bound at m=1. For k=0 use exact count O(F) instead.

## A03 Return to original positive W3 at the reduced RS modulus

Original k=0 tuple count <=x^eps HS by choosing one nonzero h,s product and factoring the other nonzero product. For each v|m, actual nonzero k divisible v tuples <=x^eps H²S²/v by choosing h1,s1, a signed nonzero multiple of v in |k|<=C HS, then factoring h2*s2=h1*s1-k (if zero no valid h2). Hence sum gcd(k,m)^eta <=x^eps H²S² for eta=1 or 1/2, by positive divisor summation, never divisors of zero. Apply A02, restore bounded actual h,s weights:
 sum_(actual f at fixed u,n1,r1,r2,s_*) |I(f,n2)|²
 <=x^eps F S² [H/S+H²(1/m+sqrt(m)/F)].
Sum O(L) actual u, O(U R² S) other outer tuples. With Wstar=U²R²S³, F L=U/d, an actual sufficient gate
 H/S+H²(1/m+sqrt(m)/F) <= x^(-4sigma)
gives W3_selected<=x^eps Wstar/d*x^(-4sigma) for selections fixed before f completion (n1,r1,r2,s_*,u and block F). This directly estimates full original inner square on that selected positive outer region. In particular for a0 unit M, m=M~RS, rather than c~URS of prior progression completions. It is a genuinely different use of the original congruence: complete f at fixed u, not n2 at fixed f. No gain multiplication with R240-R244; if combining use disjoint actual outer sectors or best valid bound on same positive region. At dense F too short relative to sqrt(RS)*H² this gate still fails. No assertion of all occupied scales or newly paid rank, original coprimality complements and exact E2/E3 return still require compatible proof; no eight-field same-family construction.

## B01 Exact physical product and removal of external-quotient unit mask at arbitrary fixed log precision

Use precisely R246-R247 original one-free occupied owner/free prefix: actual normalized complement tuple g with product n~X<=O(sqrt N), original rough squarefree n unit N after R231 charged removal, actual q~Q high physical shell Q>=const*N^.52 up to O(N^.6), q unit N and original signed support rho with |rho|<=1. Original t!=0 and t unit n, q unit n after R234, w=N+tq positive <=C0 N, actual owner interval nL_g-N<=tq<=nU_g-N, actual rough B_z(w). n=1 and mean comparison separately paid as R232, original free one/log profile reduced to actual unweighted prefix. Keep original b_g and actual selected r|n,r>1 (selection depending only on n,r or tuple, not arbitrary j). R246 exact j=tq nonzero sequence
 Z(j)=1_(j!=0,0<N+j<=C0 N) B_z(N+j) sum_(q actual,q|j) rho(q),
 I_g=[nL_g-N,nU_g-N] intersect containing integer interval.
Then original selected reduced-kernel sum is sum_(g,r) b_g/n * sum_(j in I_g,(j,n)=1) Z(j)[c_r(N+j)-1/phi(r)]. This is exact on already reduced actual carrier.

Write e=n/r. Since n squarefree, gcd(e,r)=1. We can remove the mask (j,e)=1 from the FULL centered r kernel, before separating its multiplicative characters, at arbitrary fixed log accuracy. Proof: the additional absolute terms have some p|e,j, p>z, p not dividing r, n=p*m, r|m. For fixed p and positive w=N+j!=N, sum absolute original tuple/r weights at this p (with all masks only dropped in this positive bound) is
 <= (1/p) sum_(m~X/p) M(p*m)/m sum_(r|m) (|c_r(w)|+1)
 <= (1/p) C log^C N tau(w)^C,
by exactly R233 physical harmonic envelope proof on m: insert Ramanujan divisor formula, a|w,a|r|m, m=a*v, cancel a/m; elementary fixed harmonic divisor moments R226. M(pm)<=C log^k N tau(m)^s for fixed original profile since p prime. No pointwise N^eps in this log-critical bound. At p|j, w=N mod p, number of positive w in support <=C N/p (p<=X<<N). |Z(j)|<=tau(abs(j)), since original |rho|<=1. By Cauchy over those w with fixed divisor moments on w and abs(w-N) (nonzero, at most two preimages), sum tau(w)^C tau(abs(w-N)) <= C N log^C N /sqrt(p). Thus error at p<=C N log^C N/p^(3/2); sum all p>z gives C N log^C N/sqrt(z), arbitrary fixed log precision. This also permits arbitrary further n,r-only selections in the original full centered kernel. It is NOT a pointwise estimate of the primitive-character subkernel alone; removing the mask BEFORE character splitting is essential.

After this charged removal, the actual selected signed sum may use (j,r)=1 rather than (j,n)=1. It does not change original rho, rough mask, true owner, original n or r coefficients. It is a scalar error payment, not arbitrary enlargement of the signed main sum.

## B02 Dispatch all genuinely imprimitive multiplicative characters in this direct product route

R246 B02 exact finite character expansion on units j mod r:
 c_r(N+j)-1/phi(r)=sum_(chi mod r,chi!=1) |tau_r(chi)|²/phi(r) conjugate(chi(-N)) chi(j).
For actual squarefree r and primitive conductor ell>1, a=r/ell, Gauss squared magnitude exactly ell, original n=e*a*ell. After B01, character extended by zero on nonunits r is chi0(j)*1_((j,a)=1) (NO e-mask). At fixed e,a, n unique at ell, exact I_g retained. R246 B03 interval allocation and primitive sieve proof applies verbatim with z_j=Z(j)1_((j,a)=1) in place of its previous ea mask; positive norm still <=Z2. Thus
 |E_(e,a)| <= C log N loglog N sqrt(N Z2 A_(ea)/(e a³ X)),
 A_d=sum_(n~X,d|n) M(n)².
This is log-free sieve with no N^eps and no Brun count, same exact interval level loss as R246. For all a>1, actual rough n forces a>z. Sum a^{-3/2} over integers a>z <=C/sqrt(z); A_(ea)<=A_e. Cauchy over rough e including 1 as R246 yields sum_e sqrt(A_e/e)<= (loglog N)^C sqrt(A_tau), A_tau=sum_n M(n)² tau(n). Therefore entire imprimitive sector
 |E_imprimitive| <= C log N (loglog N)^C sqrt(N Z2 A_tau/X)/sqrt(z).
By R247 Z2<=N(loglog N)^C and fixed divisor moment A_tau<=C X log^C N, this is <=C N log^C N/sqrt(z), arbitrary fixed log accuracy. This pays ALL a>1, including a=N^o(1) and a possibly only just above original rough z. It is stronger than a fixed-power imprimitive cutoff and does not require a Brun term-count threshold. Nonprincipal primitive r itself remains; no claim of r=n or all e>1 paid.

## B03 Exact signed complement aggregation for the entire remaining primitive sector

For primitive chi modulo r (a=1), original coefficient |tau_r(chi)|²/phi(r)=r/phi(r), independent of the tuple product except its 1/n. B01 ensures no e=n/r mask remains. Thus the exact primitive residual is
 E_prim = sum_(r>1, r<=C X) (r/phi(r)) sum_(chi primitive mod r) conjugate(chi(-N))
             sum_(g:r|n,actual r selection) (b_g/n) sum_(j in I_g) Z(j) chi(j).
Only actual r with squarefree rough r unit N included. No assumption of sign cancellation or independent rough factors. This identity permits combining all external quotients e BEFORE absolute value, unlike R246's fixed-e triangle.

Embed original signed j interval in one fixed binary interval tree of depth O(log N), and decompose each exact I_g into disjoint maximal contained blocks, at most two at each level, as R246. At level i and block I define the actual signed coefficient
 B_(r,I)=sum_(g:r|n, actual r selection, I in exact decomposition of I_g) b_g/n.
This preserves all original normalized tuple coefficients including Mobius signs and fixed phases; do not substitute unrelated arbitrary signs. It is an exact linear aggregation of different actual e=n/r, not a positive count. Define actual complement energy at each level
 H_i=sum_(r actual) [r²/phi(r)] sum_(I at level i) |B_(r,I)|².
One may replace r²/phi(r) by r²*#primitive(r)/phi(r)² for a sharper exact positive first factor, not needed here. Phase conjugate(chi(-N)) unit and independent of tuple, so Cauchy over I,r,primitive chi gives first factor squared <=H_i. For second factor use elementary primitive large sieve of R246 B03 on all r<=C X without dyadic decomposition: reduced fractions b/r have spacing >=c/X², and R228 triangle weight proof gives bound C(length(I)+X²) sum_(j in I)|Z(j)|². At fixed level I are disjoint, length(I)<=C N and X²<=C N, so second factor squared <=C N Z2. Hence
 |E_prim| <= C sqrt(N Z2) sum_i sqrt(H_i).
No triangle over external e, no Brun expansion, no N^eps, exact owner interval allocation retained. One can evaluate actual H_i via finite weighted divisor sums for a specified N and row, or prove bounds on the literal asymptotic family. This is a new signed complement-energy target; it does NOT assume independence of r, owner intervals or physical rho.

Recover a positive baseline to calibrate the new target: write B_(r,I)=1/r * sum_e B'_(er,r,I)/e, where B' is sum of actual b_g at n=er with this r selection and I allocated. Cauchy with rough harmonic sum sum_e 1/e<=(loglog N)^C gives
 |B_(r,I)|² <= (loglog N)^C/r² * sum_e |B'_(er,r,I)|²/e.
At each r,n and level, sum_I |B'|²<=2 M(n)² since each tuple contributes to <=2 blocks. Elementary r/phi(r)<=C loglog N. Therefore
 H_i <= C (loglog N)^C sum_n M(n)² tau(n)/n <= C (loglog N)^C A_tau/X.
This recovers R247's fixed-log exponent B<k/2-1 with O(log N) levels, no fake new general logarithmic gain. The advantage is that the actual signed H_i may be smaller; no prior absolute e sum prevents using that cancellation. At target local precision B, sufficient exact signed gate is
 sum_i sqrt(H_i) <= C/[log^B N (loglog N)^(C_Z/2)]
where Z2<=C N(loglog N)^C_Z as R247. Alternatively retaining actual Z2 gives sqrt(N Z2) sum_i sqrt(H_i)<=C N/log^B N. For B=17 need this with extra fixed margin for all original outer profile/Abel/owner/chart costs. Not proved here. It is also possible to use cancellation directly between these two actual arrays rather than Cauchy. The physical rho history support is indeed signed and restricted (read actual source), but it is not the full divisor set; therefore cannot replace the true sum over q|j with full Mobius divisor cancellation. No claim of global sign cancellation from the formal identity sum_{d|j} mu(d)=0. The original coefficient family, support and mean are unchanged.

## Terminal

A01–A03 give a different congruence-preserving W3 completion in f at fixed actual quotient u, with nonzero Weil modulus reduced from n1*r2*s_* to the effective part of r2*s_* on stated actual coprime outer sector. B01–B03 charge the external quotient unit mask at arbitrary log accuracy before character splitting, pay all imprimitive multiplicative characters without Brun, and aggregate all remaining actual primitive external quotients in a new signed complement energy. Generic F041 high-scale strict estimate/eight-field same-family construction and F043 strict log-17 signed energy, no-free/multi-short/exhaustive consumer return/raw hTail remain OPEN. Full87 prior record 27408/32768 not re-censused; construction_ready=false. No new external theorem or axiom, production Lean edit, compilation, kernel replay or formula acceptance. A/C/G19 untouched.
