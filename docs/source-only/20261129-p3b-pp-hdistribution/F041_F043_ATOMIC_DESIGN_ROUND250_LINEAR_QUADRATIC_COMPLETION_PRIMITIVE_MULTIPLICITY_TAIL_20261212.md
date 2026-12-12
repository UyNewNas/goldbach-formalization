# R250 — local linear/quadratic completion on original quotient coordinate; primitive coefficient tail and same-fibre sign audit

Baseline 93a885824ef91b89c7413ac0da66f0b399be4be1 (R249), branch compared identical. DESIGN ONLY. Re-read actual P5ActualRoughHeathBrownWords.lean blob 6ba7add390bbb457567ab4aba8b52f5bfc050324, P3BActualHBSelectedOccurrence.lean blob 1d7fa028c1635f927b1be279a854089be9f02826, P3BActualNormalizedOccurrenceCore.lean blob e308a6b8856e973239959a8b692abb80ae6a8bcc. Preserve literal roles, ordered occurrences, original cutoff and scalar, owner, rho/keep/tag, S1/S2, raw hTail, frozen 1106, four NumericGates/eight ClassicalInputs. Reuse R249 exact original quotient completion/coarse owner, R248 primitive aggregation, R229 rough weighted count, R226 fixed divisor moments, original registered ordinary Kloosterman Weil bound. No new external theorem or axiom, production Lean edit, compilation, kernel replay, formula acceptance or occupied census.

## A01 Split the genuinely nonunit part by exact prime-power phase degree

Use exactly R249 A01-A03 original W3, n1>1, original n2=n1+dfu, u nonzero signed |u|<=C U/(dF), t0=du, gcd(t0,n1)=1 on nonempty carrier. Original c=n1*M, M=r2*s_*, r1 and n2 unit c, original square-expanded z0=s1*s2 unit c, k=h1*s1-h2*s2, original bounded weights, H,S, F fixed dyadic |f|. At fixed u,n1,r1,r2,s_*, original f interval (intersection with n2~U) has length O(F). R249 splits c by prime support of t0 and cancels n1 from the good varying part, obtaining effective modulus m=M/gcd(abs(a0),M)=m_good*m_bad, with m_good coprime t0, every prime of m_bad dividing t0. R249 preserves exact constant phases independent of f, good inverse phase with coefficient unit times k, bad phase e_(m_bad)(B*k*f/(n1+t0*f)), B unit (including original z0,r1 inverse). Extra n2-unit conditions at primes absent from m are expanded by finite Mobius, each nonempty term f=f_base+s*v with s unit m, true v interval length O(F). The complete Fourier frequency nu modulo m in v becomes an additive B_lin*f term with coefficient unit multiple of nu, up to constant phase. These mask choices depend on fixed outer parameters, not on h_i,s_i. Zero complete frequency remains exactly as R249, namely bounded normalized mean 1_(m_bad|k)*gcd(k,m_good)/m_good. No change to its previously proved determinant-averaged 1/m term.

Split m_bad into pairwise coprime full prime-power factors Lb,Qb,Tb:
 Lb=prod_(p^a||m_bad, a<=v_p(t0)) p^a,
 Qb=prod_(p^a||m_bad, v_p(t0)<a<=2v_p(t0)) p^a,
 Tb=remaining prime powers.
All may be 1. (t0 nonzero.) Thus Lb|t0, Qb|t0², gcd(Lb,Qb Tb)=1. The original bad rational phase is exactly linear in f modulo Lb, since n1+t0*f=n1 mod Lb. Modulo Qb, its expansion is exactly
 f/(n1+t0*f)=inv(n1)*f-t0*inv(n1)^2*f² mod Qb,
because n1 unit and t0²=0 mod Qb. On Tb retain R249's trivial complete bound. CRT unit additive scalings on each factor preserve coefficient gcds; the varying good phase retains original inverse argument and unit mask. No general rational-function Weil theorem is introduced.

## A02 Exact linear frequency support and elementary quadratic Gauss magnitude

Fix nonzero complete progression frequency nu mod m. On Lb the complete linear sum has absolute Lb or zero, and is zero unless
 k = C_nu*z0 mod Lb,
where C_nu is a fixed residue independent of h_i,s_i: coefficient of k is a unit times inv(z0) (with r1 fixed), and other linear coefficient is a unit multiple of nu. This follows by exact finite geometric orthogonality. Signs/CRT phases can be included in C_nu. On Qb the phase is quadratic A f²+B f with gcd(A,Qb)=gcd(t0*k,Qb). For any integer modulus q and coefficients A,B, finite shift orthogonality proves
 |sum_(f mod q)e_q(A f²+B f)|²
 = sum_(h mod q)e_q(A h²+B h) sum_(f mod q)e_q(2 A h f)
 <= q*gcd(2 A,q)
 in absolute value, since inner sum vanishes unless q|2 A h. This handles p=2 and arbitrary nonprimitive coefficients. Hence Qb factor <=sqrt(Qb*gcd(2t0,Qb)*gcd(k,Qb)), using gcd(product,q)<=product of gcds. On Tb trivial <=Tb. Good factor by original registered ordinary Kloosterman Weil <=tau(m_good)*sqrt(m_good*gcd(k,m_good)) for all local frequencies (zero local frequency also covered). Combine via CRT:
 |complete mode(nu,k)| <=x^eps 1_(k=C_nu*z0 mod Lb)
  Lb Tb sqrt(m_good Qb gcd(2t0,Qb)) sqrt(gcd(k,m_good Qb)).
If Lb=1 indicator automatic. No claim of global zero-frequency bound from this nonzero-mode estimate; use R249 exact mean instead.

At fixed nu and actual outer/mask choices, count actual tuples with this congruence: choose s1,s2,h1 (O(S² H)); since s2 unit Lb, k=h1*s1-h2*s2 condition determines one residue class for h2 modulo Lb, hence count <=C HS²(1+H/Lb). Intersect actual nonzero k and other original masks; only positive count enlarged. Independently, R249 A03 proves sum over original k!=0 tuples gcd(k,m_good Qb)<=x^eps H²S² by divisor-multiple count; also same for its square root. Cauchy in actual selected tuples gives sum 1_congruence sqrt(gcd(k,m_good Qb)) <=x^eps H²S² sqrt(1/Lb+1/H). Take minimum with unrestricted sqrt-gcd sum x^eps H²S². This is a real joint frequency-determinant count: it uses the same actual nu in all tuples, not a worst-case replacement of each k's frequency set by all modes.

Normalized nonzero finite interval Fourier coefficient l1 O(log(2m)) as R249, independent of h,s because true f interval and mask step independent of them. Sum over nu AFTER the tuple bound, then original extra unit Mobius choices at selectable divisor loss. Thus original nonzero determinant nonzero completion frequency budget at fixed u,n1,r1,r2,s_* <=x^eps H²S² Delta, where
 Delta=Lb Tb sqrt(m_good Qb gcd(2t0,Qb))*min(1,sqrt(1/Lb+1/H)).
This is at most R249's m_bad sqrt(m_good) up to fixed constants, since gcd(2t0,Qb)<=Qb. It improves when linear modulus is nontrivial and H large, or quadratic gcd smaller than Qb. In particular on squarefree m_bad, Lb=m_bad, Qb=Tb=1, Delta=m_bad sqrt(m_good)*min(1,sqrt(1/m_bad+1/H)); for 1<<m_bad<=H this is O(sqrt(m)) rather than m_bad sqrt(m_good). If H small or all bad prime powers fall in Tb, no uniform improvement. The completely good endpoint m_bad=1 unchanged.

## A03 Return to original W3

The k=0 diagonal remains <=x^eps F HS by original nonzero product divisor count; zero completion nonzero k <=x^eps F H²S²/m by R249 forced divisibility. Therefore sum over original f at fixed outer quotient block of full inner square <=x^eps F S²[H/S+H²(1/m+Delta/F)]. Summing original O(U/(dF)) u, O(U R² S) other outer tuples gives W3_selected<=x^eps Wstar/d*x^(-4sigma) on actual fixed outer blocks satisfying
 H/S+H²(1/m+Delta/F)<=x^(-4sigma).
Selection fixed before f and its complete frequencies, no arbitrary f-dependent deletion. Original n1=1 bounded-U case outside this argument as R249. This is a refined nonzero completion gate; not uniform maximum-scale closure and not the locked eight-field same-family provider. Original E2/E3 return still requires actual scope/scale matching. Do not multiply with previous unrelated W4 savings. No new rank.

## B01 Actual coefficient sign audit at identical product

Use R249 direct product Z(j) and fully primitive e=1 block r=n~X. The literal source roles for each word order j=0,1,2 are j+1 mobius, j one, and one logarithm, with actual mobius real cutoff n_i<=y and rough mask, one rough indicator, log times rough indicator. The original selected occurrence has a preserved ordered index; the complementary coefficient is the actual convolution of the other ordered role factors, not an arbitrary signed tensor. The normalized source divides each role by its actual positive scalar (only log slot nontrivial). In a two-prime product consumer the two actual words may both occur; all statements below hold for the literal combined complement with its original fixed number k<=11 of nonunit slots (unit slots fixed at 1), original selected free role and actual fixed chart/owner/profile. Do not interchange original HB signed binomial scalars, original log normalization or different chart intervals without verifying actual equality of all weights.

On actual squarefree n, every complement factor divides n and is squarefree; at nonzero literal tuple, Mobius product sign is exactly (-1)^Omega(n_M), where n_M is product of the original complement Mobius-role factors. The one-slot factors positive (on their actual support), logarithm factor nonnegative, normalization positive. If the fixed tuple fibre has only one parity of Omega(n_M), then on the literal unphased role coefficients there is NO cancellation within that product fibre; sum of absolute weights equals absolute sum. With additional Mellin/phase twists this assertion requires phases common, and is not claimed generally. E.g. if each nonunit slot's assigned value must be a single prime divisor of n, then parity equals the fixed number of nonunit Mobius slots, independent of admissible permutations. Even when several assignments exist, their signs agree. This is an elementary conditional exact observation about actual normalized occurrence definitions, NOT a claim that all occupied actual rows consist of primes or that actual error has a lower bound. It rules out the argument that same-product convolution automatically supplies Mobius cancellation. Cross-e cannot help e=1 by R249 B03. For a nonzero signed improvement one needs actual parity diversity with compatible owner block and phases, or genuine correlation with Z character transform; no assertion these are independent random signs.

## B02 High prime-count and high occurrence multiplicity tails are strictly paid on original carrier

Use exactly R249 B01-B02 original one-free occupied high physical q shell Q>=const*N^.52, X<=O(sqrt N), actual original selected n,r-only or tuple selection, n rough squarefree unit N, actual normalized coefficient magnitudes bounded by 1 per tuple. Charge short boundary on full centered kernel before character expansion; charge external quotient unit mask and imprimitive terms as R248; use R249 truncated coarse owner tree. For any actual subset selected solely by n, all these error proofs are uniform, and remaining primitive coefficient energy baseline <=(loglog N)^C A_tau(selection)/X, where
 A_tau(selection)=sum_(n in selection) M(n)^2 tau(n).
R249 exact local return bound is
 |E_selection|<= C N (loglog N)^C sqrt(A_tau(selection)/X)+O_A(N/log^A N).
No Brun count, no selectable N^eps in main estimate. Actual rough k nonunit complement slots, 1<=k<=11 fixed, original dyadic intervals Y_i, X=prod Y_i. R229 proves for ANY fixed integer w>=1
 sum_(n_i in actual nonunit interval rough) w^Omega(n_i) <= C_w Y_i/(log N)*(loglog N)^C_w,
 by largest prime extraction, elementary Chebyshev and rough Euler product, with constants independent of N. Use M(n)<=k^Omega(n) via ordered assignments, tau(n)<=2^Omega(n). For any fixed real lambda>1,
 sum_n M(n)^2 tau(n) lambda^Omega(n)
 <= sum_(actual ordered tuples) (2k lambda)^Omega(product)
 <= C_(k,lambda) X (log N)^(-k) (loglog N)^C_(k,lambda)
 using multiplicativity and R229 with a fixed integer >=2k lambda. This proves an actual weighted moment on the original fibre count, without assuming independence of ordered factors and allowing all original masks as positive restrictions.

Select n with Omega(n)>=L=ceil(D loglog(3N)), for fixed D>0. Taking lambda=2 yields
 A_tau(high Omega)<=C X (log N)^(-k-D log 2) (loglog N)^C,
and hence local original signed error <=C N (log N)^(-(k+D log 2)/2) (loglog N)^C + charged O_A(N/log^A N).
Choose D sufficiently large for any requested fixed precision, e.g. (k+D log 2)/2>A+1. This is an unconditional arbitrary fixed log payment of the selected high-prime-count tail on original high-shell local carrier; no prime-count approximation or unproved sign. Constants D and original chart/profile fixed before N. It includes possible high-combinatorial-multiplicity fibres. More directly for any fixed B>0, select M(n)>=(log N)^B. For fixed integer s>=1,
 A_tau(high M) <=(log N)^(-Bs) sum_n M(n)^(2+s) tau(n)
 <= C X (log N)^(-k-Bs) (loglog N)^C_(k,s),
 since M(n)^(2+s) tau(n)<=M(n)*(2 k^(1+s))^Omega(n) and same R229 weighted tuple moment. Taking s sufficiently large proves arbitrary fixed log accuracy for this true high-M subset for ANY fixed B>0. Both tail selections depend on n, so exact character interval aggregation remains compatible. M(n) can be the actual positive tuple count or its original product-block positive majorant, with tail selection corresponding to that chosen count; no count of arbitrary modified words. k=1 included (M(n)<=1 when one actual nonunit slot and units fixed); high M tail then empty. k=0 original n=1 handled separately. No assertion that either tail covers the full e=1 endpoint.

## B03 Remaining precise primitive correlation and no spurious global gain

On the complement of these tails actual Omega(n)<D loglog(3N) and M(n)<log^B N; exact original signed tuple aggregation remains, not a positive replacement. These constraints do not alone improve the full energy A_tau<=X log^-k N(loglog N)^C from R249: small multiplicity including M=1 is not cancellation, and the original k-slot rough density already produces that bound. In particular same-product sign audit B01 shows why a proof based solely on large number of signed assignments is insufficient on the low-M primitive endpoint. The exact outstanding object after all charged reductions is
 sum_(r=n~X actual) (r/phi(r)) sum_(chi primitive mod r) conjugate(chi(-N))
       sum_(g:n=r) (b_g/r) sum_(j in I_g^coarse) Z(j) chi(j),
with true original r selection, and possibly e>1 other disjoint moduli as R249. For e=1 retain actual signed b_g, actual owner and rho. Need a strict bound N/log^(17+reserve) N on original raw return, not just moment tails; no proof here. R249 general normalized local B<k/2 (max B<5.5) unchanged, no claim entire e>1 sector paid, no-free/multi-short/lower shells or all actual consumers covered. A successful next direction must use joint signed physical-product and complement coefficients or a genuinely compatible original medium estimate, rather than assume Möbius cancellation on an arbitrary restricted owner fibre. No new rank.

## Terminal

A01-A03 improve R249 nonunit effective-modulus completion via exact linear frequency support and elementary quadratic Gauss bound, with joint determinant-frequency count and original W3 return. B01 audits actual HB same-product sign, B02 pays high Omega/high tuple multiplicity at arbitrary fixed log precision in the direct local primitive route, B03 retains the low-multiplicity signed endpoint and acknowledges no new universal log exponent. Generic F041 maximum-scale/eight-field same-family provider and F043 dense strict-log-17/exhaustive raw hTail remain OPEN. Full87 prior record 27408/32768 not re-censused; construction_ready=false. No added external theorem/axiom, production Lean edit, compilation, kernel replay or formula acceptance. A/C/G19 untouched.
