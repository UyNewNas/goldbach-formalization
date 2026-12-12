# R223 — divisibility-restricted Dirichlet inner vectors and imprimitive character conductor payment

Baseline 891e85f02703d39450085fa816d9e2db1fc9b88a (R222), branch compared identical. DESIGN ONLY. Reuse frozen 1106 EN analytic-appendix.tex blob 7cf3bbb16cd8924565eb439e474e0674f04631da, R217 B01-B04 exact switched rectangle, R218 original upper consumer, R221 actual cluster, R222 true W3 and shared rough Fourier sector. Literal keep/tag/rho, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs unchanged. All new estimates elementary; no new external theorem or axiom, production Lean edits, compile or acceptance. No occupied census.

## A01 Entire nonexceptional inner vector restricted to multiples of a divisor

Original W4 and W3 are as in R222 A01-A03 and frozen ana:W3-definition/ana:W4-definition. x=UV, Bstar=UR,Cstar=URS,Wstar=Bstar*Cstar*S^2. D,C are actual b,c scales <=O(Bstar),O(Cstar). Original fixed signed-interval h indicator omega_h, original bounded lambda'_s, actual b,c unit and s unit mod a*c. Original H<=S, more precisely H/S<=x^(-9sigma+eps), H sqrt(F)/S<=x^(-17sigma/2+eps) from R221 and original F,H scales. Treat c|a*f exception by R222 A01, so in the following t=a*f*inv(b) mod c is nonzero. Define r_s centered residue t*inv(s) mod c. Then r_s!=0, and exact geometric sum gives |D_H(r_s/c)|<=O(min(H,c/abs(r_s))). If two h signs need separate fixed intervals, sum the two bounds.

For fixed positive integer g, consider any subset of the actual inner s with g|s. Write s=g*u, u~S/g. If nonempty then S/g>=constant and (g,c)=1 by original s-unit mask. Put M=S/g. Then r_s*u=t*inv(g) mod c, a NONZERO residue. For abs(r_s)~A, with A>=1 centered, the integer r_s*u has absolute size O(AM), lies in a single nonzero residue class mod c, and is itself nonzero. There are O(1+AM/c) such signed integers; each gives at most x^eps divisor choices for u (and r_s), hence the selected count <=x^eps (1+AM/c). In the entire region 0<abs(r_s)<c/M (if nonempty), the same direct count gives O(x^eps) selected u, so its absolute Dirichlet sum <=x^eps H. On dyadic abs(r_s)>=max(1,c/M), the geometric bound c/A times the count gives <=x^eps M per shell, because AM/c>=constant. The number of shells is O(log x), absorbed in selectable eps. Thus on ANY actual subset of multiples of g, including its intersection with the original far-residue arc,
 sum_(s selected,g|s)|D_H(r_s/c)| <= x^eps (H+S/g).
No assumption H<=S/g is needed. Original s mask and lambda'_s magnitudes retained, no completion in c or b, no assumption of uniform phase distribution or arbitrary h weights.

## A02 Actual large gcd(s,bf) inner component and return

For each original outer tuple b,c,f, select the genuine inner s terms with gcd(s,abs(b*f))>=G. Both b and f nonzero integers of polynomial size. Each such s has an actual exact gcd g|abs(b*f), g>=G. Apply A01 to that subset and sum over the divisors of the fixed nonzero integer abs(b*f), with selectable divisor loss; only g coprime to c can have nonempty support. Thus the actual selected complex inner sum is pointwise <=x^eps (H+S/G). The selection depends on the original outer variables and s but not h. It is an exact inner-vector split on the original nonexceptional W3 or W4, not a selection of beta coefficient pairs after Cauchy. It can be applied just to the far complement of R222 near arc, with the same absolute bound.

R222 original congruence n1=n2 mod d*f and 0<abs(f)<=2U/(d*q0), q0~Q>=1, give <=O(U^2/d) choices (f,n1,n2) on an actual dyadic F block, and with r1,r2,s2 <=O(Wstar/(d S^2)) original outer tuples. Lowercase d is actual original small-factor integer, not W4 b scale D. Keep all original masks. Therefore
 W3_large_gcd <= x^eps Wstar/d * (H/S+1/G)^2.
For G=x^(2sigma), H/S<=x^(-9sigma+eps) gives W3_large_gcd<=x^eps Wstar/d*x^(-4sigma). This fits the original E2 square-root return and fixed phase/normalization costs as in R222. Exact disjoint near/far and large/small gcd inner partitions restored by Minkowski in original nonnegative W3 vector norm; the original exceptional c|a*f sector is paid separately, no overlap counted twice. No arbitrary change to W3, no extra f loss. On W4 the corresponding bound is
 W4_large_gcd <= x^eps D C F (H+S/G)^2.
For actual G>=sqrt(F)*x^(2sigma), original H sqrt(F)/S<=x^(-17sigma/2+eps) and DC<=O(Bstar*Cstar) yield W4_large_gcd<=x^eps Wstar*x^(-4sigma). If G exceeds possible gcd support this is empty. These are explicit local dispatch gates, not a claim that all far s have large gcd. In particular s may be coprime to b*f; original far small-gcd inner vector and locked F041 spectral polynomial/S01-S08 remain open. Do not multiply these local gains by R219 bounds on different signed beta arrays.

## B01 Exact multiplicative character decomposition of the coprime high-dual sector

Retain precisely R217 original one-free rectangle and its original owner/rough/Brun/Abel prerequisites: actual rho(q), |rho|<=1, fixed positive c=N^o(1), original unit masks and gcd(N,q)=1, n~X<=O(N^.5), positive free interval v<=O(B) and X B<=O(N). On a high physical shell N^.5977<=Q<=O(N^.6) up to constants and high reduced dual shell N^.49<=R<=N^(.5+o(1)), switch at d0=gcd(cn,N), m'=cn/d0, N'=N/d0, t'=t/d0. For fixed d0, m'~M0=cX/d0 injective from n, (N',m')=1. m'=1 paid by R217. The actual switched t' nonzero units mod m' have |t'|<=K<=N^(1+o(1))/(d0 Q) on nonempty carriers. For each fixed sign and exact log Fourier cutoff twist (R217 B03), use original bounded m'-only coefficient a'_m', t'-only weight w_t, q-only original rho_twist(q), all bounded up to selectable subpower. The exact switched primitive mean correction remains R217 B01; no new physical mean.

The R217 Fourier term for fixed m',t',r|m', r>1, on the actual selected q with (q,r)=1 is
 (1/m') sum_(b mod r unit) e_r(bq) [e_r(N'*b*inv(t'))-mu(r)/phi(r)]
 = (1/m') [c_r(q*t'+N')-mu(r)^2/phi(r)].
Indeed multiplication by unit t' preserves the Ramanujan sum, and c_r(q)=mu(r) for q unit r. This equality sums ALL primitive numerators b at the stated r before the new decomposition. It is on the genuine additive coprime sector of R222, not an assertion that q is unit m' in every separate Fourier term; unit q mod m' is recovered by original full sum. All actual t' retain (t',m')=1.

For a Dirichlet character chi modulo r (on its finite unit group), define tau_r(chi)=sum_(b mod r unit) chi(b)e_r(b). By elementary finite character orthogonality, the multiplicative Fourier coefficient of x->c_r(x+N') on units is
 (1/phi(r)) sum_(x unit) c_r(x+N') overline(chi(x))
 = overline(chi(-N')) |tau_r(chi)|^2/phi(r).
Proof: expand c_r, exchange the two finite sums, substitute bx for x in inner sum; obtain tau_r(overline chi)*tau_r(chi)*overline chi(N')/phi(r), and tau_r(overline chi)=chi(-1) overline(tau_r(chi)). For principal chi, tau_r=mu(r) by elementary Mobius, so its coefficient is exactly mu(r)^2/phi(r) and cancels the original subtraction. Thus the exact coprime dual block is a sum of NONPRINCIPAL character products of a q sum and a t' sum, with weights overline chi(-N')|tau_r(chi)|^2/(m' phi(r)). This uses only finite abelian-group character orthogonality, not an external character-sum estimate.

## B02 Elementary effective Gauss conductor bound and joint energy estimate

Let chi modulo r be induced by a primitive character chi0 of conductor l|r (l=1 is principal, already canceled). Write s0 for the squarefree product of primes of r absent from l. On units mod l, enforce original extra r-unit mask using sum_(j|s0,j|b) mu(j). In tau_r(chi) substitute b=j*u in each term, j unit l, u modulo r/j. Then the complete sum over u is chi0(j) sum_(u mod r/j) chi0(u)e_(r/j)(u). Group by u mod l; the additive lift sum vanishes unless r/j=l, in which case the sum is chi0(j) tau_l(chi0). Hence tau_r(chi) is zero unless r/l is squarefree and coprime to l; in that case its magnitude is |tau_l(chi0)|. The bound |tau_l(chi0)|^2<=l follows directly from additive Parseval on mod l: sum over ALL additive frequencies of its squared transform is l*phi(l), and the phi(l) unit frequencies all have the same magnitude. This suffices; no primitive Gauss lower bound is needed. Therefore |tau_r(chi)|^2<=l with exact original extra unit masks. No new external Gauss-sum theorem.

For fixed m',r,l and fixed separated twist, write the actual two character sums as
 T_chi=sum_(1<=abs(t')<=K,(t',m')=1, fixed sign) w_t chi(t'),
 Q_chi=sum_(q in actual shell,(q,r)=1) rho_twist(q) chi(q).
For the characters modulo r of conductor l, their restrictions on these unit arguments are primitive characters modulo l. Enlarge only the positive sum of squared magnitudes to all characters mod l (retain the original t',q masks in each sum). Finite multiplicative orthogonality groups the integer t',q by residue mod l; each residue has O(1+K/l) or O(1+Q/l) terms. Thus
 sum_chi |T_chi|^2 <= N^eps K(l+K),
 sum_chi |Q_chi|^2 <= N^eps Q(l+Q).
These bounds require no periodicity or multiplicative structure of the original weights. Apply Cauchy with the conductor l Gauss bound, phi(r)^(-1)<=N^eps/R, and m'~M0. The total absolute upper bound for the original signed character sum at fixed m',r,l is
 N^eps l/(M0 R) * sqrt(K(l+K) Q(l+Q)).
For fixed r there are O(M0/R) possible actual m' multiples (empty blocks trivial), since m'>0 dyadic and r|m'. Thus after summing these original m' at that r, the bound is
 N^eps l/R^2 * sqrt(K(l+K) Q(l+Q)).
No artificial independence of m'-dependent t-unit masks: Cauchy was performed before summation over m'. All original d0 classes, signs and exact cutoff separation are restored by subpower losses.

## B03 Strict payment of all small effective CHARACTER conductors in high reduced dual coprime block

Select the nonprincipal characters of conductor l<=L0 in B01's exact expansion, for any 1<=L0<=O(R). These are disjoint additive character terms. Since each r~R has N^eps possible l|r, there are O(R) actual r, and R<=N^(.5+o(1))<Q in this high physical shell, B02 gives
 |F_character_l<=L0| <= N^eps * (Q L0/R) sqrt(K(L0+K)).
This pays the whole selected signed part even for dense physical rho and dense short support, no high-dual-A size condition. The fact that q twist depends on the exact moving cutoff is harmless; every uniform estimate is for each such twist before its summable restoration. In particular if L0=R*N^(-.04), empty when L0<1, split the square-root bound into sqrt(K L0) and K. Using K<=N^(1+o(1))/Q and Q<=N^.6,R<=N^(.5+o(1)),
 Q K L0/R <= N^(.96+o(1)),
 Q sqrt(K) L0^(3/2)/R <= N^(.5+.3+.25-.06+o(1))=N^(.99+o(1)).
Hence
 |F_character_l<=R*N^(-.04)| <= N^(.99+eps).
An alternative uniform absolute threshold L0=N^.455 (on the stated high R>=N^.49) gives exponent <=.9925+eps, from .5+.3+1.5*.455-.49 and the second bound 1+.455-.49=.965. Either is an independent valid sufficient payment. The character conductor l is NOT the reduced additive denominator r. All characters of l=1 canceled exactly; the nonprincipal primitive and near-primitive l>R*N^(-.04) terms remain. On prime r all nonprincipal characters have l=r, hence the new low-character-conductor sector may be empty. No claim of occupancy of this sector or of coverage of all actual remaining high dual consumers.

The result is compatible with R222 shared-rough sector because B01 starts on the exact coprime q,r complement. For the historical cluster all prime factors >=N^t0, so that preceding sector is fully paid in its high dual range. On the general physical support, shared small primes not covered by R222 are not assumed paid here. Do not combine R221 large-A cutoff as a disjoint filter with B01 without a new proof: its numerator-dependent deletion interrupts the full b orthogonality in B01. This is an alternative decomposition of the coprime sector, and no multiplication of independent savings is justified. R217 exact strict sub-square-root scales, lower dual conductors and original owner/mean return remain unchanged. Need genuine nonprincipal high-effective-conductor character correlation and exhaustive actual one-free/no-free row dispatch. No claim of complete hTail.

## Terminal

A01-A02 give elementary complete-residue Dirichlet estimates on true divisible inner s, paying far large-gcd components of original W3 and explicit W4 gate. B01-B03 give exact multiplicative-character decomposition on the true coprime high-dual sector, exact principal cancellation, elementary induced Gauss conductor bound and joint character moment payment for l<=R*N^(-.04) (or absolute l<=N^.455). No new external theorem or axiom. Generic far small-gcd W3/W4, primitive/near-primitive high-dual character correlation, remaining nonunit/one-free/no-free actual consumers, S01-S08 and raw hTail remain OPEN. No new complete rank or acceptance: Full87 paid ranks unchanged 27408/32768, construction_ready=false. No production Lean edit, compile, kernel replay; A/C/G19 untouched.
