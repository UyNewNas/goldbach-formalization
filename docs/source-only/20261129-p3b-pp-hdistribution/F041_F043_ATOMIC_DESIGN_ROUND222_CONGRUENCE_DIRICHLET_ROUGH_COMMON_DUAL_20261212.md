# R222 — original congruence-preserving W3 Dirichlet arcs and rough common-factor dual sieve

Baseline ba98c2a304ed23cc8858a1d71715fd01a0604c17 (R221), branch compared identical. DESIGN ONLY. Reuse literal frozen 1106 EN analytic-appendix.tex blob 7cf3bbb16cd8924565eb439e474e0674f04631da, R209–R221, R62 original one-free owner return (commit 71af904ec27fd734c553268cda48dc39e4004733). Preserve S1/S2, literal keep/tag/rho, hTail, four NumericGates/eight ClassicalInputs. No new external theorem, axiom, production Lean edits, compile, acceptance or actual rank census.

## A01 Entire zero-effective-phase W4 exception, now under the original gates

Use the original ana:W3-definition and ana:W4-definition. Write x=UV, B*=UR, C*=URS, W*=B*C* S^2=U^2 R^2 S^3 (B*C* here means Bstar times Cstar). D,C are actual b,c scales bounded by fixed multiples of Bstar,Cstar. Original F<=O(U/Q), H<=x^eps H0, H0=Q R^2 S^2/V, D0=Bstar^2 S/x, H0/S=(Q/U)D0. The original smooth g is bounded nonnegative; lambda'_s is bounded, omega_h is a fixed signed-interval indicator, independent of b,c,f,s. Original (b,c)=1 and s-unit masks retained. The phase a is nonzero polynomial-sized integer.

The actual exceptional terms c|a*f in the ORIGINAL positive W4 are bounded by x^eps D F S^2 H^2: for each fixed nonzero f there are at most tau(abs(a*f)) admissible c, and the inner sum is bounded by O(S H). No divisor count at zero. Substitute the ORIGINAL scales:
 W4_exc/W* <= x^eps F H^2/Cstar
 <= x^eps (Q/U) Cstar^3/x^2.
This is an actual additive positive W4 sector, not a post-beta-expansion pair sector.

For explicit gate algebra set n=log_x U, q=log_x Q, u=log_x S, v=log_x R, b=n+v. These are original upper rough-factor scales, with constants absorbed by selectable eps. The frozen first three gates imply
 q-n <= -sigma,
 2b+u <= 1-8sigma,
 2b+5u+q-n <= 2-15sigma - (7/32)log_x abs(a).
These follow from the original gates for Q1,Q2,Q3 since S<=O(Q2),R<=O(Q3), Q=Q1 on the original small-factor block. Since abs(a)>=1, the last term can be dropped. The exponent of (Q/U) Cstar^3 is exactly
 3b+3u+(q-n)
 = (9/8)(2b+u)+(3/8)(2b+5u+q-n)+(5/8)(q-n).
Hence it is <=15/8-(61/4)sigma (up to selectable losses). Consequently
 W4_exc <= x^eps W* x^(-1/8-(61/4)sigma).
In particular the weaker displayed x^(-1/8+eps) holds uniformly under the frozen gates, not just on R221 nominal scales. If abs(a)>=c0*x as in the original medium proposition, the bound gains another 21/256 in the exponent, with fixed c0 absorbed. No need for a separate phase-size assumption. Original h1*s1=h2*s2 diagonal after expansion is a different notion; do not double-pay it as if it were this exceptional c sector. This argument alone does not establish general nonexceptional W4 or the locked spectral polynomial.

## A02 Fixed original interval kernel and adaptive near-residue estimate in W4

For c not dividing a*f and original b unit c, put t=a*f*inv(b) mod c, nonzero. For original unit s, r_s is the centered residue t*inv(s) mod c (choose a single representative at an even endpoint). Then r_s!=0. Since omega_h is a single fixed integer interval indicator with at most O(H) terms (or a fixed sign times such an indicator), the elementary geometric sum gives
 |D_h(r_s/c)|=|sum_h omega_h e(h*r_s/c)| <= O(min(H,c/abs(r_s))).
If separate positive and negative h intervals are both needed, split the original inner vector by triangle/Minkowski at fixed constant cost; no arbitrary h-weight claim.

For a real 1<=L<=O(S) (larger L also gives the same upper count), select actual inner s with 0<abs(r_s)<=Lc/S. As R221, r_s*s=t mod c and 0<abs(r_s*s)<=O(Lc); at most O(1+L) nonzero possible signed integers r_s*s on the congruence, each with divisor-subpower factor choices. Thus the selected original inner sum <=x^eps H(1+L) pointwise. Keep all original masks. In W4 it gives
 W4_near <= x^eps D C F H^2 (1+L)^2.
For a nonempty harmonic/f block H,F>=1 up to fixed dyadic constants, take L4=(S/(H sqrt(F)))x^(-2sigma). Original H sqrt(F)/S<=x^eps D0 sqrt(Q/U)<=x^(-17sigma/2+eps), hence L4>=1 eventually with selectable eps. Then W4_near<=x^eps W* x^(-4sigma). This adaptive cutoff can be used on actual scales instead of only R221's fixed x^(6sigma). No claim the far residue inner vector is controlled.

## A03 Preserve actual W3 congruence; enlarged near arc and full absolute envelope

Do not remove the original congruence n1=n2 mod d*f in ana:W3-definition, where lowercase d is the actual original small-factor block integer, distinct from the actual W4 b scale D. At this stage f is a nonzero signed integer with abs(f)<=2U/(d*q0), q0~Q>=1. On any actual dyadic F block, the number of (f,n1,n2) is at most
 O(sum_(abs(f)~F) [U^2/(d*abs(f))+U]) <= O(U^2/d+UF) <= O(U^2/d).
Indeed F<=O(U/(d*q0)) and both signs cost a fixed factor. Retain all original unit masks; r1,r2,s2 have O(R^2 S) choices. Thus there are O(W*/(d S^2)) original outer tuples on each block. Use b=n2*r1,c=n1*r2*s2 inside the ORIGINAL squared inner sum; no multiplicity enlargement or loss of congruence is needed for the pointwise A02 inner estimate. For the actual nonexceptional W3 near component,
 W3_near <= x^eps (W*/d) H^2 (1+L)^2/S^2.
Take L3=(S/H)x^(-2sigma), which is >=1 eventually because H/S<=x^(-9sigma+eps). Obtain
 W3_near <= x^eps (W*/d) x^(-4sigma).
The relative increase L3/L4=sqrt(F) on the same actual block is genuine; it comes from the original integer congruence count, not an assumed independence of masks. Minkowski applies in the original weighted nonnegative W3 square, and restores the exact original near/far vector split. Sum dyadic blocks at selectable subpower cost. This is an alternative valid local estimate on the original E2 path via W3, BEFORE the W4 enlargement, not a proof of the locked F041 spectral polynomial or the missing S01–S08 proof terms. The near component is paid with more than the required original square-root return reserve, using d>=1. Do not multiply its saving with a separate W4 estimate of the same terms.

For completeness there is a pointwise full nonexceptional envelope using the same original interval kernel. For each dyadic absolute residue shell R0<=abs(r_s)<2R0 with R0>=1, the number of actual s is <=x^eps(1+S R0/c), by factor counting the nonzero integer r_s*s. For all abs(r_s)<c/S (including if c/S<1, when there are none), the count is x^eps and inner size <=x^eps H. For abs(r_s)>=max(1,c/S), geometric bound c/R0 times the count gives <=x^eps S (since S R0/c>=1). Sum O(log x) shells, and original H<=S, to get full pointwise nonexceptional inner bound <=x^eps S. This holds with arbitrary actual bounded lambda'_s, but uses the exact fixed interval h weights. Thus
 W4_nonexceptional <= x^eps DC F S^2,
 W3_nonexceptional <= x^eps W*/d
 per actual dyadic f block, the latter eliminating the F loss by the original congruence. In particular all W4 actual blocks satisfying DC F <= Bstar*Cstar*x^(-2sigma) are paid with the required W4 reserve, together with A01 on the exceptional c sector. This is an explicit sufficient gate on actual b,c,f scales, not a census. The full W3 absolute envelope has no uniform strict power reserve at d=1. For the far residue complement, the absolute dyadic count times Dirichlet bound still has size S per shell; this calculation does not give a strict gain, and does not prove the true signed inner sum cannot be smaller. Need genuine signed cancellation in the actual far inner vector or an original spectral provider. No general F041 closure.

## B01 Exact high-dual common-divisor sector on actual switched coefficients

Use R217 B01–B04 and R218 B03 exactly: original one-free rectangle with literal rho(q), |rho|<=1, positive fixed Brun divisor c=N^o(1), n~X<=O(N^.5), positive free interval v<=O(B), X B<=O(N), original own-unit/target-unit masks, original owner, roughness and Abel return gates. On the original high shell Q>=N^.5977 up to fixed factors, Q<=O(N^.6), switch at d0=gcd(cn,N), m'=cn/d0, N'=N/d0 and t'=t/d0. Keep d0 distinct from all common divisors used below. For m'>1, group reduced frequencies b/r with r|m', r>1, b unit r, and dyadic r~R with N^.49<=R<=N^(.5+o(1)). After R217 exact moving interval log separation, for any fixed d0, sign and twist retain the SAME actual grouped coefficient A_(b/r), with m'~M0=cX/d0, actual K<=N^(1+o(1))/(d0 Q). Thus K/R<=N^(-.0877+o(1)); no large-t problem in this shell. Original q weight incorporates the q-only unit-modulus cutoff twist. The original principal mean correction stays as in R217.

Fix an integer j>=1. Let E_j=sum_(r~R,j|r,b unit)|A_(b/r)|^2. Retain actual m' support and original bounded coefficients. R217 coefficient-norm proof (also R218 B03 support-count refinement) gives the following stronger restriction:
 E_j <= N^eps K(1+K/R)/j.
Proof: for fixed r~R the number of m'~M0 divisible by r is O(M0/R). For each such m', the short Fourier sum norm over b unit r is O(K(R+K)), including its subtracted unit average, by finite orthogonality as in R217. If j|r and r|m', necessarily j|m'. The actual number of (m',r) in this restricted count is <=N^eps M0/j because at most O(M0/j) positive multiples of j lie in the dyadic m' interval (without an additive floor on a nonempty carrier), and each has divisor-subpower many r. Cauchy over m' at fixed b/r and the original 1/m' normalization give E_j<=N^eps (M0/R)*(M0/j)*K(R+K)/M0^2. This is the asserted bound. Empty carriers zero. No claim of actual coefficient sparsity beyond this proved divisibility restriction.

## B02 Divide BOTH q and r before the additive spacing bound

On the actual Fourier pairing of the separated switched rectangle, define
 F_j=sum_(q~Q,j|q) rho_twist(q) sum_(r~R,j|r,b unit r) A_(b/r) e(b q/r).
This is a true signed sector (a product of two divisibility indicators on original Fourier variables), not a pair moment of two different q. Write q=j*q', r=j*r'. Then e(bq/r)=e(b q'/r'). Each b reduced mod r' remains a unit mod r' (r'=1 is the single constant frequency). For each fixed r' and reduced numerator modulo r', at most j original b mod j*r' reduce to it. Group their ACTUAL coefficients by exact rational frequency after reduction, calling them A'_v. Distinct reduced rational frequencies with denominators r' in the new dyadic range are distinct except the r'=1 constant, grouped once. Finite Cauchy on the lifts yields
 sum_v |A'_v|^2 <= j E_j <= N^eps K(1+K/R).
The original q' interval has length O(Q/j), nonempty implies j<=O(Q), and original weights rho_twist(j*q') remain bounded by 1; no physical weight sparsity premise. Apply R217's elementary spacing inequality to these new frequencies with denominator O(R/j). If a constant frequency occurs, include it; separation with all other fractions remains >=c/(max(1,R/j)^2), and if r'=1 only the same bound works. Nonempty r' implies R/j is bounded below by a fixed constant. Cauchy over the original q' weight and positive spacing enlargement now give
 |F_j|^2 <= N^eps (Q/j) [Q/j+(R/j)^2] K(1+K/R).
Since K/R is small in the current high dual range, use the square-root sum bound
 |F_j| <= N^eps sqrt(K) [Q/j + R sqrt(Q)/j^(3/2)].
This is a simultaneous gain in q support, denominator scale and actual coefficient energy on the SAME arithmetic sector, proved separately; not a multiplication of two unrelated inequalities.

## B03 Pay all common ROUGH prime factors, without assuming global sparsity or full convolution

Fix a positive constant eta>0, before N, and for each actual q let q_rough denote its factor composed of primes >=N^eta (prime powers allowed, only its distinct prime factors matter). Select the exact switched Fourier sector in which r and q share at least one prime >=N^eta. Its indicator is exactly
 1_(gcd(r,q_rough)>1) = -sum_(j|gcd(r,q_rough),j>1) mu(j).
To apply B02, sum over squarefree j all of whose prime factors are >=N^eta and j divides BOTH r and q. The rough-prime condition on j depends only on j,N, not the remaining variables, so no extra q/r coupling is introduced. All such j>1 satisfy j>=N^eta; finite inclusion-exclusion is exact also for nonsquarefree q. Signed sums over j may be bounded by triangle, enlarging their positive bounds to all integers j>=N^eta, j<=O(min(Q,R)), with
 sum 1/j=O(log N), sum 1/j^(3/2)=O(N^(-eta/2)).
Hence on the original high dual shell
 |F_shared_rough| <= N^eps [Q sqrt(K) + R sqrt(QK) N^(-eta/2)]
 <= N^eps [N^(.8) + N^(1-eta/2)]
 using Q<=N^.6, K<=N^(1+o(1))/Q and R<=N^(.5+o(1)). For fixed eta>0 this is a strict power saving (choose selectable eps small relative to min(.2,eta/2)); no uniform eta->0 claim. Restore all actual dyadic shells, d0|N classes, sign and R217 exact log cutoff separation at subpower cost. Selections depend only on q,r, not the log twist, so commute with exact decomposition. This is a bound for a genuine signed ADDITIVE sector of the switched Fourier deviation, not a statement that nonunit q contributes to the original arithmetic congruence (the full D_(m',t') vanishes on nonunit q only AFTER its Fourier sectors are summed).

In particular on R221's selected historical cluster all physical prime factors are >=N^t0 for fixed t0>0, including the repeated-product auxiliary convolution. Apply eta=t0. Then the ENTIRE high dual Fourier part with gcd(q,r)>1 is paid, uniformly for all actual grouped A, both large and small coefficients. The same result applies on the original frozen physical carrier to its shared-rough sector if the actual original rough cutoff has a fixed positive exponent eta; small-prime attachments remain in the complementary sector. No claim that every original q is rough or that the original complete weight is power-sparse. On the cluster, it permits an exact disjoint high-dual dispatch: first pay gcd(q,r)>1 by B03, then work on gcd(q,r)=1. R221's auxiliary repeated-product discrepancy is charged once at the original full rectangle level if using that auxiliary convolution; B03 also works directly on literal original cluster weights, without any convolution assumption.

Important compatibility: R221 B03 pointwise T(b/r) estimate was for the full convolution on a shell, not a q,r-dependent deletion. For the coprime complement it can be recovered separately by exact Mobius on gcd(q,r) with j|r; since each cluster prime is >=N^t0, these are actual subpower many divisors at fixed r. To see the uniform bilinear bound on the coprime version even more directly, on the auxiliary cluster q=u v, gcd(q,r)=1 iff gcd(u,r)=gcd(v,r)=1. These are independent masks in the two actual factors for FIXED r, and retain bounded coefficients, so R221 B03 orthogonality applies unchanged. Thus the previous large-dual-A payment can be used on the new exact coprime complement in the auxiliary cluster, without illegal arbitrary deletion. The remaining high dual small-A coprime sector still needs a genuine signed joint estimate. Neither B03 nor the R221 bilinear pointwise estimate bounds that general complement. Small physical shells, lower dual conductors and strict sub-sqrt source scales retain prior dispatch. No endpoint/full hTail or row coverage claim.

## Terminal

A01 pays original W4 zero-effective-phase exceptional c sector uniformly under the frozen gates, strengthening R221's nominal example. A02–A03 use the actual fixed h interval, adaptive near-residue cutoffs and the exact W3 congruence before W4 enlargement to increase the paid near arc; derive a complete absolute nonexceptional envelope with no F loss in W3 but no generic strict reserve. B01–B03 prove a divisibility-sensitive actual grouped dual energy and a genuine signed high-dual shared-rough-factor estimate, even on dense original weights; the cluster high-dual nonunit part is now paid without touching the coprime small-A core. The generic far W4/W3 and F043 coprime high-dual dense endpoint/no-free consumers remain OPEN; no S01–S08 same-family terms, full raw hTail or exhaustive consumers, no new complete Full87 rank. Full87 paid ranks unchanged 27408/32768; construction_ready=false. No new external theorem/axiom, production Lean edit, compilation, kernel replay or acceptance. A/C/G19 untouched.
