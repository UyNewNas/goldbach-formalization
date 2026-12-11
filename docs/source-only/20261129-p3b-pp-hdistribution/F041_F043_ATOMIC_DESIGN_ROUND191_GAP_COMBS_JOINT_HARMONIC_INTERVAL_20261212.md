# R191 — off-grid mixed-slot combs and joint high-harmonic interval mean

Baseline fe00583c2e437209182a7a2ea04c26f34d7636ed (R190), branch comparison identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem, axiom, Lean edit or acceptance.

## A01 Signed completion away from the actual local Fourier grid

Retain R177–R190 primitive common-slot carrier ell=p*q with distinct odd primes, b,b'~D, b!=b', all original primitive unit hypotheses, original fixed outer data and xi, actual reciprocal real phases and separated bounded b coefficients. Work on the exact mixed term C_p^0 J_q (or its J_q^o version after R188's principal removal); the symmetric term follows by exchanging p,q. The true extension by zero to the physical rectangle is C_p^0 M_p J_q^*, with M_p(k,y)=1_{p does not divide k*y}. R178 supplies normalized two-coordinate Fourier coefficient bound O(1/q) for J_q^*, uniform in the original parameters. The same bound holds after the principal removal, since R188 gives |m_q|<=C q^-3 and the physical mask has bounded normalized Fourier coefficients. The constant C_p^0 satisfies the exact bound C(1_{b^2=b'^2 mod p}+1/p); its actual weighted gcd sum over distinct pairs is <=x^eps D^2/p by R178/R180.

Let alpha,omega be the actual REAL b-only pair lane frequencies, including both reciprocal phase differences, as in R174/R179. Suppose the y-frequency lies in a gap of the q-grid, in the precise sense ||q*omega||>=rho0, where 0<rho0<=1/2 is a fixed positive constant (not the original sieve coefficient rho). In the q-Fourier expansion the distances of omega+s/q to integers are bounded below by rho0/q, and sorting distances on the q-grid gives
 sum_{s mod q}|sum_{y in J} e((omega+s/q)y)| <= C q (log(2q)+1/rho0).
This holds for every integer interval J of O(Y) points regardless of Y. In particular it does not rely on a small q-axis coefficient or on the real phase being close to zero. In the physical p-mask expansion its zero frequency has magnitude <=1 and nonzero frequencies magnitude 1/p, separately in each coordinate. For the y-coordinate p-frequency zero use the displayed gap bound. For nonzero p-frequency, all combined q and p frequencies are distinct points of the ell-grid, each weighted by 1/p. Sorting distances on that grid gives an upper bound C (Y+ell)log(2ell)/p. For the k-coordinate no gap restriction is imposed; the corresponding envelope is C [K+q+(K+ell)/p] log(2ell), by separating p-frequency zero from the full grid as in R178.

Inserting the same true q-coefficient bound O(1/q) and multiplying the two geometric envelopes arising from this one exact two-dimensional Fourier expansion gives the signed rectangle estimate for each selected lane:
 |sum_{k,y} M_p J_q^*(k,y) e(alpha*k+omega*y)|
 <= C log^2(2ell)/q * [K+q+(K+ell)/p] * [q/rho0+(Y+ell)/p].
The physical mask has been restored exactly; an arbitrary additional b-dependent physical mask is not allowed in this signed completion. The y-grid gap is an actual physical frequency condition, not the R181 translated comb centered on the original pair phase. Unlike R179's generic translated comb, it avoids the full Y cost when Y is much larger than q.

## A02 Entire gap-centered combs with wider actual frequency windows

For each actual b,b' choose a real center omega0 with ||q*omega0||>=1/3, e.g. omega0=1/(2q). The center may depend on the pair and fixed outer data, but not physical k,y. Choose 0<W<=1/(12q) and select all or any subset of the actual b-only lanes satisfying
 ||q*(omega-omega0)||<=q W,
with no restriction on alpha. Every selected lane then satisfies ||q*omega||>=1/4 by the circular triangle inequality. These are q disjoint narrow intervals centered in the gaps between the q-grid resonances. Apply R179's actual grid permutation count: Q0=bb'/g, gcd(q,Q0)=1, multiplying the inverse numerator by q permutes the true Q0-grid. At most C(1+Q0 q W) grid points are selected; each has multiplicity <=g by the exact inverse-residue fiber count. Hence at most C(g+D^2 q W) actual lanes per pair. The original real phase remains in the frequency omega; no bound on X or Z is required.

Use A01 with rho0=1/4 on each selected actual lane, normalized lane coefficient <=C/D, and the genuine weighted count sum g|C_p^0|<=x^eps D^2/p (also bounds sum |C_p^0|). Divide by D^2 KY. This gives
 |E_gap_comb| <= x^eps (1+D^2 q W)/(D*p*q*K*Y)
  * [K+q+(K+ell)/p] * [q+(Y+ell)/p].
All factors refer to the same selected lanes and physical rectangle. This is a genuine signed bound, not the product of two independent gains.

On the nominal D_exp=.401955995,p_exp=q_exp=.196084005,ell_exp=.392168010,K_exp=.196184005 or .216184005,Y_exp=.392124005, the brackets are O(K),O(q), respectively. With W=c/q^2 (fixed c>0, admissible eventually), the bound is
 x^eps [1/(D*p*Y)+D/(ell*Y)].
The limiting energy exponent is -.382336020; strict local reserve .000050015 over .382286005 before selectable losses. This covers q noncentral gap-centered intervals of width comparable to x^(-.392168010), compared with R179's generic narrow comb example W=x^(-.59), though they are different selected centers and one cannot claim arbitrary translated combs of this width are paid. R178's zero-centered strip uses a different small-axis mechanism; in one exact partition take the present selection minus any already selected lanes, or use this as an alternative payment. The exact bound is uniform on such subsets and actual pair subsets. The full dense complement is still not paid: taking enough different gap combs to cover a positive fraction of the circle by triangle loses the reserve. This is a mixed-slot result only; it does not establish the same saving on the double residual when Y is comparable to ell. Other original scales, nonprimitive branches and W4/G3/A10/A14/A19/A21 remain open.

## B01 Joint conductor and harmonic interval second moment without reciprocal phase variation

Retain R189–R190 exact centered additive surrogate of the actual Full87 primitive shell d~Q, N=2^D0>4, fixed k0=32768 and r=27409..32768, actual squarefree cluster conductors with literal bounded w(d)=d*lambda_d. The uniform replacement error O_r(N^(1-t1)) on the verified actual odd short support is already proved in R189/R190; count it once. On one actual R176 rough grouped prefix rectangle let a_x be the true d-independent short coefficient supported on positive odd x in [c A,C A], and b_y the true long coefficient on O(B) positive integers, with AB<=C N, E_a=sum|a_x|^2<=C A, E_b=sum|b_y|^2<=C B. The short group contains an odd prime, excluding xy=N throughout the enlarged long interval. Assume C A<Q (true on the indicated nominal short boxes). All actual d are odd, hence N a unit mod d.

For ANY integer interval I_h containing at most H>=1 consecutive harmonics, at any location, define S_d(h)=sum_{x,(x,d)=1} a_x e(-h*N*inv(x)/d). For the nonnegative sum of |S_d(h)|^2 we may enlarge the actual h-unit restriction and the d-dependent centered-representative restriction to the full I_h on every actual d. We do not need to enlarge d to all integers. Expand the square on this product of intervals and actual conductor set. The diagonal contributes <=C Q H E_a.

For each distinct pair x,x' in the actual support, the inner h-phase frequency equals r_d/d mod one, where r_d is a centered integer residue satisfying
 r_d*x*x' = N*(x-x') mod d
(up to reversing both signs, irrelevant to the estimate), on d with gcd(xx',d)=1. Because 0<|x-x'|<d and N is a unit, r_d is nonzero. Also |r_d|<=d/2<=C Q. For each fixed nonzero integer r in this range the actual d with r_d=r divide
 Z_r = r*x*x' - N*(x-x').
The integer Z_r is NONZERO. Indeed if it vanished, write x=g*u,x'=g*v with gcd(u,v)=1. Then g*u*v divides N*(u-v), forcing uv|N because gcd(uv,u-v)=1. Since u,v are odd and N a power of two, u=v=1, contradicting x!=x'. This is precisely where actual odd support matters. All these integers have polynomial size in N, from x,x'<=C A, Q<=N^.5978. Thus for each r the number of actual d is <=tau(|Z_r|)<=N^eps by the elementary divisor bound. This remains valid even if actual conductors were further restricted by a fixed whole-conductor subset. No coprimality condition on x and h is used.

The exact h-geometric sum on I_h has absolute value <=C min(H,d/|r_d|). Its bound is independent of the interval location, so in particular it applies to dense high harmonics without the R189 reciprocal real-phase variation factor. For each actual x!=x' sum over d with gcd(xx',d)=1 and group by r_d:
 |sum_d sum_{h in I_h} e(h*r_d/d)|
 <= N^eps sum_{1<=|r|<=C Q} min(H,C Q/|r|)
 <= N^eps Q.
The last bound absorbs the harmonic logarithm into selectable eps. Finite Schur on the expanded Hermitian matrix indexed by the actual short support (at most C A indices) gives the new actual joint estimate
 sum_{d~Q} sum_{h in I_h,(h,d)=1, centered h mod d} |S_d(h)|^2
 <= N^eps Q(H+A) E_a.
This is uniform in the location of I_h and does not require any A|h|N<=Q^2 gate. The proof uses the fixed target N in the actual integer divisibility equation, not an average over auxiliary targets or an assumed distribution of inverse residues. The actual centered selection can be any subset of the indicated harmonics since the sum of squares is nonnegative; this does not license a short coefficient depending on h inside the enlarged square. The result is diagonal-order for H>=A, including high h intervals, even when R189's individual-h reciprocal real variation bound is insufficient.

## B02 Return to the original discrepancy on an actual high harmonic interval

The exact selected harmonic contribution of the centered surrogate on I_h is
 E_I=sum_{d~Q} w(d)/d sum_{h in I_h, unit, centered} S_d(h) B(h/d),
 B(t)=sum_y b_y e(t*y).
The original short and long coefficients are retained. By actual reduced-fraction spacing R190 B02, on this same selected set
 sum_{d,h}|B(h/d)|^2 <= C [B+Q^2 log(2Q)] E_b.
Cauchy with the genuine B01 joint estimate, and bounded w(d)/d<=C/Q, now proves
 |E_I| <= N^eps sqrt(E_a E_b) sqrt((H+A)/Q) sqrt(B+Q^2).
The same holds for any subset of the actual d,h selection using the same S_d(h), since the square bounds can be enlarged positively. It is not a claim of an arbitrary (x,h) selection within S_d(h). The estimate retains the original fixed target; no independent harmonic and conductor gains are multiplied.

At A<=C N^.22, c N^.49<=Q<=N^.5978, H<=N^.40, E_a E_b<=C N and B<=C N, the B term is <=N^eps N^(.5+(.40-.49)/2+.5)=N^(.955+eps), and the Q^2 term <=N^eps N^(.5+(.40+.5978)/2)=N^(.9989+eps). Thus an arbitrary specified contiguous harmonic interval of this length is all-log paid, including intervals centered at |h| comparable to Q. Strict reserve .0011 at the highest shell. This is a true extension of the R189 low-harmonic gate, though other earlier estimates may also pay some such selections. For general Q<=N^zeta and lower Q>=N^zeta_min use the displayed exact envelope with the actual B and E_a,E_b. The threshold H is an internal freely chosen proof parameter. Uniform prefix estimates transfer through R176's bounded Abel measure on the verified rough grouped rectangles, with the whole surrogate conversion error paid once. If applying this together with other harmonic payments, use an exact partition; overlapping selections are not additional gains.

## B03 Precise failure of naive dense summation

For a full harmonic interval H comparable to Q, B01 is of diagonal-order Q^2 E_a since A<Q. Its return via B02 nonetheless gives O(N^eps sqrt(E_a E_b) sqrt(B+Q^2)), at the top shell potentially N^1.0978 on dense boxes. This is an upper-envelope barrier, not a lower bound on actual discrepancy. Dividing the full harmonic range into intervals of width N^.40 and summing the paid bounds by triangle does not close the original all-log target. Even using the same global long energy by Cauchy over the intervals recovers the full-range bound. One needs actual signed cancellation between short and long coefficients across high harmonics, not merely the improved joint short-side second moment. The result does not cover every mixed/smooth-radical group or nonclustered consumer. Complete paid Full87 ranks remain 27408/32768.

## Status

A01-A02 establish actual off-grid signed completion and broader selected noncentral gap combs for the mixed slot component; full dense F041 remains open. B01 proves a uniform joint conductor-harmonic interval second moment through actual fixed-target divisor counting, including high harmonics and all short-harmonic gcd values. B02 gives an explicit local payment on arbitrary high-harmonic intervals of length <=N^.40 on the specified true grouped scales. B03 records the persisting dense long-side correlation barrier. No complete F041 W4/G3/A10/A14/A19/A21 or F043 high-rank/nonclustered/P01/P13/P57/P62 closure. No new external theorem/axiom, Lean edit, compilation, independent kernel replay or accepted formula. construction_ready=false.
