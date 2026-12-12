# R237 — joint multiplicative Kloosterman operator and direct presieved second-moment pair reduction

Baseline bec3aed501ff7c9661809761f1e68e83b1fbcd35 (R236), branch compared identical. DESIGN ONLY. Preserve frozen 1106, literal rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. Reuse R226 elementary fixed divisor moments, R230 original smooth completion, R233 physical Ramanujan envelope, R234 squarefree unit-unit sector, R235 direct presieve support reductions and R236 inner quotient dispatch. No added external theorem or axiom, production Lean edit, compilation, kernel replay, acceptance or occupied census.

## A01 Exact joint f,l multiplicative operator

Use literal frozen W4 expansion and R230 smooth b completion, original c~C squarefree c>=2, original a0 nonzero unit c, actual s1,s2~S unit a0*c, z0=s1*s2, k=h1*s1-h2*s2 with original h_i nonzero fixed interval |h_i|<=H, actual bounded lambda/omega, original f~F unit c and centered nonzero l unit c. Select original double-unit k unit c. Further select gcd(abs(k),z0)<=G for a fixed or actual real threshold G>=1. This is a tuple-only selection, allowed in this method since no geometric h/f interval cancellation is assumed. The G=1 case is the genuine reduced rational numerator-denominator primitive sector. Keep actual psi(c/C) and w_c(l)=c^-1 sum_b psi(b/D)e_c(-l*b).

Write alpha_c(u) for the original signed h,s tuple coefficients grouped by u=a0*k*inv(z0) mod c, with all these actual masks. Write beta_c(v) for actual f,l products f*l=v mod c, weighted by w_c(l). The two groups are independent at fixed c because the original masks on h,s,k,a0 and f,l are separate (original k unit c included). Exact change of variable in complete Kloosterman sum gives S(u*f,l;c)=S(u*f*l,1;c) for l unit c. Thus original signed contribution at fixed c is exactly
 K_c=sum_(u,v unit c) alpha_c(u) beta_c(v) S(u*v,1;c).
No signed enlargement or replacing f,l by unrelated coefficients. Original f sign can be absorbed in a0 or retained; both choices valid.

On finite unit group G_c, for a multiplicative character chi define tau_c(chi)=sum_(x unit c) chi(x)e_c(x). Expand S(x,1;c)=sum_(y unit c)e_c(x inv(y)+y), then substitute x=y*t to get
 sum_(x unit c) chi(x) S(x,1;c)=tau_c(chi)^2.
For squarefree c, CRT factors tau into local Gauss sums (with unit additive scaling); at p the principal sum is -1 up to phase, and nonprincipal squared magnitude equals p by expanding square and substituting ratio, using sum chi=0 and geometric sums. Hence |tau_c(chi)|^2<=c, including trivial group p=2. This is a finite elementary proof, no new external spectral theorem. Multiplicative convolution with S, composed with inversion of one coefficient, is diagonalized by the orthonormal character basis of finite G_c, so Cauchy/Parseval gives
 |K_c|<=c ||alpha_c||_2 ||beta_c||_2
 (counting-measure norms). Principal character multiplier tau_c(1)^2=mu(c)^2=1; its exact rank-one contribution is (sum alpha)(sum beta)/phi(c). This may be split off if desired, with the same upper bound on the nonprincipal operator. No assumption of square-root cancellation in the original signed sums.

## A02 Joint product energy of actual f and smooth l

For actual nonzero centered l in sign/dyadic shell |l|~L, R230 gives |w_c(l)|<=C_A (D/c)(1+D L/c)^(-A) for fixed A>=2. There are O(F L) actual f,l pairs. For each nonzero integer product f*l in |f*l|<=O(F L), multiplicity <=x^eps by elementary divisor bound. Each residue v mod c admits O(1+F L/c) integer products in that range (both signs cost fixed constants), including if actual product range wraps. Thus using Cauchy on the actual fibres,
 sum_(v unit c)|beta_(c,L)(v)|^2 <= x^eps (D/c)^2(1+D L/c)^(-2A) F L(1+F L/c).
Unit and original interval masks retained; no need for arbitrary signed f or l independence beyond the exact product grouping. Sum dyadic L by triangle of l2 norms (O(log x) shells), with T=D L/c and bounded T(1+T)^(-2A), T^2(1+T)^(-2A). Obtain
 ||beta_c||_2^2 <= x^eps [F D/c+F^2/c] = x^eps F(D+F)/c.
This is valid even if F>D or c<D (then actual smooth tail may be much smaller), on all nonempty original polynomial-sized blocks. Principal total coefficient |sum beta|<=C F by smooth l1 from R230. No new Kloosterman bound used in this step.

## A03 True rational collision energy averaged over actual c

Let T0=H^2 S^2, an upper bound up to fixed constants for the number of actual ordered h1,h2,s1,s2 tuples. At fixed c, expand alpha energy by actual residue collisions, enlarge only the positive count after taking magnitudes of the bounded original coefficients. Any collision satisfies
 k*z0' - k'*z0 =0 mod c
 since a0 and z0,z0' units c. If the integer on the left is nonzero, it is polynomial-sized in x, so the number of c~C dividing it is <=x^eps. This counts actual squarefree moduli too, and does not use a divisor count at zero. Thus all such distinct-rational pairs contribute <=x^eps T0^2 to sum_c ||alpha_c||_2^2.

If the integer is zero, the two true signed reduced rational values k/z0 are equal. For a fixed reduced rational value with nonzero numerator, all actual pairs (k,z0) have the form (g*k_red,g*z_red), where g=gcd(abs(k),z0)<=G. There are O(G) possible integer g. For fixed z0, choices (s1,s2) factor z0 and have multiplicity <=x^eps. At fixed such s1,s2,k the integer equation h1*s1-h2*s2=k has solutions differing by (s2/g_s,s1/g_s), where g_s=gcd(s1,s2), so actual bounded h interval admits O(1+H*g_s/S) solutions. g_s divides both k and z0, hence g_s<=G. Therefore each rational fibre has at most x^eps G(1+H G/S) tuples. In particular for G=1, g_s=1 and original H<=O(S) makes this <=x^eps. Summing exact-rational pair count gives <=x^eps T0 G(1+HG/S). Each pair may occur for O(C) actual c. Hence
 sum_(c~C,squarefree) ||alpha_c||_2^2 <= x^eps [H^4 S^4 + C H^2 S^2 G(1+HG/S)].
This is a true same-tuple arithmetic collision estimate, not uniform equidistribution of rational residues. The exact original unit and gcd masks can only decrease this positive count. The term H^4 S^4 comes from nonzero rational differences and cannot be called a diagonal; its centered signed cancellation is not proved here.

## A04 Full original return for the stated G sector and remaining core

Apply A01-A03, bounded original psi(c/C), Cauchy over c, and sum_(c~C)c=O(C^2):
 |W4_(squarefree,double-unit,gcd(k,z0)<=G)| <= x^eps C sqrt(F(D+F)) sqrt(H^4 S^4+C H^2 S^2 G(1+HG/S)).
For G=1 and H<=O(S), this is
 <=x^eps C sqrt(F(D+F)) [H^2 S^2+sqrt(C) H S].
This is genuinely a JOINT f,l signed operator estimate, unlike R234/R235 taking minimum of separate interval estimates. It can be used on this exact tuple-only G sector, or any further h,s-only restriction because A03 is positive counting, and any independent f,l-only restriction with unchanged magnitude/support bounds because A02 is positive counting. Do not multiply by unrelated earlier sector savings. In particular the R234/R235 full sector interval estimates cannot be assumed valid after arbitrary tuple cuts; compare only when carrier compatibility is verified.

Write Bstar=UR,Cstar=URS,Wstar=Bstar*Cstar*S^2, D<=O(Bstar), C<=O(Cstar). The literal sufficient strict gate is
 C sqrt(F(D+F)) sqrt(H^4 S^4+C H^2 S^2 G(1+HG/S)) <= Wstar*x^(-4sigma).
For G=1 at maximal D~Bstar,C~Cstar and F<=O(D), ratio is bounded by x^eps [H^2 sqrt(F/D)+(H/S)sqrt(FC/D)]. Both terms must be <=constant*x^(-4sigma) for strict payment. This is a new sufficient actual gate, not a claim it holds on all original NumericGates or that any newly covered rank is occupied. At F~1,H much smaller than D^(1/4) it can beat the separate completion-frequency envelope; at generic larger H it need not. If desired the exact principal multiplier contribution across c has absolute <=x^eps F H^2 S^2, since |sum alpha|<=C T0, |sum beta|<=C F, phi(c)^(-1)<=x^eps/c, and sum c^-1 over block O(1). Relative Wstar this is x^eps F H^2/(Bstar*Cstar), paid using FH/S,H/Bstar<=x^(-8sigma+eps) from R226 and Bstar>=constant. Principal character payment does not mean the nonprincipal energy has strict reserve: A03 still counts all nonzero rational differences absolutely. At generic max scales need real centered rational collision cancellation, or original same-family spectral provider. No new locked ClassicalInputs field or F041 closure.

## B01 Exact direct presieve residual as a q,t array

Use R232-R236 original direct one-free occupied owner, literal free one/log role and original moving prefix/owner interval I_bvec,q. Actual complement tuples n~X<=O(sqrt N), n squarefree, rough and unit N after charged original bad complement deletion. Physical q~Q, sqrt N<=O(Q), Q<=O(N^.6), target-unit, literal rho(q) norm<=1; take common integer K comparable to N/Q with fixed upper constant so actual nonzero signed t satisfies |t|<=K and w=N+tq positive <=C0 N. Keep actual t unit n and r|n,r>1. n=1 and mean already paid. Select any of the exact residual reduced-conductor subsets from R232-R236, including r near n and small quotient, and keep true original tuple weight and all actual masks, in particular B_z(w). R234 allows gcd(q,n)=1; R235 B02 permits w squarefree and unit N and no p>z with p^2 dividing abs(w-N); B04 R236 allows gcd(n/r,w)=1 on its exact sector. All these are previously charged scalar residuals, no claim they are separable q,t masks. Define the literal array F(q,t) as the sum over the selected actual bvec,r of original tuple weight/n times C_r(t,q) times original masks and exact I. Put F=0 when no actual terms, t=0, or physical w outside its actual positive support. No arbitrary enlargement of signed sums. The residual signed error is E=sum_q rho(q) sum_t F(q,t). In what follows only Cauchy positive quantities may use the containing q,t intervals; can also keep actual q subset throughout. Bounds are uniform in actual masks, chart and phases, with fixed original factor count and constants. No assertion that all actual consumers fit one-free.

R233 B01 proves the uniform actual pointwise envelope
 |F(q,t)| <= C log^C1(2N) tau(w)^C2
 for positive w!=N, independently of actual reduced r selection, using M(n)/n sum_{r|n}(|c_r(w)|+1) and harmonic divisor moments. All allowed residual masks only reduce this positive envelope; do not use an n-only weight assumption for the joint rough mask. Since t!=0 and q positive, w!=N and at fixed w there are at most tau(abs(w-N)) actual pairs (q,t). Apply elementary fixed divisor moments R226 and Cauchy between tau(w)^(4C2) and tau(abs(w-N)), noting at most two preimages of the absolute shift. Hence
 sum_(q,t)|F(q,t)|^4 <= C N log^C3(2N).
Likewise its second moment over q,t is <=C N log^C4. No pointwise N^eps used in logarithmic pair estimates. These are actual physical support bounds, no new external theorem.

## B02 Transfer to actual signed two-t correlation and pay diagonal/short gaps

Cauchy only on original q array gives
 |E|^2 <= C Q sum_q |sum_t F(q,t)|^2
 = C Q sum_(q,t,t') F(q,t) conjugate(F(q,t')).
The last total is real nonnegative; write separate signed pair sectors and bound their absolute contributions. For any selected pair set P, Cauchy over actual pairs gives
 sum_P |F(q,t) F(q,t')| <= sqrt(#P) sqrt(sum_(q,t,t') |F(q,t)|^2 |F(q,t')|^2).
At each q at most O(K) t values, so by Cauchy in t the full squared product sum is <=C K sum_(q,t)|F(q,t)|^4<=C K N log^C3 N. Thus any actual pair subset of cardinal <=C Q K^2/L (L>=1) costs <=C N K log^C5 N/sqrt(L), since Q K<=C N. After multiplying by outer Q this is <=C N^2 log^C5 N/sqrt(L). This is an absolute sector payment of the ACTUAL positive-square expansion, not an original signed scalar subcarrier. Do not infer an individual original q,t error from a sector of this moment.

Diagonal t=t' has stronger direct bound sum |F|^2<=C N log^C4; after outer Q, <=N^(1.6) log^C4, arbitrary fixed log reserve relative N^2. For distinct t,t' with 0<|t-t'|<=L0, at most O(Q K L0) actual triples, so outer-weighted absolute pair contribution <=C N^2 log^C5 N sqrt(L0/K). For target error N/log^A N, choose fixed M>4A+2C5+reserve and L0=K/log^M N (if below 1 this selected distinct carrier is empty). Then this entire close-pair sector including diagonal is paid at squared budget O_A(N^2/log^(2A+1) N). Constants chosen before N; all original fixed polylog return costs can be absorbed by choosing stronger A. This does not estimate generic separated t pairs.

## B03 Pay ALL shared physical prime factors and shared large t factors

First select distinct nonzero t,t' with some prime p>z dividing both t,t'. Necessarily p<=K. Actual signed nonzero multiples in [-K,K] count O(K/p) (empty if no multiples), so the triple count at fixed p is <=C Q K^2/p^2. Sum actual primes p>z by positive enlargement to all integers: <=C Q K^2/z. Apply B02 general pair bound with L=z (up to fixed constants), giving outer-weighted squared contribution <=C N^2 log^C5 N /sqrt(z), arbitrary fixed log precision since z grows faster than fixed log powers. No assumption on small prime overlaps of t,t'.

Next set w=N+tq,w'=N+t'q on the actual remaining rough support. Suppose gcd(w,w')>1 and t!=t'. Every common prime p exceeds z since both w,w' are original rough. Both are unit N by charged R235 support reduction, so p does not divide N. Also p cannot divide q or t because p|w would then force p|N. Subtract: p divides q*(t-t'), hence p divides t-t', and p<=2K. For fixed p, count distinct t,t' with p|t-t' in actual signed interval: O(K^2/p) by choosing t and a nonzero signed difference multiple p of size <=2K (no additional floor). For each such t unit p, the condition p|N+tq forces q=-N inv(t) mod p. Actual q in its dyadic interval has O(1+Q/p)=O(Q/p) choices because Q>=constant*sqrt N, K<=C N/Q<=C' Q and p<=2K. This remains valid for arbitrary actual physical subset, no assumption of uniform rho. Thus at fixed p the actual triple count <=C Q K^2/p^2. Sum p>z as above to get <=C Q K^2/z, and outer-weighted absolute pair contribution <=C N^2 log^C5 N/sqrt(z). This pays ENTIRE distinct-pair shared physical prime sector, not just primes >=N^eta; requires both w,w' true rough and unit N, previously charged, not arbitrary introduced Brun terms. It does not rely on Brun expansion or pointwise subpower losses. Can select union of the three pair sectors by disjoint assignment or positive upper bound; no multiplying independent savings. t=t' already paid separately.

## B04 Remaining precise second-moment target, no fake endpoint claim

After B02-B03 the only necessary new local inequality for this chosen Cauchy route is a bound on the absolute value (or a sufficient real upper bound) of the remaining signed pair sum
 R=sum_(q,t,t': |t-t'|>K/log^M N,
 gcd(w,w')=1,
 no p>z dividing both t,t')
 F(q,t) conjugate(F(q,t')).
The array F is the ACTUAL presieved centered reduced-divisor array with original tuple-dependent endpoints and all original masks from B01. Needed is |R|<=C_A N^2/[Q log^(2A) N] (equivalently O_A(N K/log^(2A) N) on chosen K~N/Q); outer Cauchy then gives O_A(N/log^A N) for the local residual. The paid diagonal and bad pair terms have arbitrary accuracy, so combine at stronger exponent if original profile/owner/chart losses require it. No generic proof of this separated, coprime correlation is supplied. In particular coprime w,w' does not imply independence of divisibility or roughness, and no direct product of individual rough counting probabilities is justified. For terms where original centered divisor conditions n|w,n'|w' both hold, coprime w,w' forces gcd(n,n')=1; centered mean terms need separate accounting, so do not silently impose gcd(n,n')=1 on the whole pair expansion. Also no inference that the actual signed offdiagonal fails to cancel. This is a sharper exact second-moment frontier, not a proof of raw hTail or the complete F043 formula. Original lower physical shells, no-free/multishort consumers and full coverage still need their existing or new valid routes.

## Terminal

A01-A04 give exact joint f,l multiplicative Kloosterman operator bound, actual product energy and genuine rational collision average, with explicit conditional block gate; no generic maximal-scale strict gain. B01-B04 give actual direct presieved residual fourth-moment envelope, pay diagonal/short-gap/shared physical prime and large-t-prime pair sectors at arbitrary squared log accuracy, and identify exact remaining separated coprime correlation. Full F041 actual eight-field same-family construction, F043 generic presieved endpoint, no-free/exhaustive consumers and raw hTail remain OPEN. Full87 prior record 27408/32768 not re-censused; construction_ready=false. No new external theorem or axiom, production Lean edit, compilation, kernel replay or acceptance. A/C/G19 untouched.
