# R273 — closed oldspace packet transport and low-band rational-collision energy

Baseline R272 dfe8ae776470342a96945445c87f7f16f41d958a; branch compared identical. Design only. Re-read actual MaassOldspacePacket candidate 9340802c71edd008dbeb1fc42f9abfc60aceaf30, FirstExitValidSelection 85db107c698e6dfa23d746264ef1e05dffa9915f, ActualSmallRoughAttachment 28c930a8464a16d9acfb2b3580465f11def99acc (R266/R269), CurrentChenP5CausalRhoFactorization 3566cbeaad8e42ea4df997dd83d51c5c97a7b27c, CurrentChenP5CausalRhoQuotientBridge 2c17697b62432df21aae0d8990c9e7ce79552525, R229/R261 and R272. Preserve 1106, actual rho/keep/tag, raw hTail, four NumericGates/eight ClassicalInputs. No new external input or acceptance.

## A01 Closed-span oldspace transport, no explicit expansion coefficients if closure already supplied

The Dec10 MaassOldspacePacket candidate's actual_maass_oldspace_packet_le constructs a nonzero probe and linear L(a) on the actual quotient L2, evaluates literal Fourier rows using maass_packet_inner, and proves L(A) on each actual dilation equals lam times L(1), by its shared same-newform ABL scalar and exact dephase identity. It currently accepts hExpand as explicit finite coefficients xi. It is source-only not compiled. Reuse its existing probe and row identities, not another special-function proof.

On the SAME actual quotient H_z and fixed eigenvalue lambda, R266 bounded functional construction makes L_A,L_1 continuous (norm <=|probe|^-1 norm of actual packet vector). Put D=L_A-lam L_1. On the literal same-newform dilation family F_d with corresponding radial Fourier rows and common lam, hABL and dephase cancellation imply D(F_d)=0. Thus span(F_d) is contained in ker D by linearity, and closed span(F_d) is contained in ker D by continuity. For any actual quotient eigenrepresentative U in that closed span with its actual Fourier row identity, obtain L_A(U)=lam L_1(U) and squared packet inequality from |lam|<=tau(A) A^(7/64), retaining the original weaker tau(z)^3 factor. Works even for infinite generating family if closed span membership and generator identities established; no assertion actual classical oldspaces infinite, nor use of an arbitrary mixed-newform Laplace eigenspace.

This is an optional internal adapter when the registered classical source gives actual subspace membership instead of explicit xi; if finite expansion already supplied, use existing candidate directly. One can implement using ContinuousLinearMap.ker closed and closure-minimality or continuity limit; no new raw external assumption. Weighted sum then follows termwise exactly as existing actual_maass_weighted_oldspace_packet_le on adapted family. For different classical basis labels use R266/R271 same eigenspace transport and R265 absolute convergence, not rowwise common lam for mixtures. If all registered sources can be instantiated on one adapted complete actual family, bypass cross-basis Green transport as earlier noted. Actual source proof terms, completeness/normalization, nonzero probe acceptance, Green binding where needed, continuous/holomorphic identity and canonical eight-field return still OPEN; no change to ClassicalInputs.

## B01 Audit actual signed coefficient before splitting

For literal upper actualSmallRoughRho, on unique q=s*b with s small-supported <N^epsilon, b rough retained H(b), R266 exact sign-sensitive decomposition is rho(sb)=A_s mu(b)H(b)+D_s H(b), with |A_s|,|D_s|<=1 and actual q-only mask retained. The P5CausalRhoFactorization read this round concerns LOWER even-exit coefficient with opposite small-weight sign choice; its header explicitly source-only and quotient-specific. Do NOT import that as upper F043 factorization or assume all labelled rows have common parameters. FirstExitValidSelection proves prefix validity, not multiplicativity across an arbitrary cut of the rough history. No claim actual rho is well-factorable or arbitrary keep/tag is separable.

Use R272 exact smoothed low t-frequency carrier (after its paid corrections), fixed actual g,n,c,q block, fixed t residue mod c'=c/gcd(q,c), q unit n, c' unit n. On a literal rectangular SUBCARRIER q=s*b, s in dyadic interval [S,2S], b in [B,2B] with S B comparable Q, assume one of the actual two separated coefficient terms a(s) beta(b) with |a|,|beta|<=1. This holds on literal small/rough product portions when original q-only masks, q class and q block can be separated exactly into such rectangles. e.g. fixed s,b residue classes modulo c and product interval decomposed by actual interval tree; arbitrary keep/tag cannot simply be dropped in signed sum. This lemma is per actual separated rectangle, no whole-carrier grouping count or power reserve for those rectangles claimed. Can also apply on a genuinely certified larger rough-factor split s*b, not assert such split for all histories.

## B02 Exact low-band rational collision bound, with actual weighted t Fourier norm

Use centered nonzero integer a representing h*c' mod n, |a|<=H (R272 H=ceil N^.14); h=a*(c')^-1 mod n and h unit n, hence a unit. At fixed actual smoothed short progression t=r+c'k, k in J, R272 normalized Fourier coefficient
 w(a)=T_J(h)*Uhat_M(a/n)^16/n
has |w(a)|<=C min(K/n,1/|a|) by geometric sum and |J|<=C K (K>=1), independently of residue phase. Retain w(a) complex with exact signs. Put lambda0=K/n. On fixed rectangle, its low-band contribution is
 sum_(s,b) a_s beta_b sum_(0<|a|<=H,unit n) w(a) e_n(N*(c')^-1*a*s^-1*b^-1),
with s,b units n (true q unit mask factorizes). Define alpha(r)=sum_(s,a: a*s^-1=r mod n) a_s w(a). Define beta'(v)=sum_(b unit n:b^-1=v mod n) beta_b. Assume 4HS<n, sufficient for any two s,s' in [S,2S], |a|,|a'|<=H: congruence a*s'=a'*s mod n is equivalent to ordinary integer equality. This holds for actual small factors S<=N^(1/384) and dense n~X>=const*N^.49, large N. It also allows certain larger split factors S up to n/(4H), conditional on genuine coefficient factorization.

Then exact expansion of ||alpha||_2², followed by absolute bound only on its colliding pairs. At fixed s,s' and g0=gcd(s,s'), write s=g0 u,s'=g0 v, gcd(u,v)=1. Collision gives a=u*l, a'=v*l with signed l nonzero. Since u,v>=S/g0,
 sum_l |w(u*l) w(v*l)| <= C sum_(l>=1) min(lambda0,g0/(S*l))² <= C lambda0*g0/S.
The final elementary bound follows by splitting at l=g0/(S lambda0), also valid if threshold below 1. Relax original restrictions only in this nonnegative upper estimate. For each s in actual support A,
 sum_(s' in [S,2S]) gcd(s,s') <= sum_(d|s) d * O(S/d) <= C S tau(s)
since d<=2S and count on nonempty interval <=C S/d. Hence
 ||alpha||_2² <= C (K/n) sum_(s in A) tau(s).
No arbitrary N^eps in this collision bound, no assumption of independently distributed signs. Exact beta energy <= C(1+B/n) sum_b |beta_b|² by residue Cauchy. Additive Fourier matrix e_n(N*(c')^-1 r v) has operator norm sqrt(n) because coefficient unit; hence genuine signed rectangle estimate
 |E_rect| <= C sqrt( K * (sum_(s in A) tau(s)) * (1+B/n) * sum_b |beta_b|² ).
Also trivial bound and any previously valid estimates may be compared by minimum, not multiplied. No division by zero; negative a handled by both signs, no zero frequency. w(a) is the original smoothed coefficient, not assumed independent of n or g; this proof is for each fixed actual rectangle.

## B03 Quantitative limitation and specific next gate

If only |a_s|,|beta_b|<=1, sum tau(s)<=C S log(2S), sum|beta_b|²<=C B; since KQ~N and SB~Q, per rectangle
 |E_rect| <= C sqrt(N (1+B/n) log(2S)).
For dense X~sqrt N, one rectangle per g with bounded weights and fixed divisor moments would total <=C N log^C N sqrt(1+Q/(S X)). On literal small factors S<=N^(1/384), Q>=N^.52 so B>>n, and this retains a fixed power loss on dense endpoint. At Q~N^.6, S~N^(1/384), critical exponent of bound ignoring logs is 1+(.6-.5-1/384)/2, about 1.04870, rather than trivial XQ exponent 1.10. Not a new full-carrier best bound; prior estimates with different scope may be stronger. For a separately certified larger split satisfying S>=Q/X, B<=C X and 4HS<n, the explicit penalty disappears, but dense scale remains critical N, not log-17. Such scale is possible geometrically (Q/X<=N^.1, n/H~N^.36), but actual prefix/suffix policy and masks may preclude independent coefficient factors. FirstExitValidSelection supplies sequential validity only. Need actual separation certificates and cost, not a hypothetical factorability assumption.

If beta genuinely rough at fixed W=N^(epsilon²), R229 elementary largest-prime counting argument gives #rough b<=C_epsilon B/log N on polynomial B (epsilon fixed), which yields one half-log in per-rectangle energy; actual small s divisor cost and B/n penalty remain. No uniformity as epsilon->0 assumed. For any actual family of these rectangles, the explicit sufficient condition is
 sum_(actual g,c,block,rectangle) |b_g lambda_c| sqrt(K (sum_A tau(s)) (1+B/n) sum|beta_b|²)
 <= C N/log^(17+L0) N,
with original outer budget L0 from consumer. Need pay all R272 N^.01 blocks, Brun c, classes and any additional rectangle restoration; none may be silently absorbed by fixed logs. For nonseparable actual masks, this lemma does not apply. Low-band genuine signed correlation beyond this norm estimate remains open, other quotients/shells/no-free/multi-short unchanged.

## Terminal

R273 reuses actual oldspace candidate and proves closed-span packet transport mathematically, pending source/Lean bindings. New exact low-band rational collision energy for genuinely separated actual q factors with explicit short Fourier weight and divisor cost; no proof that all true tagged coefficients factor into balanced independent pieces, no full log-17 or new occupied rank. F041/F043 OPEN. Full87 prior 27408/32768 not re-censused, construction_ready=false. No production Lean edit, compile, kernel replay, acceptance, external axiom or A/C/G19 changes.
