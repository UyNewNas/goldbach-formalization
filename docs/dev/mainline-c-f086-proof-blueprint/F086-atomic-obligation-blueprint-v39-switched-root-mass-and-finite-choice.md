# F086 V39 — switched root mass, finite rank and finite-choice transfer

Baseline V38 e46e0409a6e99af4c57dc1fc9f4530d538a41053. DESIGN ONLY. E=false, ALL16, H248, original n48, K0=6.7619, B48=408427750921032759710349/2^79 unchanged. No Lean or numerical replay. This supplies a directed root switched-mass derivation from the manuscript's classical prime summation/rough-number input and the exact finite choice/error transfer. It does not assert a new proof of F041/F043 or the recursive H248 licences.

Source: frozen argument.tex blob 90234d94460f1d7d59982635d7bf54c9b19250da (positive product proposition, Y10/Y11, root functional); numerical-appendix.tex 428e5fb4cd92b01b72119d795b8eeb01c67e3ccd lines 425–444. The symbols U10/U11 in the numerical appendix are integral costs; below A_C(N) denotes the actual unsifted-by-N-minus-prime-prefix count on a cell with N-m prime.

## 1. Exact root rank and unit payment
Let a=417/5000, h=19/125, d=59/250, descending old marks x>y>z>w with primes p4>p3>p2>p1. Use half-open owners and literal thresholds from Y10/Y11; x<d,y,z,w<h, all >=a. Set P=p1p2p3p4, S=x+y+z+w, m=P*r, r positive integer, P^-(r)>=p2 (including r=1).
- 4a<=S<=d+3h=173/250, hence 1-S>=77/250.
- r>1 has unique nondecreasing prime-factor word, with multiplicity (do not require residual prime factors distinct from marked factors in this upper count). Its rank k satisfies p2^k<=r<N/P, k*z<1-S<=1-4a. Since 8a>1-4a, k<=7. Total original labelled rank is at most 11. The ordered residual word gives exact multiplicity one per (old prefix,r), even at equal primes. Different old prefixes are separate occurrences. All slots >=N^a.
- The r=1 contribution is not pointwise absent. For fixed m=P there are at most 4! old ordered prefix representations by unique factorization (indeed one in the literal strict order). Thus its mass is O(N^(173/250)), which is o(N/log N) and o(H_N) from the existing normalization F003. Pay it before applying positive product transfer; no surface term survives. If using cap CN with fixed C, rank bound unchanged for sufficiently large N since 12a>1.

## 2. Obtain the directed switched integral without a moving-cutoff uniformity assumption
For a root cell C (including intersections with strict order), set X_C(N)=sum over owned prime quadruples of Phi(N/P,p2), with Phi(X,y)=#positive r<=X with P^-(r)>=y. Using <=N instead of <N is an upper bound; the exact m=N residual is O(1) in the target count, or bounded by the existing endpoint/trim payment. The standard rough-number formula used in the manuscript at fixed u>1 is Phi(y^u,y)~ y^u*omega(u)/log y (the strict versus weak rough convention costs at most X/y). Use the existing registered prime summation and rough-number input only. Do not treat this formula as a new proved Lean declaration.

To avoid invoking a uniform moving-(S,z) result, the formula must be used in the normalized form for variable X and y, at least uniformly for u on compact subsets of (1,infinity). If the registered input states only fixed u, obtain that uniformity by the standard Buchstab argument, NOT by replacing X with N^(1-S0) in a fixed-width box (that introduces a power of N). Here is an elementary alternative deriving it directly from the prime number theorem on the necessary compact set:
For y>=2, u=log X/log y in [1+epsilon,M], write
Phi(X,y)=1+pi(X)-pi(y-) + sum_(y<=p<=sqrt X) [Phi(X/p,p)-1]
with weak roughness and least prime p. The identity follows by partitioning nonunit r by its smallest prime; the displayed subtraction prevents double-counting the primes. For 1+epsilon<=u<=2, the sum is empty except for the square endpoint and pi(X) dominates uniformly, giving omega(u)=1/u. To extend one integer range, split p near sqrt X where child u'=log(X/p)/log p lies in [1,1+eta]. Use the trivial upper bound Phi(X/p,p)<=1+pi(X/p)+O(1) when u'<2 (the equality case p^2 can cost one). Thus the endpoint strip contributes O(eta*X/log y)+o(X/log y) by the prime reciprocal integral below. For all other p, u'>=1+eta and u'<=u-1, so the previous uniform induction applies. Errors from the subtracted 1 and pi(y-) are o(X/log y) uniformly on u>=1+epsilon. For the main sum use partial summation/PNT, setting v=log p/log y:
sum_(y<=p<=sqrt X) X*omega(u/v-1)/(p log p)
= (X/log y) integral_1^(u/2) omega(u/v-1)/v^2 dv + o(X/log y).
This is uniform for bounded u: omega is continuous on [1,M], hence the family of bounded integrands is equicontinuous on its domain and intervals can be approximated by finitely many fixed reciprocal-prime boxes. Endpoint strip has v-length O_M(eta); take eta down to zero after N. Substitution t=u/v-1 gives (1/u) integral_1^(u-1) omega(t) dt. Together with the prime term 1/u, this is exactly the integrated Buchstab equation u*omega(u)=1+integral_1^(u-1)omega(t)dt for u>=2. This supplies a finite induction (at most 8 stages here) from the existing PNT, with all endpoint estimates. Weak roughness is exact in the least-prime recurrence. A strict convention differs by multiples of y only when y is a prime, at most X/y, negligible uniformly.

On the root domain, u=(1-S)/z belongs to [77/38, (1-4a)/a], a compact interval inside (2,8). Since p2>=N^a, the preceding uniformity yields
Phi(N/P,p2) <= (N/(P log N)) [omega((1-S)/z)/z+epsilon_N], epsilon_N->0 uniform.
The weighted prime measure mu_N=sum_(N^a<=p<=N^d) (1/p) delta_(log_N p) converges on each fixed interval to dt/t by the manuscript's prime summation/Mertens input. Total mass bounded. Products of four such measures converge on each fixed box to product dt_i/t_i. For an owned cell C with boundaries in finitely many hyperplanes (including strict order), the boundary has zero product measure: cover it by fixed fine boxes, mass tends to zero with mesh, since all coordinates >=a. The continuous kernel omega((1-S)/z)/z is bounded and uniformly continuous. Upper Darboux sums on fine boxes and lower sums in the interior therefore yield
limsup (log N/N) X_C(N) <= J_C = integral_C omega((1-S)/z)/z d sigma4.
The uniform epsilon_N term is bounded by epsilon_N times mu_N([a,d])^4. No pointwise distribution theorem for a single prime quadruple and no N-dependent maximum of error constants are used.

## 3. Positive transfer and exact per-cell choice
The root family's rank<=11, weight<=1 per labelled occurrence, every original prime>=N^a, product<N. Its geometric predicates are fixed; weak ordering for residual repeated primes is literal and equality may be included in positive outer approximation. Bind the actual family (all k=1..7 plus unit payment) to manuscript positive product proposition, NOT automatically to the restricted Medium theorem. Use the V33/V34 actual switched-family support and F041/F043 shared signed PP. F023/F037 must produce pointwise nonnegative same-rho sieve and density K<=K0. Under those existing required inputs, limsup A_C/H_N<=K0*J_C. This is a conditional edge, not a proof of the shared analytic estimates or actual fallback compact admission.

For each fixed n48 row C, let M_C be its directed numerical integral bound. A single chosen branch must be licensed on the whole C and bound the SAME A_C. If the certificate uses pointwise min inside C, require a further finite measurable subpartition with separate licences and directed integrals, or explicitly prove a constant envelope from min of branchwise suprema. It is invalid to integrate pointwise min from only whole-cell integral inequalities. For a constant envelope select i_C with sup_C k_i <= M_C/mass(C) (or if the certificate stores a constant majorant b_C, sup_C k_i<=b_C); empty cells contribute zero. If tie, choose deterministic smallest index. Switched is available only after the true positive-product admission above, not merely from a computed omega endpoint. For ordinary chosen row require exact H248 count-level supplier, actual full/selected gate and valid closed-cell lower endpoint. Each individual inequality yields eventual A_C/H_N<=M_C+delta/R for fixed R=1190700 and delta>0; use maximum of finitely many thresholds independent of N. Sum owned rows and unit/other separately paid errors, then let delta->0. Exact directed sum <=B48 delivers joint normalized bound. No double-counting of refined parents or alternative branches.

## 4. Atomic obligations, inputs -> outputs
SR01 frozen cutoffs -> 4a<=S<=173/250.
SR02 product and weak roughness -> k<=7, canonical rank partition.
SR03 unique factorization + F003 -> unit residual o(H_N), mass o(N/log N).
SR04 least-prime partition -> exact Phi recurrence.
SR05 PNT + u>=1+epsilon, u<=2 -> uniform base case.
SR06 PNT reciprocal prime sum -> endpoint strip O(eta X/log y).
SR07 previous uniform range + SR06 -> uniform next range; finite <=8 induction.
SR08 substitution + integrated Buchstab equation -> correct omega kernel.
SR09 SR01 + SR07 -> uniform root Phi upper estimate.
SR10 fixed interval prime sum -> finite reciprocal product measure.
SR11 boundary box cover + uniform continuity -> directed J_C.
SR12 SR02 + actual positive product proposition hypotheses (F023/F037/F041/F043 and switched chart admission) -> A_C/H_N limsup <= K0 J_C. OPEN source admission/shared analytic proof.
SR13 actual certificate row + whole-cell licences -> one valid constant/integrated branch envelope or certified subpartition. OPEN certificate/ordinary H248 binding.
SR14 finite owner partition + SR13 -> single finite error allocation.
SR15 exact directed n48 sum + SR14 -> F086 root. OPEN until actual row certificates and recursive count inputs verified.

SR01–11 and SR14 are mathematical derivations conditional only on the explicitly identified classical input where applicable; no Lean acceptance claimed. SR12/13/15, recursive Seed/W1/W2/H248 count licences, original same-rho K0 and F041/F043 remain open. F086 DESIGN_OPEN, construction LOCKED. Do not replace them by stronger hypotheses or label the root finished.
