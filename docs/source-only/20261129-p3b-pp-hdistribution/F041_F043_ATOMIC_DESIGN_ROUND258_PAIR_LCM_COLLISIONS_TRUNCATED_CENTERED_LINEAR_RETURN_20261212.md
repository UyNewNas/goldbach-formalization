# R258 — pair-lcm rational collision count and exact signed truncated-attachment centered long-harmonic return

Baseline 7ae1eef84fe28ee9b996ab1c8ac6558b1a64987f (R257), branch compared identical. DESIGN ONLY. Reuse R257 maximal-denominator-power argument and original truncated attachment, R256 joint quotient/f Fourier energy, R245/R246 original rational fibre and W4 operator, R61/R247/R256 original elementary finite Brun/CRT, R226 fixed divisor moments and R253 first-moment rough profile. Preserve frozen 1106, original rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. No added external theorem/axiom, production Lean edit, compile, kernel replay, formula acceptance or occupied census.

## A01 Pair-lcm constraint for exact rational equality

Use original nonzero signed 0<|h_i|<=H, s_i~S, H>=1 on nonempty support, all polynomial-sized in x. Reduce the four fractions of original equality h1/s2-h2/s1=h3/s4-h4/s3 independently to a_i/b_i, with signed nonzero a_i, b_i>0, gcd(abs(a_i),b_i)=1. As R257, |a_i|<=C H b_i/S and each reduced fraction has <=C S/b_i original representations. Let D=lcm(b1,b2,b3,b4). Every maximal prime-power valuation of D occurs at least twice among b_i, otherwise clearing denominators and reducing mod p contradicts the unit numerator of the unique maximal term. Hence D²|b1*b2*b3*b4 and D<=C S².

There are six unordered denominator pairs {i,j}. For each prime power p^v||D, at most ONE of the six pairs misses all indices attaining v, because at least two indices attain v. Thus p^v divides at least five of the six pair lcms. Prime by prime,
 D^5 | prod_(i<j) lcm(b_i,b_j).
In particular there exists a pair with lcm(b_i,b_j)>=D^(5/6). Select one deterministically by maximum lcm and fixed tie order, depending only on the four reduced denominators. This is distinct from choosing the largest single denominator in R257. It need not be the pair of the two largest denominators.

## A02 Count two free numerators and one exact linear Diophantine fibre

Fix four reduced denominators. Choose the two numerators on indices other than the selected pair i,j; since they are nonzero, the number of choices <=C H² b_k b_l/S² (no artificial +1 in nonzero numerator bound; empty if no such integer). The remaining equation after signs and clearing denominators is one linear Diophantine equation in a_i,a_j with coefficient sizes b_j/g and b_i/g, g=gcd(b_i,b_j), up to signs. Whenever solvable, solutions differ by integer multiples of (b_i/g, +/- b_j/g). With |a_i|<=C H b_i/S the number of remaining choices <=C(1+H*g/S). Ignoring the remaining numerator coprimality only enlarges the positive count. Restore original representation multiplicities <=C S^4/(b1*b2*b3*b4). Total count per denominator quadruple <=
 C H² S²/(b_i*b_j) + C H³ S/lcm(b_i,b_j).
Since b_i*b_j>=lcm(b_i,b_j)>=D^(5/6), this is <= C (H² S²+H³ S) D^(-5/6).
For fixed D<=C S² there are <=tau(D)^4 ordered denominator quadruples, each b_i dividing D. Therefore using selectable divisor bound and sum_{D<=C S²} D^(-5/6)<=C S^(1/3),
 E_rat <= x^eps [H² S^(7/3)+H³ S^(4/3)].
Counts all equalities including common difference zero only as positive upper envelope; original nonzero collision energy is its subset. No divisor of zero. Combine with R257 and R245:
 E_rat <=x^eps min(H S³,H³ S²,H² S^(7/3)+H³ S^(4/3)).
For H~S^h with fixed 1/3<h<2/3 this is strictly better in exponent than BOTH prior alternatives (in usual H<=S region the first new summand dominates). Outside this window retain best bound; no uniform strict improvement and no claim signed fibre cancellation. All original weights/units allowed through positive bound.

## A03 Exact return to original joint W3/W4 envelopes

Define J=min(H S³,H³ S²,H² S^(7/3)+H³ S^(4/3)). R256-R257 original coprime W3 triple-coordinate Fourier estimate now gives
 W3_coprime <=x^eps Wstar/d * [H/S+sqrt((1+U/(LR))*(1+RS/F))*sqrt(H⁴/(URS)+J/S⁴)],
 Wstar=U²R²S³, L=U/(dF). Distinct rational collisions unchanged H⁴ S⁴ before averaging; original k=0 counted only on original actual interval. Noncoprime outer n1,M not covered by this route. R246/R257 original W4 double-unit joint product operator (general modulus) gives
 |W4_unit-unit|<=x^eps C sqrt(F(D_b+F))*sqrt(H⁴S⁴+C J),
 D_b original b-completion length, not the reduced denominator lcm. At maximal Bstar=UR,Cstar=URS,F<=O(Bstar) relative bound <=x^eps[H² sqrt(F/Bstar)+min(sqrt(FH),H^(3/2) sqrt(F/S),sqrt(F*(H²/S^(2/3)+H³/S^(5/3))))].
At C=Bstar*S the relative equality cost is sqrt(F*C*J/(Bstar*S⁴))=sqrt(F*J/S³), giving the displayed new term. No multiplication of improvements; use min on identical sector. Still no uniform high-scale strict estimate, no same-family eight-field provider. No occupied rank.

## B01 Original truncated attachment centered sum: keep true unit mask

Use precisely R257 original selected one-free high physical reduced centered carrier: actual normalized complement tuple g with n~X<=C sqrt N, n squarefree rough (every prime>z) and unit N after prior charged R231; original q~Q, Q between const*N^.52 and C N^.6, q unit N, q,t unit n after R234; signed nonzero t, w=N+tq positive <=C0 N, true B_z(w), actual owner interval I_g in j=tq. Original b_g normalized bounded, exact reduced r|n,r>1, internal a|r,a>1 with original centered coefficient a/n mu(r/a); same proof for R251 full primitive expansion with fixed divisor weight lambda(n/a). Original free one/log profile already reduced to actual unweighted prefix. Original special n=1 and switch/mean corrections remain scoped as in prior rounds. This result concerns exact selected reduced centered carrier, not arbitrary q support in full raw hTail.

Use literal actual attachment q=s*b as R257 where verified, small s<L_s=N^epsilon, rough b with primes>=W=N^(epsilon²)>z eventually at fixed epsilon, squarefree and unit N. Preserve actual beta_b(s) including sign-sensitive Rosser choice and arbitrary original q-only truncated band/masks; c(b) original rough coefficient. At fixed b,g,r,a the exact v coordinate j=b*v yields q=s*b|j iff s|v. Original q,t unit n becomes b,v unit n, independent of s on the hit s|v. If gcd(b,n)>1 original block empty. Original owner/physical endpoints impose O(1) consecutive signed v intervals (split at zero), containing scale V=N/b. No extra independent t cutoff or s-dependent owner allowed; these would require separate exact domain intersection per s, not a shared partial polynomial. Original centered term is exactly
 sum_(v in true interval, gcd(v,n)=1) P_b(v) B_z(N+b*v) [1_(a|N+b*v)-1/phi(a)],
 P_b(v)=sum_(s|abs(v)) beta_b(s).
No absolute value or quadratic energy taken yet. Selection of n,r,a or b allowed only independent of v/s at this stage except original beta_b(s). Unlike R257, keep the full unit condition gcd(v,n)=1 in BOTH hit and mean for exact cancellation.

## B02 True local CRT density cancels for every original truncated small factor separately

Expand the exact LINEAR polynomial P_b(v), not its square. At fixed s in true support with gcd(s,n)>1, the original v unit n and s|v cannot coexist, so term zero. Otherwise v=s*l and l unit n, on an actual interval of length y/s up to endpoint convention, where y is original v interval real length <=C V. If gcd(b,n)>1 already empty. All of s,b,n unit conditions required here follow from actual domain, not assumptions on independent samples. For hit a|N+b*s*l, since a|n and q=b*s unit n, there is one residue l0 mod a and it is unit a because a unit N. The remaining unit n/a condition expand exactly by finite Mobius in d|n/a (coprime to a). For the mean expand l unit n by finite Mobius in d|n. All primes of n,a,d exceed z. At p<=z dividing s*b, w=N mod p unit because q unit N, so no excluded residue. At p<=z not dividing s*b, exactly one forbidden residue of l. Define
 V_z(s*b)=prod_(p<=z,p∤s*b)(1-1/p).
All these small-prime conditions are coprime to n, a and every unit-mask divisor. Use R61/R247 elementary even and odd finite Bonferroni with arbitrary fixed reciprocal accuracy log^-J N and depth O_J(loglog N), endpoint term count B_J(N)=N^o(1), uniformly in polynomial-size s,b,n. Each term gives true CRT count length divided by modulus plus O(1). No requirement that progression itself has polynomial length for this error formula; it is only needed later to absorb endpoints.

Thus the hit count for each actual s on each actual signed interval is
 y/s * (1/a) * phi(n/a)/(n/a) * V_z(s*b)
 + O_J( tau(n) [ (V/(s*a)) log^(-J) N + B_J(N)] ).
Mean (before division by phi(a)) is
 y/s * phi(n)/n * V_z(s*b)
 + O_J( tau(n) [ (V/s) log^(-J) N + B_J(N)] ).
Justification: for each unit-mask divisor d use length y/(s*a*d) or y/(s*d); reciprocal Bonferroni error summable by tau(n) upper, and O(1) per CRT residue class summed over finite Brun terms. Lower/upper bound yields two-sided error; actual rough primes exactly p<=z and original endpoint excluded v=0. There is no zero-product issue, since v nonzero and w positive. a squarefree divisor of n ensures
 phi(n)/(n*phi(a)) = (1/a)*phi(n/a)/(n/a).
Hence the hit and normalized mean main terms cancel EXACTLY for every s, including truncated s bands and all original sign-sensitive coefficients. No mixed-density supplier or small polynomial nonnegativity required, no partial Rosser sandwich, no quadratic-form lower-bound obstruction. This is a linear centered main cancellation, not a claim of cancellation in the floor errors.

Summing signed beta_b(s) after cancellation and using only absolute one-bound for errors gives for fixed b,g,r,a
 |centered sum| <= C_J tau(n) [ (V/a) log^(-J) N * sum_(s actual)1/s * (1+a/phi(a))
                     + #S_b * B_J(N) * (1+1/phi(a)) ].
All actual s masks retained in the count; can use #S_b and harmonic mass or their true positive bounds. The original rough history coefficient c(b) remains in original expression; bounded by 1 only for error estimate.

## B03 Return actual high-shell small-internal-divisor budget without Cauchy

In a true dyadic q shell Q, actual pairs (s,b) with q=s*b form unique small/rough factorization. Thus sum_b #S_b <= C Q, not Q*N^epsilon; also sum_b (1/b) sum_s 1/s <=C by harmonic mass of actual q~Q. These use actual support, no independent oversampling. In B02 multiply by a/n, restore actual b_g and mu or lambda fixed divisor weights, and sum b on selected original carrier. For any actual n,r,a-only selection with a<=A0, get
 |E_selected| <= C_J [N log^(-J) N + Q A0 B_J(N)] * sum_(actual g) tau(n)^C/n.
The exponent C fixed by divisor weights/unit masks, independent of J. For variable selections depending b,a the same upper with common A0 holds by positive restriction. Restore original k-slot rough harmonic mass via R253 if desired, but fixed ordinary divisor moments already suffice for arbitrary target precision:
 |E_selected| <= C_J [N log^(-J) N+Q A0 B_J(N)] log^C N.
Choose fixed J larger than target precision plus C, then A0 <= (N/Q)/(B_J(N) log^D N) with fixed sufficiently large D, or any fixed power reserve A0 <= (N/Q) N^-eta. Both terms then <=N/log^A N. This is a scalar full-centered arbitrary-log payment on actual long harmonic part, including incomplete attachment. It requires no complete-attachment assumption, no second moment, no extra N^epsilon cost because uniqueness restores q harmonic and count. The same fixed-q calculation works even without attachment when only |rho(q)|<=1, since v=s*t for fixed q. This is an explicit centered first-moment counterpart of earlier small-a switch/Brun payments, not an assertion of a new general exponent or an independent solution to dense F043. In particular R241 pair-based small-a payment already addressed related support; this round clarifies that R257 quadratic route is unnecessary on long harmonics and restores original linear center with all unit masks. B_J(N)=N^o(1) cannot be treated as a fixed logarithmic factor. At a~sqrt N and Q>=N^.52, Q a>N by fixed power, so this floor budget fails. Neither original Rosser signs nor CRT density equality alone implies cancellation of the endpoint errors there. R253 direct absolute bound B<k+1 remains uniform local high-shell, R255-R256 complete attachment local B<k+3 on compatible blocks, no general log-17 or new occupied coverage.

## Terminal

A01-A03 obtain a new rational equality bound via pair-lcm support and two-numerator Diophantine count, improve R257 in an intermediate H/S scale band, and return to existing original W3/W4 bounds. B01-B03 prove exact linear center cancellation on actual truncated attachment with full n-unit masks, arbitrary-log small-internal-divisor scalar payment, and locate residual endpoint term Q A0 B_J. Dense short-harmonic signed floor correlation, generic F041 eight-field same-family provider, F043 raw hTail log-17 and exhaustive consumer coverage remain OPEN. Full87 previous 27408/32768 not re-censused; construction_ready=false. No added external theorem/axiom, production Lean edit, compilation, kernel replay or formula acceptance. A/C/G19 untouched.
