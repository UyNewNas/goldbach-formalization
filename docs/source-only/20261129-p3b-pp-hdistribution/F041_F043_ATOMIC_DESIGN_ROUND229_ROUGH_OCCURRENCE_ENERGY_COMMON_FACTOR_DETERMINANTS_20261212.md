# R229 — genuine rough occurrence energy, global zero-completion payment, and common-factor determinant sector

Baseline aac7477cade0f2be8f37cbc75e791b9b0e6ae165 (R228), branch comparison identical. DESIGN ONLY. Preserve frozen 1106, literal rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. Reuse R217 exact switch, R228 log-free quotient spacing, R218 reciprocal completion, R221 elementary prime counts, R226 original scale gates. No new external theorem or axiom, production Lean edit, compilation, kernel acceptance or consumer census.

## B01 Actual chart roughness and original coefficient structure

Read actual P5ActualRoughHeathBrownWords.lean blob 6ba7add390bbb457567ab4aba8b52f5bfc050324, P3BActualSmoothRoughCutoff.lean blob f807ea994238b1370d4ffea292d9cffbd160d919, P3BActualHBSelectedOccurrence.lean blob 1d7fa028c1635f927b1be279a854089be9f02826 and P3BActualNormalizedOccurrenceCore.lean blob e308a6b8856e973239959a8b692abb80ae6a8bcc. Original roles mobius, one, logarithm each have literal rough mask p>z and original real mobius cutoff, and normalizedOccurrenceFactor has norm<=1. Each nonzero factor has the original block Owns certificate; the original scalar product is extracted separately. Do not replace the role coefficient with a new rough indicator in a signed equality. In positive estimates it is bounded by the original rough indicator. Actual chart v=2^(6K+2)*chartXplus j, z=v^(1/(log log v)^3); the occupied chart bounds in the recovered source use a fixed a>0 and give N^a<=v<=C*N (under the original chart/profile hypotheses, not arbitrary unoccupied rows). Thus uniformly for sufficiently large N, log z is bounded above and below by fixed positive multiples of log N/(log log N)^3. In particular z tends to infinity, but is NOT a fixed positive power of N. These facts do not yield fixed-power sparsity of rough coefficients.

## B02 Elementary weighted count of rough integers on every actual nonunit block

Let k>=1 be a FIXED integer (at most 11 on an original complement), and w_k(n)=k^Omega(n), where Omega counts prime factors with multiplicity and w_k(1)=1. For Y>=1 and actual nonunit interval Y<n<=C0*Y, all n>1 and all prime factors >z, prove
 sum w_k(n) <= C Y/log N * (log log N)^Ck
uniformly for Y<=C1*N and the B01 z. Empty blocks (C0*Y<=z) trivial. For each nonunit n choose its largest prime factor p>z and write n=p*m, where m may equal 1. Then w_k(n)=k*w_k(m). Enlarge positive count by allowing any m<=C0*Y/z composed of primes >z and any prime z<p<=C0*Y/m. R221 B01 proves elementary pi(T)<=C T/log T by binomial coefficients and dyadic subdivision. On a nonempty p carrier T>=z, so the number of p is <=C Y/(m log z). This proves upper bound
 C k Y/log z * sum_(m<=C0 Y, all prime factors >z) w_k(m)/m.
By complete multiplicativity and positive Euler product expansion the last sum is <=prod_(z<p<=C0Y)(1-k/p)^(-1) when z>2k, automatically eventually. For p>z>2k, -log(1-k/p)<=2k/p. Elementary Chebyshev theta(T)<=C T from R221 and partial summation give
 sum_(z<p<=C0Y) 1/p <= C [1+log(log(max(z,C0Y))/log z)].
For example sum log p/(p log p) by partial summation against theta gives this directly. As log(C0Y)<=O(log N) and log z>=c log N/(loglog N)^3, the product is bounded by (loglog N)^Ck for some fixed finite Ck depending only on k and uniform chart constants. The prefactor 1/log z costs (loglog N)^3/log N, absorbed into Ck. This is valid on small nonempty nonunit blocks too, no Y>=N^fixed_delta assumption. No PNT, new sieve theorem, or unregistered external result used. Unit factors equal 1 and must not be assigned this saving.

## B03 True normalized complement energy after owner slicing

At a literal one-free rectangle of R62/R217, assume its original complement has k nonunit factors (k>=1), with original dyadic lowers Y_i, X=product Y_i; unit factors have value 1. Product of bounded normalized factors, including original Mellin phases of modulus one, and any actual owner full-slice mask on the complement tuple, have norm <=1. Let M(n) count ordered complement tuples at product n that could have nonzero coefficient on this slice (it is enough to count all original nonunit rough factors in the actual intervals and drop other masks in this POSITIVE count). Then |a_n|<=M(n). Even repeated prime factors are allowed: for n=prod p^v, the number of ordered k-factor assignments is prod binomial(v+k-1,k-1)<=prod k^v=k^Omega(n), because assignments of v distinguishable copies of a prime onto k slots surject onto exponent compositions. Thus M(n)^2<=M(n) w_k(n). On k=1 this is also exact. Summing over actual tuples, using multiplicativity of w_k even when slot factors have common primes, and enlarging only the positive tuple count:
 A0=sum |a_n|^2 <= sum_(tuples) prod_i w_k(n_i)
 <= product_i [sum_(n_i in actual nonunit interval, P^-(n_i)>z) w_k(n_i)]
 <= C X/(log N)^k * (loglog N)^C'_k.
The case k=0 has only n=1, A0<=1 and is outside the critical large X endpoint. This estimate is on the actual original coefficient, not on an artificial signed tensor. It is uniform in owner full-slice masks and phase twists. It also survives the original free-variable-only Brun divisor substitution v -> c*v': the other original rough factors are unchanged, or may be further masked by complement-tuple conditions independent of v', never stripped of their roughness. If a variant of the original return expands the rough masks of those complement factors as well, the bound applies only before that expansion or after verifying the same true coefficient identity. No claim that arbitrary introduced coefficients remain rough.

## B04 Actual logarithmic endpoint gain and precise shortfall against log-17

Use exactly R228 B02-B03: original one-free rectangle, literal |rho|<=1, actual target-unit mask, fixed product cap c*n*v'<=C0 N, c=N^o(1), original free one/log role and owner/rough/Brun/Abel return prerequisites. The A0 estimate in B03 is for the actual normalized rectangle; any external scalar and any number of Brun terms/owner slices must be charged separately. R228 high Q>=const*N^.52 estimate is
 |E| <= C_eps N^(.995+eps)+ C log(2N) sigma_-1(c)^(3/2) sqrt(N X A0).
With sigma_-1(c)<=C loglog(3N), B03 yields
 |E| <= C_eps N^(.995+eps)+ C sqrt(N)*X*(log N)^(1-k/2)*(loglog N)^C.
In particular X~sqrt N, k>=3 gives an actual strict logarithmic saving for a single normalized rectangle, for every fixed B<k/2-1. This is not an arbitrary target B estimate. It covers exact square-root X with no coefficient power sparsity assumption. If X<=sqrt N/log^D N, for high Q the bound gives requested fixed precision B whenever D>B+1-k/2 (strict to absorb fixed loglog powers), instead of R228's large generic divisor-moment exponent. At Q>=const*sqrt N including the lower physical shells covered by R228 B03, the additional term is
 C N log^2(2N) sqrt(A0/Q)
 <= C N sqrt(X/Q)*(log N)^(2-k/2)*(loglog N)^C.
At X~sqrt N and Q>=const*sqrt N, this pays every B<k/2-2 if k>=5. For X<=sqrt N/log^D N, require also D>2B+4-k, along with the previous condition. No statement for Q below sqrt N unless a separately proved route applies. Original upper floor N^(191/384) is slightly below sqrt N.

Since k<=11 from the actual complement factor count, even the largest k only supplies B<4.5 in the high Q endpoint and B<3.5 uniformly down to sqrt N, BEFORE charging original external scalars, rough expansion, owner slices and chart aggregation. These are sufficient bounds, not an impossibility theorem for stronger actual signed savings. In particular they do not establish the required full hTail log-17 at exact dense endpoint. The existing whole HB signed sum may contain much stronger cancellation; no assumption of independently distributed rough factors or random signs. Do not use original factor counts to claim a new paid Full87 rank. No all-row census or proof of enough short-variable log gap, no no-free/multi-short dispatch.

## A01 Entire original nonzero determinant zero COMPLETION frequency paid uniformly

Use literal frozen ana:W4-expansion with original signed weights, f~F nonzero, s_i~S, 0<abs(h_i)<=H, k0=h1*s1-h2*s2 nonzero, z=s1*s2, actual (a,z)=1 and (b*z,c)=1. Distinguish this k0 from the number of rough occurrences in section B. D,C are actual b,c scales and Wstar=Bstar*Cstar*S^2, Bstar=UR,Cstar=URS. Original bounded smooth weight psi(b/D)psi(c/C). At each fixed actual f,k0,z and c unit z, complete the actual b sum modulo c by finite additive Fourier expansion of the b weight. The zero completion mode is exactly
 (1/c)*sum_b psi(b/D) * c_c(a*f*k0),
since multiplication by inv(z) preserves the Ramanujan sum. Keep the actual c mask and psi(c/C); no change to original phase or tuple coefficients. The integer a*f*k0 is NONZERO. For any nonzero A, using c_c(A)=sum_(j|c,j|A) j mu(c/j),
 sum_(c~C)|c_c(A)| <=sum_(j|A,j<=O(C)) j * O(C/j) <= C*tau(abs A).
Positive multiple count has no extra additive floor on nonempty support. The zero-mode coefficient has norm <=C D/C, because total smooth weight on original positive b scale is O(D). Hence sum over original c of its absolute contribution is <=x^eps D, uniformly in all original f,k0,z. Sum over the actual F H^2 S^2 possible tuples with bounded original coefficients (all k0!=0, or any subset depending only on h_i,s_i,f). Thus the whole original nonzero-determinant zero-b-Fourier mode satisfies
 |W4_nonzero_k,zero_b_completion| <= x^eps D F H^2 S^2.
Use original FH/S<=x^(-8sigma+eps) and H/Bstar<=x^(-8sigma+eps) as R226 A03. Since D<=C Bstar,
 |W4_nonzero_k,zero_b_completion|/Wstar <= x^eps F H^2/Cstar
 = x^eps (FH/S)*(H/Bstar)
 <= x^(-16sigma+eps).
This is a genuinely global signed additive frequency component of the original expanded W4 nonzero determinant kernel, not the original h1*s1=h2*s2 diagonal. It is distinct from R228's small determinant count. No complete Kloosterman theorem required for the zero component. The original k0=0 diagonal is separately already paid. All nonzero b-completion frequencies remain to be estimated, except previously proved independent original tuple sectors with compatible masks. No arbitrary b-dependent deletions in this exact completion identity.

## A02 Literal large gcd(s1,s2) tuple sector via reciprocal c completion

For the same original signed W4 expansion, select 0<abs(k0) and g_s=gcd(s1,s2)>=G, G>=1 fixed threshold. This is a true selection in h_i,s_i,f BEFORE aggregation into beta; it can include all large determinants (or intersect any restriction depending only on these tuple variables). The original b,c masks unchanged. Put A=a*f*k0, z=s1*s2. Since g_s divides k0 and z, d_z=gcd(abs A,z)>=g_s. At fixed tuple and original b, set g_b=gcd(abs A/d_z,b), ell=b*z/(d_z*g_b). As in R218 A01, exact inverse reciprocity on (c,bz)=1 gives
 e_c(A*inv(b*z))=e_ell(-(A/(d_z*g_b))*inv(c))*e(A/(b*z*c)).
The first phase is unit mod ell; preserve original full c-unit mask by elementary Mobius expansion over primes of bz absent from ell. Use the already registered complete Kloosterman Weil input and R218 elementary interval completion (not a new external result). On actual b~D,c~C,z~S^2, smooth c weight and reciprocal correction have bounded variation O(Xi), where
 Xi=1+abs(a)*F*H/(D*S*C).
Indeed abs(k0)<=O(HS), abs(A)/(D*S^2*C)<=O(abs(a)*F*H/(D*S*C)). The principal complete mean has absolute <=1/ell, and the nonprincipal interval remainder <=x^eps sqrt(ell)*Xi, by R218 including ell=1 constant convention. Summing actual b by g_b|abs A/d_z, #b=O(D/g_b), gives per tuple
 x^eps [ C*d_z/S^2 + D sqrt(D*S^2/d_z)*Xi ]
 <= x^eps [ C + D^(3/2)*S*Xi/sqrt(g_s) ].
This inequality uses the actual d_z relation on the same tuple, not a generic beta position energy bound. Original b weight bounded smooth, c mask retained, no signed enlargement or change of rho.

For fixed g_s=g, #s1,s2<=O(S^2/g^2), since actual positive s_i are multiples of g within O(S), no extra floor. Then #actual h1,h2<=O(H^2), f<=O(F), original signed coefficients bounded. Sum all g>=G using sum g^-2=O(1/G), sum g^-5/2=O(G^-3/2). Obtain the genuine signed expansion sector
 |W4_(k0!=0,g_s>=G)| <= x^eps F H^2 S^2 [ C/G + D^(3/2)*S*Xi/G^(3/2) ].
It is valid on any further tuple-only restriction such as large k0, not on arbitrary b,c-dependent deletions. This is distinct from R219's large gcd(y,z) coefficient-position restriction; many original tuple values at the same position may be excluded, and here their literal sum is estimated before aggregation. No multiplication of the R219 and present savings.

## A03 Uniform sufficient gate in actual original scales

D<=O(Bstar), C<=O(Cstar), Cstar=Bstar*S imply
 |W4_(k0!=0,g_s>=G)|/Wstar <= x^eps F H^2 [1/(Bstar G)+Xi/(sqrt(Bstar) G^(3/2))].
A sufficient explicit actual threshold (up to fixed constants) is
 G>=max(1, x^(4sigma)*F H^2/Bstar, (x^(4sigma)*Xi*F H^2/sqrt(Bstar))^(2/3)).
Then the entire selected signed expansion sector is O(x^eps Wstar*x^(-4sigma)), including the remaining large determinant tuple-only subregion. If threshold exceeds 2S the selected carrier is empty; no occupancy claim. When D,C are comparable to Bstar,Cstar, actual frozen abs(a)<=O(x^(1+kappa)) and FH/S<=x^eps D0, with Bstar*Cstar=x D0, imply Xi<=x^(kappa+eps) (constant factor harmless). On illustrative nominal Bstar exponent .401955995, S exponent .196084005, using actual F H^2<=x^eps S^2 D0^2 Q/U<=x^eps S^2 and Xi<=x^.001, taking G=x^.135 gives centered ratio exponent 2*.196084005-.401955995/2+.001-1.5*.135=-.0103099875 and mean ratio exponent 2*.196084005-.401955995-.135=-.144787985. The illustrative fixed numeric reserve is not a substitute for the literal 4sigma gate or a claim of occupied nominal blocks; use the explicit threshold for actual parameters. Need small gcd(s1,s2), large k0 and nonzero completion signed cancellation, or original locked spectral provider. The zero-frequency and tuple-sector estimates may be combined only by applying A01 to the exact remaining tuple-only complement after selecting A02 (no arbitrary deletions). Do not count a positive inner-vector sector from previous rounds as if it were an additive tuple-only expansion sector.

## Terminal

B01-B04 derive true rough normalized occurrence energy with one log saving per nonunit slot, up to fixed loglog losses, and obtain actual single-rectangle exact sqrt endpoint logarithmic gains but not full log-17. A01 pays the entire zero completion mode of original nonzero determinant W4 uniformly with 16sigma reserve, A02-A03 pay a genuine literal large common s-factor signed determinant sector with explicit gate. No generic primitive large determinant cancellation, actual eight-field same-family binding, full F043 endpoint or no-free/owner census, raw hTail or complete formula proof. Full87 paid ranks retain earlier record 27408/32768, not re-censused; construction_ready=false. No added external theorem/axiom, production Lean edit, compile or acceptance. A/C/G19 untouched.
