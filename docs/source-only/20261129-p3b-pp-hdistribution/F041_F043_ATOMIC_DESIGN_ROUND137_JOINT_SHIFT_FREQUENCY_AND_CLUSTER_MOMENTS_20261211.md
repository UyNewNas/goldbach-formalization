# R137 — joint shift-frequency local moment and exact centered cluster rank expansion

Baseline 07bda4f9d4126b8ffd2991fa974aa54ae76b012f (R136), 0019cec54a33448730f3782bf963c426ff894a54 (R135), 75eb36f8a65f3afbb398dcca11e9fdc00e077eac (R133), 37de22412d66f4133ac09f767e4b4b4953bb214b (R127), 35abd0f12bf3666ec77a9c96c724228c078f175a (R128), 5f0d4a57c917786416d9118fdb49d7b0e5f3d1d8 (R129 correction of R128 A01). DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem, Lean edit or acceptance.

## A01 exact local parametrization of the original three-pole correlation
In R128 A02 let p odd prime, r,a' units, c=r/a', beta=a'c, and put u=1/(w-1). Then w=1+1/u, w!=0,1 iff u!=0,-1. Since w+w^-1-2=(w-1)^2/w=1/(u(u+1)), the literal local correlation is
 C_p(k,d;r)=sum_{u!=0,-1} e_p(k*phi(u)+beta*d*u), phi(u)=1/(c*u*(u+1)).
No assumptions that k,d are units for this identity. All divisions here in F_p. In particular fixed r, beta,c unit. This avoids any new rational Weil assertion.

## A02 joint additive difference multiplicity (new elementary lemma)
Expand |C_p|² over u,v in F_p minus {0,-1}. Let m(A,B) count ordered pairs with phi(u)-phi(v)=A and beta*(u-v)=B. If B=0 then u=v, giving only m(0,0)=p-2. If B!=0 fix h=B/beta, u=v+h. Then
 phi(v+h)-phi(v)=-h*(2v+h+1)/(c*v*(v+1)*(v+h)*(v+h+1)).
For A!=0 the equation after clearing valid denominators is nonzero degree 4 (leading coefficient c*A nonzero); for A=0 it is nonzero degree 1 since p odd, h!=0. Thus m(A,B)<=4 for all B!=0, also valid if some roots are excluded poles. Therefore
 |C_p(k,d;r)|²=(p-2)+sum_{A,B:B!=0} m(A,B)e_p(k*A+d*B).
No use of absolute values inside original Kloosterman source, and no claim pointwise cancellation.

## A03 actual joint short-window second moment
For integer consecutive intervals of K,L points with K,L<=p and unit steps modulo p, and arbitrary translations, the unnormalized Fourier sums F_I(A),F_J(B) obey sum_A |F_I(A)|<=O(p log(2p)); proof uses geometric sum min(K,1/(2||A/p||)) and multiplication by unit permutation. Summing A02 over these intervals gives
 sum_{k in I_K,d in I_L}|C_p(k,d;r)|² <= (p-2) K L + O(p² log²(2p)).
All constants uniform in r,a', interval locations and unit steps. By Cauchy total |C_p| <= O(KL sqrt(p) sqrt(1+p log²(2p)/(KL))). Thus complete single-variable periods are unnecessary if the PRODUCT of window lengths exceeds p with fixed power reserve. Removing any subset of (k,d) from this NONNEGATIVE moment only decreases it, but do not infer signed estimates for arbitrary coefficients. If d=s*h with h=j-j' in [-R,R], s unit, multiplicity of each h from shifts 1..R <=R, normalized averaging over j,j' loses at most absolute constant relative to uniform average in h; diagonal may be separated. For k-window shorter than p and R<p this bound applies directly. If R or K exceed p, split into complete periods and residual, or use local complete-k moment R128 A03; no assertion that very short subwindows alone meet KL>=p.

## A04 CRT primitive example and exact numerical budget
In R127 primitive squarefree q'=b*s', b prime, s' squarefree coprime b*s, consider fixed Fourier correlation mode r unit modulo q'. CRT factors C_q' into local C's with unit scalings of k,d and r. In b apply A03 with d=s*h and k window of length K, h window length L~R. For s' use complete-k second moment: R128 A03 holds uniformly in d at each prime (including d=0 when r!=0), and CRT gives sum_{k mod s'} |C_s'|²<=2^omega(s')*(s')². An interval of K>=s' points has at most ceil(K/s') repetitions of each residue. Thus sum over k,h |C_s'|²<=O(KL*(s')^(1+eps)). By Cauchy in SAME (k,h) variables, without CRT independence between truncated windows,
 sum_{k,h}|C_q'(s*h;r)| <= x^eps KL sqrt(b*s') sqrt(1+b log²(2b)/(KL)).
At R114 nominal primitive witness log_x b=.401955995, log_x s'=.196084005, R~Y/s~H with log_x H=.19604, full k-window K~S*x^.0201 exponent .216184005; product exponent .412224005 exceeds b exponent by .010268010. Hence the b-local short-k obstacle can be removed for this joint absolute correlation moment on the full window and r unit. This is not the actual signed residual estimate: the small-k dyadic windows may fail the gate, r nonunit, composite b, exact weights/phase, completion intervals and previously paid masks still need separate treatment. Even reproducing the optimistic R127 C01 correlation scale alone gains only .0465520025 in amplitude in this nominal box, far short of the original .191-scale gap. No implication to W4/G3. Do not replace actual weighted k sum by full-window uniform average without proving the weighted budget.

## B01 actual F043 cluster and common prime-pair support
R133 supplies actual squarefree cluster C_N of q products of exactly k0=32768 distinct primes from P_N=(N^t1,N^u1), rho(q)=+1 on matching Full87 policy and N=2^D. Its reciprocal mass tends to positive constant. Use R136 common physical mask on this cluster and original smooth pair V(t), not a row-specific filter. For the following prime-pair expansion explicitly require the fixed source geometry lower exponent a>u1, so all prime coordinates n_i>=N^a are >all p in P_N for large N, product m=n0*n1<=exp(width)N, m odd !=even N. If this margin not verified for an actual policy, keep nonunit terms separately; no universal assertion of a>u1. Then gcd(m,q)=gcd(N,q)=1 for all cluster q. Set z_p(t)=1_{p | m-N}, w_p=1/(p-1), f_p(t)=z_p(t)-w_p. CRT and squarefree phi give exact original kernel
 D_q(t)=prod_{p|q} z_p(t)-prod_{p|q} w_p.
This is exactly the source primitive coprime mean, no replacing rho or introducing a different arithmetic target.

## B02 exact center-by-rank rearrangement
Expand each z_p=w_p+f_p; the all-w term cancels the mean. For any subset S of P_N of size r>=1 define B_S=e_{k0-r}({w_p:p in P_N minus S}), with e_j elementary symmetric polynomial, e_0=1. Finite regrouping over the k0-element subsets proves
 sum_{q in C_N} D_q(t)
 =sum_{r=1}^{k0} sum_{|S|=r} B_S prod_{p in S} f_p(t).
For squarefree d=prod_{p in S}p and unit m,N, prod f_p(t)=phi(d)^-1 sum_{chi primitive mod d} chi(m)*conj(chi(N)) (or its complex conjugate; both equal real product), since at each prime the nonprincipal characters are all primitive and orthogonality gives f_p. This is literal primitive-conductor rank decomposition of the cluster, not physical cutoff substitution. All original signs retained.

## B03 remove variable extension weights with power-small aggregate error (new)
Let W_N=sum_{p in P_N} w_p. By R133 elementary harmonic estimate W_N=O(1), since sum_p (w_p-1/p)=O(sum_{n>N^t1}1/n²)=O(N^-t1). Set B_r=e_{k0-r}(all w_p). For r<k0, omitted subsets must contain a prime in S; union bound gives
 0<=B_r-B_S<= (sum_{p in S}w_p) W_N^(k0-r-1)/(k0-r-1)! = O_{k0,t1,u1}(N^-t1)
uniform in S; for r=k0 exact equality. For each effective prime tuple m!=N, |m-N|<=C*N and each distinct prime in P_N dividing m-N exceeds N^t1. Hence number of hits <= log(CN)/(t1 log N)=O_{t1,C}(1), uniformly in t. Consequently sum_p |f_p(t)|<=sum z_p + W_N=O(1) and sum_{|S|=r}|prod f_p(t)|<=O(1)^r/r!. It follows that replacing all B_S by B_r costs O(N^-t1) PER TUPLE, not a bound by number of characters or moduli. Since |V|<=1 and number of ordered positive pairs m<=C N is <= C N (1+log(CN)), total signed error of replacement is O(N^(1-t1) log N)=O_A(N/log^A N) for fixed t1>0. Thus
 E_prime(C_N,rho,V)=sum_{r=1}^{k0} B_r M_r(N) + O_A(N/log^A N),
 M_r(N)=sum_{actual prime tuples t} V(t) e_r({f_p(t):p in P_N}).
Uniform in fixed geometry/policy, and constants may be huge since rank fixed. No PNT, additional analytic theorem or assumed distribution. B_r bounded and nonnegative; B_k0=1. Equivalently use primitive conductor d of rank r with the same weights. This simplifies actual extension coefficient dependence to one scalar per rank up to rigorously paid error. If replacing B_r by its limiting constant only, available O(1/log N) is not all-log accuracy; retain literal B_r(N).

## B04 exact remaining target and limits
It suffices to prove uniform O_A(N/log^A N) for all M_r (or directly their weighted sum; individual bounds are not necessary). Low-rank d<=N^(r*u1) may use original licensed conductor/BV returns only after matching their exact source mass, coefficient and masks. Full rank remains high conductor, and the joint signed centered moment is not estimated here. No conclusion from bounded pointwise e_r to all-log decay. The expansion applies to the specified common cluster and original prime pair only, not arbitrary medium owner masses (which may have nonunit m or m=N), other nonclustered fallback, or all lower/marked/switched families. R136 masked proper-power payment and common HB recombination remain valid within their scope. No circular use of the target as an input.

## C01 status
New proved local joint moment A02-A03, scoped CRT average A04 with concrete power reserve; new exact F043 conductor-rank expansion B02 and paid extension-weight error B03 under stated geometry. F041 actual weighted high-frequency joint residual and A10/A14/A19/A21 same-family input suppliers remain OPEN, no W4/G3 closure. F043 M_r joint signed estimate, actual P01/P13/P57/P62 remain OPEN, source margin a>u1 must be verified when applying to a concrete policy. No new external theorem/axiom, no Lean edits, compile, kernel replay or accepted formula. construction_ready=false.
