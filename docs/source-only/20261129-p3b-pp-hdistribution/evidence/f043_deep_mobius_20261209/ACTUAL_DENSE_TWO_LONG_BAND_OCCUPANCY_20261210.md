# F043 — actual dense two-long band occupancy and payment

Baseline e3ab630396c6ab0d5a0cefef5a901690420bb76a. S1 b=3/4; frozen F041/F043 and S2 unchanged. Source-level mathematical result, not Lean acceptance. This joins the previously separate OWNER_TWO_LONG_BAND_PAYMENT, ONELONG_BAND_OCCUPANCY and NONCLUSTERED_FALLBACK_OBSTRUCTION results on the SAME sequence of targets. The latter already proves dense Full87 fallback support; do not repeat its proof as new credit. The new contribution is a nonempty actual occupied, previously unpaid, dense high physical slice that the existing sharp two-long theorem can pay at a local cap. No general-purpose adapter, no new external assumption.

## 1. An occupied actual row with short endpoint exponent 0.101
Fix the original positive trim,width,zeta,kappa,K in the consumer regime at b=3/4 (width as small as required by the existing existential ceiling). Use the original Full87 parameters of the earlier fallback witness (delta>0, d.m>=1, d.e<=1/10000, omega<=1/60000, ell>0, tau>0). These are the scope of the witness, NOT extra assumptions in hTail. For integers j tending to infinity, by Bertrand choose primes p,r,v in (2^(101j),2^(101j+1)], (2^(339j),2^(339j+1)], (2^(560j),2^(560j+1)]. Set N=2*p*r*v, chart coordinates (p*r,v), both orders zero, literal role lists [mobius,logarithm], block pair ([owner p,owner r],[unit,owner v]). Endpoints A=2^(101j), B=2^(339j), S=2^(560j). Thus log N=(1000j+O(1))*log2. Coordinate exponents tend to .44,.56, product exactly N/2, strict balance .44-.75*.56=.02>0, ordering .44<.56 and original product cutoff for positive fixed trim. Same occupied chart construction as ONELONG_BAND_OCCUPANCY (actual chart sum one, nonzero chart chosen, complete chart scale comparable to N). Chart rough cutoff is N^o(1); all three primes exceed it eventually. p^3<pr and the literal unit Mobius slot pass the original Mobius cutoff. Actual block coefficients at these coordinates are -log r and log v by unique factorization with the specified blocks; no cancellation within the block. Original blockPairWeight nonzero, both block lists belong to the original blockPairBank, first medium slot is p since exponent .101 is strictly inside the original window 3*zeta to 1/3+zeta/4 for zeta<=.001. Choose complementary owner of r*v, witness list [r,1,v], retained xi=0, existing seed. This constructs the actual Row, not a freely chosen abstract exponent vector. Row.ownerBank includes this owner. All constants/parameters fixed before N.

Old wideBrunEligible fails: only two one/log slots r,v, frozen lower product A>N^.09 eventually. Even the continuous full-cap short-mass requirement A<N^.10 fails eventually. Old oneBrunEligible fails: frozen endpoint products A*B and A*S have limiting exponents .44 and .661, both >1/3 (also >.39 for wide-one variant). Thus this row is in the exact unchanged original hTail row domain.

## 2. Dense Full87 fallback on these same targets, not merely N=2^D
Reuse the actual private keeps_cluster_prefix proof in P3BOriginalFull87FallbackWitness and the historical interval/prefix proof in P3BHistoricalThirdFallbackWitness. Let k=32768, a=.5977, b0=.5978. Choose t,u strictly inside a/(k-3)<t<u<b0/(k+2), with [t,u] lying strictly inside a single original historical diagonal mesh cell; this is possible by the exact positive width 18/67106815625 and finiteness of the endpoints. Choose k fixed pairwise disjoint closed positive-length exponent subintervals [a_i,b_i] inside (t,u), separated by fixed positive gaps. For every sufficiently large N from section 1, choose one prime q_i in each (N^a_i,N^b_i]. None can divide N, since N has exactly prime divisors 2,p,r,v and the q_i exponents are near .0000182, while p,r,v have exponents bounded below by .10. All q_i are in the exact rough prime universe. Their sorted word satisfies the same original all-prefix tests as historical_word_outside_medium: max q_i^(k+2)<N^b0<=N^initial, firstStop, firstCoord<=mu, missed historical diagonal cell, eighth coordinate <=.01, both old3 parity tests. These tests depend on the fixed exponent interval, not on N being a power of two or on the consecutive dyadic construction. keeps_cluster_prefix supplies FirstExitValidSelection for literal Full87 policy; same conversion to actual rawSupport as in actual_full87_outside_medium. By rho_one_of_even_raw_word, actual attached rho=+1, small factor 1. By unique factorization each tuple has a different physical q=product q_i.

All q satisfy N^.5977<q<N^.5978, hence C=max(D,R)<q and q<Q eventually. Apply the existing eventually_large_raw_word_in_owner_complement on the actual Row of section 1: q lies outside paidModuli, outside unitSlotModuli and in the exact complementary high cell for every owner (positive tau, ell; fixed moving scale hypotheses already required by this theorem). This is precisely the existing consumer's physical mask, not a new eligibility policy. Equivalently the gates imply 8 log q <=5 log(scale)-(7/32)log N, hence exponent <=153/256+O(1/log N), strictly below .5977 eventually.

The actual coefficient support on the same N sequence is dense in harmonic mass: by unique factorization and the original Mertens bound (or elementary Chebyshev argument already in NONCLUSTERED_FALLBACK_OBSTRUCTION), sum_{q}1/q=product_i sum_{N^a_i<p<=N^b_i}1/p tends to product_i log(b_i/a_i)>0 with all intervals fixed. The prime ratios grow by fixed powers of N, hence outside previous fixed-ratio clustered slices; rank k fixed, hence below 80 loglog N eventually. Any union of the genuinely log-sparse divisor strips paid in ACTUAL_SPARSE_PHYSICAL_MODULI_PAYMENT removes o(1) harmonic mass, so a positive liminf remains. Do not infer practical numerical mass or an effective threshold. On owner of r*v the product mass at x=N/2=prv is nonzero: Row.selected_gate, Row.ownerAtom_beta_eq, Row.mediumMass_eq_divisorSum give the unique selected p and complementary r*v, with unique log slots r,v and unit, nonzero normalized factors and Mellin phases. For these q, gcd(q,N)=1 and q>1, so x not congruent N mod q, gcd(x,q)=1, and the exact primitive centered kernel at x=N/2 is -1/phi(q). Thus there is a nonzero actual elementary summand in the owner sum, not just an abstract index. No claim that the summed discrepancy or mode is nonzero, or a lower bound for it.

## 3. Direct payment on the original band
Set theta=5978/10000, s=102/1000. On the row above A<=N^s eventually. The free two long variables are r and v roles (in the complementary owner convolution, not new variables or a changed sieve). Existing OWNER_TWO_LONG_BAND_PAYMENT source derivation, section 2-4, applies to ALL actual owners in such a row, on the original restricted signed physical modulus subset C<q<=floor(N^theta). It freezes p and the unit, retains owner restriction by right-closed rectangles with thin omitted owner strips, and directly applies P3BSharpTwoLongRough.norm_twoLongJointSignedError_Ioc_rough_le (arbitrary R; exact centered kernel and arbitrary literal rho with norm<=1, N-coprime q). No need for F041 NumericGates on this subdomain. Confirmed s+3theta/2=9987/10000<1, margin 13/10000. First completion term O(N^.9987+o(1)), second original factorial gap term O_A(N/log^A N), plus previously derived owner boundary payment O_A(N/log^A N). For owner accuracy A=19, sum <=13 owners and modeScalar<=36 log^2 gives the target O(N/log^17 N). All row conditions before N: more generally any actual row with two cross-group one/log free slots and frozen product <=N^.102 qualifies for this band, not just the witnessed rows. On these rows split the exact original signed sum at floor(N^.5978); the upper band and all other rows remain. The fixed cap .6 itself does not give the claimed saving. The new band contains a demonstrably nonempty dense original support outside old whole-row Brun and F041 physical eligibility. No inference about actual integral/count margin, global coverage fraction, or F043 closure.

## 4. Actual finite check
Executed local Python 3 with SymPy nextprime/isprime, exact integers and Fraction:
```python
from fractions import Fraction as F
from sympy import nextprime, isprime
k=32768
lo=F(5977,10000)/(k-3); hi=F(5978,10000)/(k+2)
assert F(1,60000)<lo<hi
s=F(102,1000); theta=F(5978,10000)
assert s+F(3,2)*theta<1
assert F(101,1000)>1-F(3,2)*F(3,5)
assert F(101,1000)>F(9,100)
assert F(44,100)>F(1,3)
print('margin',1-s-F(3,2)*theta,'full-cap excess',F(101,1000)+F(3,2)*F(3,5)-1,'fallback width',hi-lo)
for m in (1,2,3):
 p,r,v=(int(nextprime(2**(a*m))) for a in (101,339,560))
 N=2*p*r*v; low=lambda z:1<<((z-1).bit_length()-1)
 A,B,S=map(low,(p,r,v))
 assert A**1000<=N**102 and A**100>N**9 and A**10>N
 assert (A*B)**3>N and (A*S)**3>N
 assert (p*r)**4>v**3 and p*r<v and p**3<p*r
 assert all(isprime(x) for x in (p,r,v))
 print(m,N.bit_length(),A.bit_length()-1,B.bit_length()-1,S.bit_length()-1,'PASS')
```
Actual exit 0:
```
margin 13/10000 full-cap excess 1/1000 fallback width 18/67106815625
1 1002 101 339 560 PASS
2 2002 202 678 1120 PASS
3 3002 303 1017 1680 PASS
```
This checks prime examples and integer inequalities only, not a formal primality certificate or actual 32768-prime Full87 runtime evaluation. The analytic existence proof is independent of these examples. The previous sparse-moduli note claimed a 256-case regression but no executable script/log was supplied in that note; do not count that claimed regression as reproducible evidence in this round.

## 5. Terminal delta / next necessary node
New mathematical scope novelty: verified source-level actual occupied row and nonzero elementary summand on dense high-modulus slice that existing local two-long estimate pays. Previously two-long application was an implication without an actual occupied residual witness; now its intersection with the required target is established. No new Lean declarations or acceptance this round, no F closure, no numerical certificate, no new external inputs, no A/C/G19 changes. The underlying owner-rectangle payment is still source-level and must be audited/formalized before using this slice in a kernel-verified root. Next minimal node: check the actual finite two-long theorem's normalized profile/owner rectangle hypotheses in the pinned environment, and implement only the direct necessary band payment if the exact consumer can use it. Keep dense residual outside this row criterion open; no arbitrary generalizations or claim of whole F043 completion. F041 same-family applicability and matching density remain OPEN.
