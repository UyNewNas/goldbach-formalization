# Direct sub-half PP payment on the original curved upper source (2026-11-30)

Status: **mathematical derivation; new Lean aggregation not yet accepted**.
Do not change F042/P3.6/hUpper status on the strength of this note.
Baseline: PR #16 head 750d510409b05e5e591c7dc926dc329b7346ba6f.
Dependency pins: Lean v4.33.0-rc1, Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1,
goldbach-lean 09b97db5764ade1246bfb77206baa1b124760958.

The four sharp-row modules at the baseline have already been compiled and
kernel-audited. The new proof below uses those theorems, and the existing
ordinary prime BV theorem at the SECOND prime's scale, not at the scale of
the complete product. It avoids the smooth/HB expansion entirely on the
physical sub-half lane. No new external theorem is required.

## 1. Exact target

Fix 0 < b < 1, 0 < kappa < 1, and alpha = 191/384. Write
T_N = 2 N^(1-kappa), L = log N, and

    P = realHalfProductPairs b N T_N.

Thus (m,n) in P iff m,n are primes, m <= n, n^b < m,
T_N <= m*n <= N. Let

    Delta(q) = sum_{(m,n) in P} [
        1_{mn == N (mod q)} - 1_{gcd(mn,q)=1}/phi(q)].

For every fixed A > 0 the target is, with one eventual N threshold,

    sum_{1 <= q <= floor(N^alpha), gcd(N,q)=1} |Delta(q)|
          <= C_(A,b,kappa) N / L^A.                         (PP-low)

This is stronger than the signed error on every subfamily of that range
with |rho(q)| <= 1. It also holds with a separately chosen unit residue at
each q. The centre and exact primitive mean are not replaced by a total
mass or logarithmic-integral main term.

For q >= 1 and gcd(N,q)=1, exact character orthogonality gives

    Delta(q) = 1/phi(q) sum_{chi mod q, chi != chi0}
                 conjugate(chi(N)) sum_{(m,n) in P} chi(mn).

The principal character is precisely the indicated coprime mean.
The modulus 1 error is zero. This uses the pinned charOrthSum and
sum_allCharacters_eq_principal_add_nonprincipal. Ordered pair to product
transport uses P4BLabelledPairDictionary.sum_pairs_eq_source (or its
same-bijection complex version), and
primeProductSignedError_eq_realPhysicalDistributionError. Squares have
multiplicity one. Triangle inequality and |chi(N)| <= 1 reduce PP-low to
the nonprincipal character first moment.

## 2. Exact dyadic partition and power floor

Use right-closed disjoint boxes (U,2U] x (V,2V] with U,V powers of two.
For an integer prime p >= 2 the unique start is 2^log2(p-1).
Restrict to nonempty actual pairBox b N T_N U V U V.
Each side start is <= N, and UV < mn <= N.

Set beta = (1-kappa)*b/(1+b), a = beta/2 > 0.
From n^b < m, n < m^(1/b), hence m*n < m^(1+1/b).
Since m*n >= T_N >= N^(1-kappa), m > N^beta.
As n >= m, both primes exceed N^beta. In a nonempty box,
U,V >= N^beta/2 >= N^a for all sufficiently large N.
There are at most (1+log2 N)^2 <= 9 L^2 such boxes for L >= 1.
The source is partitioned exactly; no boundary error.

Split nonprincipal conductors at R = ceil(L^B), B = A_0+10,
where A_0 is a positive integer >= A. For all high conductors
R < d <= q <= Q := floor(N^alpha), cover them by powers-of-two
shells [D,2D] with D > R/2, D <= Q. Endpoints may overlap in this
nonnegative upper majorant. There are at most 1+log2 N <= 3L shells.
For sufficiently large N, 2Q <= N, R >= 2 and L >= 1.

## 3. High conductor: scalar payment

Use P3BActualPairRowInterval.actual_box_high_shell_le, which was verified
at 8993e6e0293061d14869003cf5d46f4b8770b618. It bounds the physical
all-character shell on the actual box by

    H(Q)^2 * 2(1+log2 V)/D
       * sqrt(LS(U,2D)*U) * sqrt(LS(V,2D)*V),

where H(Q) = sum_{r<=Q} 1/r, and the actual dependency's

    LS(W,2D) = W + [2 ceil(log((2D)^2)/log 2)+12] (2D)^2.

There is no hidden Q-to-d substitution; levelIntervalRow_eq_masked and
levelShellMean_le paid q=d*r with BOTH coefficient masks exactly.
By H(Q) <= 1+log Q <= 2L and log2 V+1 <= 3L, the prefactor
is <= 24 L^3/D. Because log 2 > 1/2 and 2D <= N,

    LS(W,2D) <= W + 88 D^2 L,
    sqrt(LS(W,2D)*W) <= W + 10 D L sqrt(W).

The second inequality follows by squaring nonnegative sides (L>=1).
Expansion gives the shell bound

    <= 2400 L^5 [UV/D + U sqrt(V) + V sqrt(U) + D sqrt(UV)].

Using the actual nonempty box gates,

    UV/D       <= 2N/R,
    U sqrt(V)  = UV/sqrt(V) <= N^(1-a/2),
    V sqrt(U) <= N^(1-a/2),
    D sqrt(UV) <= N^(alpha+1/2) = N^(383/384).

Summing at most 27 L^3 box-shell combinations, the whole high moment
is <= 64800 L^8 [2N/R + 2N^(1-a/2) + N^(383/384)].
R >= L^B, B=A_0+10, so the first term has at least A_0+2
logarithmic saving. The other two terms are <= N/L^A_0 beyond
a fixed threshold by tendsto_nat_log_pow_div_rpow in PowerErrorBudget.
This pays the entire high lane.

## 4. Low conductor: derive the needed SW estimate from already proved BV

No new Siegel--Walfisz theorem is needed. Choose the ordinary prime BV
saving exponent K = A_0 + 3B + 7. Its fixed constant B_K and threshold
are provided by the pinned
AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.standardBombieriVinogradov.
The prefix-max errors are nonnegative. Therefore each individual
d <= panModulusCutoff(X,B_K) has

    max_{y<=X, gcd(c,d)=1} |pi(y;d,c)-li(y)/phi(d)|
       <= C_K X/(log X)^K.                                 (1)

This follows by the singleton/nonnegative-subsum argument and the exact
part3_abs_primeAPError_le_prefix in Part3PrimeAPDistribution. Apply at
X=2V, the second-prime endpoint, not at N. For every nonempty box,
X >= 2 N^a, X <= 2N. Uniformly for 2 <= d <= R,

    R <= floor(sqrt(X)/(log X)^B_K)

for sufficiently large N: indeed R <= 2L^B, log X <= 2L,
sqrt(X) >= N^(a/2), and fixed log powers are o(N^(a/2)).
This argument chooses the threshold once before V, d and row endpoints.

For any nonprincipal character psi modulo d and any interval
(l,u] subset [1,2V], partition the prime character sum by reduced
residue classes. Nonunits contribute zero. The common log-integral
term cancels because sum_{c mod d, (c,d)=1} psi(c)=0.
Subtract the two endpoint estimates (1) to obtain, using |psi(c)|<=1,

    |sum_{l<p<=u} psi(p)|
      <= 2 phi(d) C_K (2V)/(log(2V))^K
      <= 4 C_K a^(-K) d V/L^K.                              (2)

Only the classical prime prefix theorem has been used. The cancellation
of the main term here is NOT replacement of the PP primitive mean;
that mean has already been removed by its exact principal character.

For a nonprincipal chi of physical modulus q and conductor d<=R,
write q=d*r. Its induced character is exactly psi with the cofactor
coprimality mask (levelIntervalRow_eq_masked). In the second prime sum
the mask removes at most omega(r) <= log2 q <= 2L primes, with each
summand of norm <=1. The first prime mask only reduces its absolute
mass. On a box, the allowed n for each m is the single interval from
P3BActualPairRowInterval.window_eq_Ioc. There are at most U first
integers. Consequently

    |sum_{(m,n) in box} chi(mn)|
      <= U (4 C_K a^(-K) R V/L^K + 2L).

At a fixed q, the number of nonprincipal characters with d<=R
is <= sum_{2<=d<=R} phi(d) <= R^2. Exact conductor bijection:
sum_nonprincipal_by_conductor, and primitiveCharacter_card_le_totient_basic.
The coefficient 1/phi(q) is retained. Since sum_{q<=Q} 1/phi(q)
<= H(Q)^2 <= 4 L^2 (sum_inv_totient_le_harmonic_sq), and
U <= N^(1-a) on each box, summing all <=9 L^2 boxes yields

    E_low <= 144 C_K a^(-K) N R^3 L^4/L^K
                 +72 N^(1-a) R^2 L^5.

R <= 2 L^B for L>=1; K=A_0+3B+7 makes the first term
O(N/L^(A_0+3)). The second is O(N/L^A_0) by the strict
gap a>0. This proves the whole low lane.

## 5. Combine and return to the SAME actual rho

Add sections 3 and 4 after the exact orthogonality split. This proves
PP-low at the mathematical level with uniform constants.
If Q=0 the sum is empty. For Q>=1 and any S subset of the displayed
positive coprime moduli, any coefficient of absolute value <=1 satisfies

    |sum_{q in S} rho(q) Delta(q)| <= sum_{q in S}|Delta(q)|
                                  <= C N/L^A.

In particular take the literal corrected P3BCausalTailBV.rho
with its actualSmallRoughModuli, restricted by 1 <= q and
(q:real) < N^(191/384). All nonzero tail histories lie here by
rho_nonzero_history, not just the carrier of a surrogate coefficient.
actualSmallRoughModuli_squarefree and actualSmallRoughModuli_coprime_target
give positivity/coprimality; actualSmallRoughRho_abs_le_one gives the
boundedness. Coefficient zero terms can be removed exactly.
The density side is unchanged from exists_corrected_rho_density_le_old_raw_reserve.
No uniqueness of a tail classifier is needed: select the entire physical
low-range pool, and all tail contributions are included. Its complement
is the precise physical high-range obligation.

## 6. Lean acceptance ledger (no green credit for this note)

Already verified dependencies:
- P3BRowPrefixPrimitiveLS.rowMean_le
- P3BRowIntervalPrimitiveLS.intervalMean_invTotient_shell_le
- P3BRowIntervalConductorPayment.levelShellMean_le
- P3BActualPairRowInterval.actual_box_high_shell_le and window_eq_Ioc
- Part3PrimeAPDistribution.part3_abs_primeAPError_le_prefix
- pinned standardBombieriVinogradov (ordinary primes)
- P4BLabelledPairDictionary.primeProductSignedError_eq_realPhysicalDistributionError
- actualSmallRoughRho_abs_le_one and rho_nonzero_history

New proof obligations, in direct order:
1. Exact character expansion of finitePrimitiveDiscrepancy (with source = realHalfProductSource).
2. Exact right-closed prime box partition and nonempty box scale gates.
3. Shell scalar bound and finite nonnegative high-conductor cover.
4. Uniform low conductor prime interval estimate at X=2V via (1);
   remove cofactor primes and count low characters, then sum (no new SW premise).
5. Combine with the same rho's numerical low-range filter and exact signed split.

Acceptance: pinned compilation of the new aggregation, no sorryAx or
unapproved axioms, independent leanchecker, committed source hashes and CI.
The old raw density K certificate and the distribution of the remaining
physical moduli ABOVE the low-range cap are separate. This note does NOT
prove the full PP theorem for the original beyond-half factorized family,
F042 as a whole, F043, P4B.4 or hUpper.
