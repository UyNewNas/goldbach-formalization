# R271 — identity infinity cusp shortcut and payment of ALL proper additive conductors

Baseline R270 87778d3ec103f35e82ac91e422aece9a0f217037; branch compared identical. Design only. Read Part3OriginalPoincareFrame d023330ea7390dd6986e33a2e8e28e8ab6fcbc9c, Part3Gamma0GeneralCuspWidth c43d7e8d256743cb194db57c348da5d0efe987ed, Part3Gamma0GeneralCuspUnitPeriod b910a5450d116e608e70eba9fe7cbd8a3a186cb1, R251 b108e6b9942e8429e146022ddfb528c4dfb5e5af, R254 55584020f4adfbaa079459ff4957aca80f29caa5, R260 31685d808e9939479fedfa3d06889e6364ff2390 and B_EXTERNAL_INPUTS 9bad6a2626cb8d25a7c1ba71bb43f5c738c8eca1. Preserve original frozen 1106, actual rho/keep/tag, raw hTail, four NumericGates/eight ClassicalInputs. No new external input, production edit or acceptance.

## A01 Actual identity infinity frame: bypass general Mobius covariance

Source Part3OriginalPoincareFrame defines originalFrame one = if one then cuspOneMatrix else 1. Its original_eq_framed already simplifies the infinity case with scaling_infty. The actual cuspWidth formula is N / Nat.gcd N ((gamma 1 0).natAbs ^ 2). At gamma=1 and positive N, lower left entry is zero, so width=N/N=1. Unfold normalizedScaling = integralReal gamma * widthDiagonal (cuspWidth N gamma) (...). For gamma=1, integralReal 1=1 and widthDiagonal 1=1 by explicit sqrt(1) entries. Consequently normalizedScaling N hN (originalFrame false)=1 in SL(2,R), frameAction is identity, and normalizedCuspQuotientMap N hN (originalFrame false)=orbitProjection N as functions on H. This is an actual definition-level mathematical derivation. Candidate Lean proof via matrix extensionality, simp on identity entries/Nat.gcd_zero_right, Nat.div_self, Real.sqrt_one, and one_smul; verify lemma names and dependent proof arguments at implementation, no claim compiled.

Then hu and hPDE specialized to false are already global C2 and positive hyperbolic eigen-PDE on chartPullback(U composed orbitProjection) across entire upperDomain. No general Mobius C2 covariance required to obtain global PDE. Do not remove other actual cusp normalization from Fourier rows or trace. For the Green proof, gradient covariance under group action still needed; first derivatives and isometry suffice, not second derivatives. Reuse R270 periodized compact test, existing complex_poincare_unfolding and actual measure. Same actual complete families, nonzero probe acceptance, all eight registered proof terms, and genuine non-diagonal return remain open. This is a shortcut, not a new spectrum theorem.

## B01 Restore actual unit t restriction BEFORE selecting additive conductor

R270 starts from original Q_n(tq) on squarefree n rough (all primes >z), gcd(n,N)=1, q~Q between const*N^.52 and C*N^.6, |t|<=C K,K~N/Q, n~X<=C sqrt N. Original g tuple weight b_g one-bounded, actual rho_g(q) one-bounded, true owner/physical restriction and original B_z(N+tq). Q_n is zero when either t or q nonunit. Thus one may restrict BOTH to units BEFORE splitting the kernel; this does not assume that each Fourier conductor component vanishes separately at nonunits. This is an alternative to R270's split on all t, not an identity of the individual pieces on nonunits.

On units, local factor for p|n is
 1_(tq=-N mod p) - 1/(p-1)
 = [1_(tq=-N mod p)-1/p] - 1/[p(p-1)].
Let C_d(j)=prod_(p|d)(1_(j=-N mod p)-1/p), C_1=1. Expand exactly on the original joint unit carrier:
 Q_n(tq) = sum_(d m=n) mu(m)/(m phi(m)) * C_d(tq).
This is also R270 additive h-unit expansion summed completely: h components mod m give Ramanujan c_m(t)=mu(m) on units, and remaining components give C_d. No need for any t interval L1, common coefficient across g, small/rough factorization, or Brun expansion for this exact new decomposition.

## B02 Pay ALL m>1 in original unexpanded rough mask

For fixed unit t, C_d(tq) periodic in q mod d and complete L1 mass
 sum_(q mod d)|C_d(tq)| = prod_(p|d) 2(1-1/p) <=2^omega(d).
This holds also d=1; t unit d. Drop only positive masks/weights to bound the absolute sum over containing q shell (length <=C Q):
 sum_(actual q)|rho_g(q) B_z(N+tq) C_d(tq)| <= C (Q/d+1)2^omega(d) <= C Q/d *2^omega(d).
Last inequality uses d<=n<=C sqrt N << Q on this selected high shell. Original q-unit condition can be dropped in this positive count; no signed enlargement. Works even with arbitrary owner and t masks and one-bounded mixed weights, provided t count O(K). For fixed g, sum all actual t and proper d (m>1):
 |E_proper,g| <= C K Q/n * sum_(m|n,m>1) 2^omega(n/m)/phi(m).
Since n is z-rough, every m>1 contains a prime >z, hence m>z. Use m/phi(m)<=tau(m), 2^omega(n/m)<=tau(n), #divisors<=tau(n):
 sum_(m|n,m>1) 2^omega(n/m)/phi(m) <= tau(n)^3/z.
Retain b_g in absolute value. R226/R251 fixed harmonic divisor moment sum_g |b_g| tau(n_g)^3/n_g <= C log^C N (fixed original role count and normalized complement tuple multiplicity). Therefore on this selected original carrier
 |E_proper| <= C N log^C N / z.
At actual z with log z~log N/(loglog N)^3, z dominates every fixed log power. This is O_A(N/log^A N) for any fixed A. No z^{-1} absorption of uncontrolled N^o factors: fixed divisor moments essential. No literal Brun c sum, hence no N^o projector cost; proof performed directly with 0<=B_z<=1 before any expansion. This improves R270's d<=N^.39 payment to every proper divisor d<n on the original jointly unit scope. It is a log payment not fixed power saving when m small rough. The earlier R270 pieces defined on all t are not individually identified with this split. No claim of all other F043 carriers.

## B03 Exact full-conductor residual and comparison with earlier expansions

On same actual original carrier,
 E = E_full + O_A(N/log^A N),
 E_full=sum_g b_g sum_(actual t,q units n) rho_g(q) B_z(N+tq) C_n(tq),
where C_n(j)=prod_(p|n)(1_(j=-N mod p)-1/p).
This is pure additive full-conductor Ramanujan sector, with explicit Fourier identity on units
 C_n(tq)=1/n sum_(h unit n) e_n(h(t+N q^{-1})).
Indeed at each prime the nonzero additive sum divided by p is 1_hit-1/p; CRT. Keep original joint t,q unit masks in E_full; C_n itself does NOT vanish on nonunits. No use of the R270 t progression L1 estimate after restoring t unit unless the extra unit restriction is paid (e.g. Mobius at fixed n). The principal and genuine full-conductor correlation still need an estimate, original rho signs unchanged. The mean on the multiplicative unit group is not exactly zero for C_n, so do not claim centered multiplicative identity for it; original Q_n had exact zero mean. Difference between Q_n and C_n is what B02 pays. R251 earlier centered expansion by divisors a is distinct: its coefficient of complementary m is mu(m)/phi(m) times a/n? Explicitly a*lambda(n/a)/n=mu(m)/phi(m). R271 has the stronger additional 1/m factor because local centering is 1/p rather than 1/(p-1) and uses exact CRT product C_d, not a single centered congruence. No inference that all proper a terms of R251 individually vanish. Can use R270 Brun gap transfer on the full original Q_n before any split only where already proved, or apply an independently proved positive envelope to C_n; do not localize old gap error to arbitrary spectral terms. Need actual signed full-conductor reciprocal estimate with owner and raw log-17 plus outer costs; remaining e>1, low shells, no-free/multi-short and exhaustive consumer remain separate.

## Terminal

Verified actual infinity frame shortcut removes general second-order Mobius covariance from this PDE binding. Green and spectral source bindings remain open. F043 exact local recentering pays all proper additive conductors directly on original rough unit high one-free scope with N log^C N/z; full conductor still open. Full87 prior 27408/32768 not re-censused, construction_ready=false. No production Lean edit, compile, kernel replay, acceptance, new external axiom or A/C/G19 changes.
