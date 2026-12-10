# F043 — sparse physical moduli in the actual signed full projection

Baseline 87e5b207c63f9b5d7e961e79ffc9088d452bfc27. S1 b=3/4, original F041/F043/S2 unchanged. Mathematical source-level estimate, NOT a newly compiled Lean theorem or full F043 closure. No new analytic assumption in the target. No new wrapper. The exact remaining consumer is checked_original_upper_from_full_projection_tail. Do not use the payment as an estimate for all moduli.

## 1. Exact scope
Use C=max(D,R), D=floor(N^(191/384)), R=floor(sqrt(N)/log(N)^2097177), Q=floor(N^(3/5)). On the actual owner d define A_d(x)=actualProductCoefficient d x. Use the literal signed physical coefficient with the original cell complement, both cuts, support and rho; outside this support take rho_d=0. By ownerError_le_active_pool (P3BActualTaggedLowConductor) and its proof smallRough_mul_injOn, rho_at_product, coefficient_eq_rank_sign, rho_abs_le_one, every positive modulus is counted at most once, |rho_d|<=1 and N is coprime to every active physical q. By discrepancy_eq_nonprincipal_characters (P3BActualTaggedConductorSplit), positive conductor and the original residue, H_0(q)=d.discrepancy(q) on that support. P3BActualMediumKernel.discrepancy_eq_finiteProductKernel and finiteProductSignedError_mediumProductMass identify the product coefficient and the primitive coprime mean. Thus we may restrict the original sum to any physical subset T of active q in (C,Q], retaining its exact signs. No change of the mask or of the original policy.

Write L=log N, Y=ceil(8192 exp(width) N), choose width smaller than the available existential ceiling and 2width<=baseline(b,trim)-19/100. Source: P3BActualMediumAtomSum.Row.atom_product_mem_widened, Row.ownerAtom_in_family, Row.full_product_eq_selected_complement, selected_gate, ownerAtom_beta_eq, mediumMass_eq_divisorSum; P3BActualMediumFamily.exists_actual_medium_family_nonmodulus_licences; P3BActualHBBlockNorm.norm_blockValue_le; prior OWNER_TWO_LONG_BAND_PAYMENT and FULL_LOW_PROJECTION_ACCEPTANCE. Actual nonzero product x lies in [1,Y]. The existing actualProductCoefficient_norm_le gives |A_d(x)|<=tau(x)^12. The literal occurrence expansion has at most 12 normalized slots, each of modulus <=1, the complementary owner mask only restricts tuples. Every nonzero occurrence is rough at chartRoughness K j (unit factors harmless). Thus also |A_d(x)|<=d_12(x), on rough x. The occupied chart scale v=2^(6K+2)*chartXplus j is between N^.19 and a fixed constant times N, by occupied chart geometry (same argument as P3BActualSmoothRoughCutoff.eventually_chartRoughness_lt_active_prime_coordinates, using the actual nonzero coordinate bounds). Hence log(chartRoughness)=log(v)/(loglog(v))^3 >> L/(log L)^3 uniformly for fixed K,width. This is the original chart cutoff, not the independent physical sieve parameter w.

## 2. Actual coefficient moment
Let d_k count ordered k-factorizations of positive integers. For each prime exponent e, a tuple of r compositions of e into k parts is the collection of marginals of some k^r-cell nonnegative integer array with total e (assign e labelled tokens to each set of k boxes, combine their labels). Therefore d_k(n)^r<=d_(k^r)(n). For rough x the fourth moment is bounded by d_20736(x). For any fixed j,
sum_{x<=Y, x rough at z0} d_j(x)
 <= Y (sum_{n<=Y, n rough at z0} 1/n)^(j-1)
 <= Y (prod_{z0<p<=Y}(1-1/p)^(-1))^(j-1)
 <<_j Y (log Y/log z0)^(j-1).
The last step is the existing classical Mertens product bound. With the original cutoff, sum |A_d|^4 << N (log L)^J for fixed J=3*(20736-1) (constants depend on fixed parameters). Consequently sum |A_d| << N (log L)^(J/4). The much coarser tau^12 bound with d_(2^48) instead also suffices on rough support, changing only J. No numerical or practical finite threshold is claimed.

## 3. Sparse physical payment with no cancellation premise
Let h(T)=sum_{q in T} 1/q. For x!=N set g(x)=sum_{q in T} 1_{q divides x-N}. Then g(x)<=tau(|x-N|). Since q<=Q<=N<=Y, the number of x in [1,Y] with x=N mod q is <=Y/q+1<=2Y/q. Thus sum_{x!=N}g(x)<=2Y h(T). Also sum_{x!=N}g(x)^2<=2 sum_{1<=m<=Y}tau(m)^2 << Y(1+log Y)^3, by tau^2<=d_4 and shifted multiplicity at most two. These moment tools are already used in P3BShiftedAbsoluteMoment and P3BActualFarBetaTruncation.
Holder with factors g^(1/2), |A|, g^(1/2), exponents (2,4,4), gives the exact finite bound
sum_{x!=N}|A_d(x)|g(x) <= (sum g)^(1/2) (sum |A_d|^4)^(1/4) (sum g^2)^(1/4).
Consequently the nonzero-shift congruence contribution is << N*h(T)^(1/2)*L^(3/4)*(log L)^(J/4).
At x=N the contribution is <=Q*tau(N)^12 << N^(.61), by the existing divisor_pow_subpower 12 at exponent .01 (no tau(0), no assumption of exact diagonal cancellation).
For the coprime mean, use 1/phi(q)<=tau(q)/q and weighted Cauchy:
sum_{q in T}1/phi(q) <= h(T)^(1/2)*(sum_{q<=Q}tau(q)^2/q)^(1/2)
 <= h(T)^(1/2)*(1+log Q)^2.
Thus the absolute mean is << N*h(T)^(1/2)*L^2*(log L)^(J/4).
Together, the actual restricted signed error is
|E_d(T)| << N^.61 + N*h(T)^(1/2)*L^2*(log L)^(J/4).
In particular h(T)<<L^(-46) implies |E_d(T)|=O(N/L^19), since (log L)^(J/4)=o(L) for fixed J. Sum <=13 owners and multiply by <=36L^2: O(N/L^17). Constants and eventual threshold are chosen before row and owner; masks may depend on these. This is a genuine paid slice of the old error; the dense complement is still unpaid.

## 4. Two explicit actual slices
(a) Thin divisor strips. For any fixed epsilon>0, real X>=N^epsilon (allowed to depend on row or owner), let T_X be the original active physical moduli possessing a positive divisor d in [X,X(1+L^-48)]. Then
h(T_X)<=sum_{d in interval} (1/d)*sum_{k<=Q/d}1/k
 <=(1+log Q)*(L^-48+1/X)
 = O(L^-47).
This covers q itself in a thin strip near the moving physical cutoff and any rough-factor or divisor-product boundary at a polynomial scale. The same estimate holds for a fixed number of such intervals; for at most O(L^a) intervals choose thickness L^(-48-a) and retain the fixed positive exponent lower bound. It does not justify ignoring an entire fixed-width logarithmic-exponent cell or arbitrary historical tags.
(b) Exceptional rank. Set T_rank to actual active physical q with omega(q)>=ceil(80 loglog N), where omega counts distinct prime factors. Since 2^omega(q)<=tau(q),
h(T_rank)<=2^(-ceil(80 loglog N)) sum_{q<=Q}tau(q)/q
 <= (1+log Q)^2 * L^(-80 log 2) = O(L^-53).
The original q is squarefree. This removes exceptional high total prime-factor count including the small Rosser portion; the rough rank was already bounded at fixed omega(delta). It does NOT imply a fixed finite total rank or prove that remaining small-factor histories are constant. No actual occupied witness in the removed slices was verified this round; the uniform payment is valid even if a slice is empty.

Both slices are disjointly removed by taking their union and its complement, not double counting error: the union obeys the same harmonic bound. The exact remainder to attack is the original E_d restricted to active q outside the union (same rho_d), on the original Brun-excluded rows. Do not claim a positive-size reduction of actual support without a witness. Next use this only where a concrete factor-boundary decomposition needs it; no generic new library. The dense nonclustered high-modulus signed estimate remains the central problem. Existing F041 MediumAdmissible/UniformAuxiliarySW gates do not automatically cover it.

## 5. Finite check and status
Executed Python exact Fraction regression, seed 434310: PASS 256 synthetic cases, 218 thin-divisor incidences, 334 union mask memberships. Each case used even N, Y=2N, Q=floor(N^.6), target-coprime physical moduli, signed rational coefficients and rho in {-1,0,1}, checked the exact signed kernel triangle decomposition and Holder inequality in fourth-power form, plus sum g<=2Y*h(T). This is a finite regression, not a proof of asymptotics or an actual Full87 certificate. No Lean declaration built this turn: the actual new contribution is the sparse slice estimate at source-level; avoid defensive wrappers and do not mark formula closed. Main skill and actual prior verified sources/receipts inspected. No A/C/G19 changes, no new external input; Mertens and divisor moments are existing classical tools. F041/F043 remain OPEN. New accepted Lean declarations 0, new frozen F closures 0, new mathematical payment for precisely specified sparse slices (source-level). Next minimal node: choose a genuinely occupied remaining dense factor pattern and test the original spectral/numeric gates or original one/two-long suppliers on that pattern, retaining actual signed coefficient. No additional peripheral tasks.
