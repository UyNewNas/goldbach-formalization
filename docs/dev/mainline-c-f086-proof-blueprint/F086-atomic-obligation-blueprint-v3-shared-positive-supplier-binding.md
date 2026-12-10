# F086 v3 — correct the positive switched supplier binding (design only)

Baseline ff68218d49700b64c60cc0f2567d3da0fc8a0c1a. Preserve the exact original U10+U11, K0=67619/10000, n48 endpoint, owner/tag map, original masks, actual positive receiver and ordinary jointPresievedSigma. No Lean edits, no compilation, no new assumptions. This is a proposed correction to the auxiliary upper-sieve implementation choice, not a change to the frozen F086 mathematical statement. Preserve the old conditional theorem and compact coefficient; do not assert its density or PP is proved. Do not mark the original masked terminal accepted from an unmasked S1 result.

## 1. Source-level mismatch

Paper b09e5791235ea2249ebc100db9d728251b276efa:
- proof-library/source/actual-k-density-joint-audit.tex: the reference extended third tree has upper certificate U0=1230679674488580033396846301/180734410032387061618573312. E0=2444205458396424207668787105/361468820064774123237146624 is obtained ONLY after subtracting actual successive fourth, fifth and sixth improvements. It asserts existence of a common finite tree for K>E0, not for the compact third-only coefficient.
- proof-library/source/lichtman-current-upper-density-assembly-20261009.txt blob 3b999533d552b18554c2fd821937e59a7ce47771, sections 0,2,4,5,6: the original positive theorem (U) has K_U=21130429/3125000; it applies to finite fixed labelled nonnegative prime-product families with positive fixed prime exponent floor, fixed finite monomial/order constraints, and an upper normalized unsifted mass bound. The genuine upper policy includes the fourth/fifth/sixth and later adopted improvements, exact same-rho majorant (P), actual support licence and exact signed PP. Section 6 treats sharp geometric domains by positive radial smoothing; arbitrary arithmetic filters are not covered. Its stated theorem is relative to explicit analytic/numerical inputs, not a verified Lean result.
- Exact difference K0-K_U=1017/6250000=0.00016272>0. Verified by integer cross multiplication. Thus if the original actual positive theorem is available, weakening the constant to K0 is valid for nonnegative mass, without new numerical certificates.

Current production code:
- P5ZU1011OriginalFallbackPositive.lean defines rankWeight and signedAP, then eventually_count_le_compact_upper, whose Q/rho are specifically attachedUpperModuli/attachedUpperCoefficient of actualExtendedThirdCompactUpperPolicy e h m N false.
- P5ZU1011OriginalFallbackMass.lean defines harmonicIntegral, eventually_unmasked_mass_le_harmonicIntegral, and eventually_unmasked_count_le_harmonicIntegral with the same fixed compact coefficient.
- P5ZU1011OriginalCountIntegral.lean exists_S1_joint_count_le_saved fixes that coefficient before consuming hden and hswitch.
- P1OriginalFifthJointMeshSchedule.lean has joint buffer/mesh existence, not an actual density realization at K0; P4BDirectPPUpperAssembly.lean eventually_RealB_le_currentK_log_of_actual_density_uniformPP consumes the actual density and PP for the two-prime bad family only, not theorem (U) for rank 4..11.
- ActualExtendedThirdCompactUpperRho.lean actualExtendedThirdCompactUpperPolicy has a frozen third ancestor; it is not the full source upper tree. The source E0/updated K ledger cannot be used as its hden. This is an interface mismatch, not a demonstrated lower bound disproving the compact coefficient's density. The prior cap obstruction continues to apply to the unrestricted compact family.

## 2. Exact F086 application of the original shared positive theorem (U)

Let n be the fixed actual owner grid, E=False for S1, K0 as above, H=singularNormalization N, S=fallbackTuples n N E. Define M_N=mass n N E, J=harmonicIntegral n K0. Both sums are actual source objects; no replacement or enlargement of the negative domain. C_N=sum_(t in S) U11Adaptive.weight N t.

For each k=4..11 use the actual labelled prime tuple u of length k. primeWord lists four marks in ascending order, followed by the canonical ascending primeFactorsList of r. Prefix t=(u0,u1,u2,u3). Its membership is equivalent to:
(a) each slot is prime, each original marked slot lies in chenAdditivePrimeCarrier N, with strictly increasing marks; smallest mark >=N^(417/5000), third mark <N^(19/125), fourth mark <N^(59/250); E=False;
(b) the first four reversed log coordinates lie in one literal owner cell j with chosenTag(gridBox n j)=0, using half-open actual cells, never test dynamic minimum at individual primes;
(c) remaining slots are nondecreasing, each >= the second mark cutoff, with exact weak/strict endpoint read from mem_roughNumbers (do not round or change it), and total product<N.
For k=4 the empty suffix is r=1, all suffix tests vacuous, total product condition retained. If additive carrier adds coprimality/excludes primes dividing N, first verify the literal definition; any such exclusion is paid as the source §6 fixed-rank power-small mass, not a new SW assumption. Distinct prime positions and repeated suffix primes are both retained exactly; no factorial division. Converse uses r=product suffix>0 and uniqueness of sorted prime factorization, not permutation symmetry.

The finite family is indexed by k and actual zero-tag owner j, fixed before N. For every owner the prefix cell walls are single-slot powers of N (monomial constraints), prefix band and product cutoff are monomial constraints, rough suffix and canonical ordering are comparisons of slots. E=False adds no arbitrary arithmetic predicate. For the original paired root only source-defined fixed finite rectangular masks may later be treated by their exact finite union/complement; do not extend to arbitrary E.

rank_product_sum, fallback_count_le_product, rank_support, label_admitted are existing source suppliers in P5ZU1011OriginalFallbackPositive.lean. With F=1 the exact sum of the rank weights is M_N. With F(m)=1_{N-m prime}, the same rank family bounds C_N. The same object serves both mass and count. Source-only type inspection is not an object receipt.

The manuscript theorem (U) yields: for any eps>0, the family count <= (K_U * Jmass + eps) H whenever limsup(log N/N) M_N <= Jmass. Use Jmass=J/K0. Existing eventually_unmasked_mass_le_harmonicIntegral says for every d>0, eventually K0*(log N/N)*M_N<=J+d. This implies the required limsup inequality by dividing by positive K0. Also J>=0: for every d>0 eventual nonnegative left side implies J+d>=0, hence J>=0 by contradiction with d=-J/2 if J<0. Then K_U*J/K0<=J by positive K0 and K_U<=K0. Consequently for every eps>0 eventually even N,
 C_N <= (harmonicIntegral n K0 + eps)*singularNormalization N.
This is the precise switched input needed by F086. It leaves n48 endpoint and all ordinary inputs untouched.

## 3. Implementation-ready derivation of the local adapter (conditional on actual shared supplier)

These are local mathematical steps, not completed Lean declarations. No generic positive framework is to be written if an existing real supplier already has the needed exact type.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| FS01 | literal primeWord, rankWeight witness, rank_support | 4<=k<=11; suffix length=k-4 |
| FS02 | joint_carrier_order, joint_band_and_mask, E=False | exact four-mark carrier, order and bands |
| FS03 | joint_coordinates_cube, owner_mem, owner_eq_of_mem, tupleTag definition | unique actual zero-tag cell membership, equivalence both directions |
| FS04 | mem_roughNumbers, cofactors, primeFactorsList sorted/product properties | suffix factor bounds and order, total product<N |
| FS05 | FS01–04, prime factorization uniqueness | reverse map suffix product gives the exact original label and primeWord; including unit |
| FS06 | FS03–05, finite zero-tag owners and ranks | fixed disjoint labelled monomial/order family equals actual rankWeight (one on owner, zero elsewhere); audit additive carrier separately |
| FS07 | rank_product_sum with F=1 | rank-family mass=M_N |
| FS08 | fallback_count_le_product | C_N<=rank-family prime-output count |
| FS09 | original eventual mass theorem, K0>0, all d>0 | limsup(log N/N) M_N<=J/K0 by division and arbitrary positive d |
| FS10 | FS09 or directly mass>=0, arbitrary d>0 | J>=0 |
| FS11 | exact source U and FS06–09 | actual rank-family prime-output count <=(K_U*(J/K0)+eps)H eventually |
| FS12 | exact integer comparison K_U<=K0, FS10, H>=0 | (K_U*(J/K0)+eps)H <=(J+eps)H |
| FS13 | FS08,FS11,FS12 | exact original switched count endpoint; no compact-only hden/hswitch required |
| FS14 | FS13, ordinary native mean, actual common-beta hpp, hendpoint | original exists_S1_joint_count_le_saved conclusion by its existing delta/4 error algebra; retain quantified b choice, no arbitrary E |

FS04 requires exact type check of suffix sorted and cutoff relation, not just a name match. FS11 is still an upstream mathematical/formal supplier, not a ready leaf. The old conditional compact theorem stays intact; any new production consumer must use the actual shared positive theorem, rather than assert equality of the compact and full coefficients. Use only on the original frozen count target with correct mask.

## 4. What the shared supplier must actually establish

Use existing same-rho majorant and PP machinery, not a fresh proof of F041 or F037 in C. If theorem (U) is not yet exposed, the precise missing shared input is its instance for FS06. A sufficient source-aligned interface is one actual Q,rho from A's finite chosen policy, with actual majorant at cutoff ceil(N^thirdPrefixRho), active Q subset Icc 1 N, |rho|<=1, density <=K0*singularSeries/log N and the same coefficient's signed PP bound on the literal FS06 family. These are a dependency cut, not assumptions to add to a supposedly proved theorem. The density and signed PP must be on the same Q,rho and selected common parameters. A's S1 supplier at a stronger K can be reused if its exact family and coefficient licence match; do not insist on all 87 improvements if already-paid sufficient original scope works. The paper's full U is one admissible source route, not an instruction to expand A or re-run Full87.

Existing P5U6ManuscriptSwitchedPositive.eventually_marked_switch_auxiliary_costs is already generic over Q,rho with Q subset Icc 1 N and unit norm; proof body of eventually_count_le_compact_upper has only one compact-specific scope call, manuscript_compactUpper_active_scope. Reuse the elementary error and exact count/mean algebra with the true supplier if necessary, without asserting an arbitrary replacement coefficient. P4BDirectPPUpperAssembly's two-prime-specific result cannot serve as the general marked-product theorem. FS11 therefore points to F023/F037/F041/F043/F044, actual rank-labelled family and the source §6 smoothing, not to another C-local entire sieve.

The previous high-modulus failure is not automatically repaired by this rebinding. In particular, the full reference carrier exponent Theta=299/500 exceeds Lambda=153/256. A real full-policy factorization must still prove that every actual high-rank coefficient on each required medium length admits the original gates, including inherited inactive histories. Section 4's narrative licence is to be checked against actual finite policy/coefficients; it cannot be used as a substitute for the support proof. If missing, explicitly return the obstruction to the shared supplier, not the no-Medium Brun branch. The existential parameter budget alone does not prove a fixed positive e passes both density and PP. This preserves the V2 correction.

## 5. Remaining gate

F086 DESIGN_OPEN, CONSTRUCTION_LOCKED. The local switched adapter has an explicit source derivation using the correct positive theorem, but FS04/FS06 exact Lean bindings, FS11 shared actual proof, hendpoint (actual H248 and n48 directed aggregate), ordinary real jointAP and original masked terminal remain open. No kernel claims or newly accepted Lean nodes. Compiler service probe returned 429; no compile was launched (design gate prohibits it regardless). No new bulk numerical job. Stop before construction until the remaining actual mathematical obligations, direct and transitive inputs, and exact declaration-level dependencies are frozen.
