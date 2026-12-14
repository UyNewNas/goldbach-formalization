# F086 V4 — same-rho singleton PP tail audit (2026-12-14)

**Status: AUDIT / PROOF-OBLIGATION REDUCTION ONLY.** No F086 root acceptance, no new analytic estimate, and no change to the frozen manuscript coefficient, mask, numerical budget, or external-input boundary.

## 1. Locked F086 object

F086 remains the joint four-prefix upper envelope for (U_{10}+U_{11}), using one effective switched/ordinary upper envelope on all
[
\binom{51}{4}+48\binom{50}{3}=1,190,700
]
ordered rows. H248, the same parent domain, and the complete original coverage are retained.

The current source chain contains an exact finite U10/U11 joint selector and signed overlap divisor dictionary. The historical Member batch 11 receipt for `CurrentChenUpsilon10OverlapDivisorSplit.lean` is reusable: source blob `2f442d94a019e42e2e29e4f580597bb7b4f1cbc0`, standard build and kernel replay passed, 21 public exports audited. The paired multiplicity module contributed 12 more audited exports (33 total across the batch).

The 2026-12-14 commit `ce6d54643c99ba53ea8e432effbda51eabf706b4` records a local strict build of the joint source dependency chain, including `CurrentChenUpsilon1011JointOverlapFiniteMean`. Its own record explicitly leaves inspection of the `#print axioms` output for `sorryAx` pending. Therefore this record is not promoted to F086 acceptance.


A branch-tree recheck after the dependency-audit commit shows that two items in that audit JSON's historical `missing_from_f086_branch_before_vendoring` list are now present in the current branch: `QuotientChenWeightCases.lean` (blob `87ee7d72`) and `CurrentChenUpsilon10OverlapFiniteMean.lean` (blob `3c6907d9`). The old JSON's three-file missing list is therefore stale for those two files. `F043PrimePowerQuotientCases.lean` is still absent from the current F086 branch tree and was not found in the current compile workspace; its exact source must be recovered before source closure can be claimed. The recorded local strict-build claim in the JSON has not been independently reproduced in the current compile environment because its external import closure is incomplete; this is an environment/provenance gap, not a mathematical counterexample.

## 2. The actual same-rho terminal

The most direct current interface is `P5ZU1011SameRhoNativePrimeMeanTransport.lean` (blob `51f67a8dccd2f834beedd85ec42ad39159df5377`). It defines, for the same physical `sigma` and `modulusSupport`:

- `piMain`: the reciprocal-totient physical density main term;
- `singletonPP`: the rank-one `Part3.primeProductSignedError` for that same `sigma`;
- `modulusPrimeCorrection` and `centreCorrection`;
- `primitiveCorrection), combining the two correction payments.

Its theorem `eventually_original_count_upper_primitivePP` leaves `singletonPP` explicitly in the upper bound. The primitive corrections have a separate payment theorem; that payment does **not** bound `singletonPP`.

The density route is represented by `P5ZU1011SameRhoNativePrimeBoxDensity.lean` (blob `ef4fa6c59531cabcb4d489d76f860b2ac1c28dc3`) and `P5ZU1011SameRhoActualMaskDensityIntegral.lean` (blob `a1fe707f1840cbb22a317862f6939254bc6747e8`). Both files are explicitly marked SOURCE ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED. They are candidate suppliers, not accepted evidence.

The alternate exact signed pushforward is `CurrentChenUpsilon1011JointSignedAPPushforward.lean` (blob `b3880508be275205a75ac0cf5c4059201d093f2b`). It groups the original marked tuples by the full physical modulus (q=b d), retaining the original complement mask, overlap multiplicity, and sign inside one coefficient (A(q)). Its bound `abs_fibreCoefficient_le_card` is only a fibre-cardinality bound; the file explicitly asserts no factorized distribution licence.

## 3. What the existing BV supplier pays — and what it does not

`Part3PrimeAPDistribution.lean` (blob `13502fc254e57776f485822a56e529b68e835440`) is explicitly the genuine **below-half physical modulus** prime-AP supplier. It supplies the `panModulusCutoff` range with the genuine logarithmic-integral centre and bounded signed coefficients.

The F086 same-rho native transport separately records a physical support cap (q < N^{153/256}). The exponent (153/256) is greater than (1/2). Consequently the below-half BV supplier cannot, by itself, pay the complete moving support. The remaining obligation is the same-rho signed prime-product error on the part of the actual support beyond `panModulusCutoff`. It must retain the actual `sigma`, residue, owner, mask, and moving support; replacing it by an unrelated divisor weight or a factorized licence would change the target.

A useful *candidate auxiliary lemma*, not yet proved or connected to the native `sigma`, is a uniform fibre bound for the alternate joint pushforward. Under its actual cap hypothesis (q<N^{153/256}), every mark contains four distinct selected primes (p_1<p_2<p_3<p_4), each at least (N^{417/5000}). Since
[
8\cdot\frac{417}{5000} > \frac{153}{256},
]
(q) can have at most seven distinct prime factors at least (N^{417/5000}). For fixed (q), a mark determines an ordered four-tuple of these factors, and its divisor (d=q/(p_1p_2p_3p_4)) is then unique. Thus a coarse candidate bound is
[
|\operatorname{fibre}(q)|\le 7^4=2401.
]
This can turn `abs_fibreCoefficient_le_card` into a constant coefficient bound **for that joint pushforward representation**, once the Lean injection and the precise support cap are proved. It does not prove the long-modulus signed cancellation, and it is not yet an identity with the `sigma` in `P5ZU1011SameRhoNativePrimeMeanTransport`.

## 4. F041/F043 boundary

The current F041 supplier is compiled only relative to its explicit classical inputs. Its actual (hAdm), (hSW), and registered trace/gap/ABL/large-sieve/Pascadi fields still have to be instantiated on one common spectrum and scale. F043 remains OPEN: the full same-rho signed smooth PP estimate still requires real family/mask coverage, moving retained crossing-wall payment, uniform rank/mesh control, and the F041 fixed-group tensor. No direct F041-to-F086 high-modulus provider has been verified.

The 2026-12-06 B handoff independently records both the full F043 estimate and the shared F086 moving long-modulus estimate as OPEN. Finite identities, local cell integrals, and primitive-correction payment do not discharge this signed PP tail.

## 5. Next exact work

1. Inspect and archive the actual `#print axioms` output for the 2026-12-14 joint dependency audit; do not infer an axiom audit merely from successful compilation of the audit file.
2. Make the dependency chain self-contained in the F086 branch and rebuild the downstream chain through `P5ZU1011V4SameRhoReceiver`; preserve exact source/blob identity.
3. Prove the exact identity (or explicitly reject it) between the `sigma` in the native same-rho transport and the grouped `fibreCoefficient` in the joint signed pushforward.
4. Pay the low-modulus part with the existing below-half BV supplier, then prove the remaining moving long-modulus signed estimate for the **same actual rho**. This is the principal open analytic obligation.
5. Only after that bound is available may the already-separated density, H248 mass, and primitive-correction suppliers be assembled into the F086 root.

## 6. Bookkeeping warning

The Library copy of `F_FORMULAS_DAG.md` has an edge-ID collision: the F043 consumer list names F086 as E162, while the F086 input table assigns E162 to F045 (and E163–E165 to F062, F063, F082). Do not use E162 alone as a reliable cross-formula identifier until the DAG is reconciled. This is a bookkeeping defect, not a mathematical change to F086.

**No acceptance promotion:** F086 root remains OPEN. No H248/n48/B48 closure is claimed.


## 7. Direct ALL16 common-beta count-majorant route (2026-12-14)

A second route has now been constructed which avoids proving an identity between the all-prime native Rosser coefficient and the common-beta coefficient. This is not a coefficient identification: it uses the independently derived ALL16 common-beta **count majorant** and its own exact physical coefficient.

The source chain is:
- `P5OriginalJointPresievedCompiler.original_joint_source_upper`: direct count upper for the complete U10+U11 source, including the unchanged fallback and distinct W row, in terms of one `jointPresievedSigma`, its density, signed AP error and centre.
- `P5OriginalJointCommonBetaModel.exists_original_joint_common_beta_model`: chooses one common beta pair before N, E and the tuple; supplies the same-coefficient count upper and the density comparison.
- `P5OriginalJointPresievedCentrePayment.eventually_original_joint_upper_centre_paid` and `P5OriginalJointPresievedNativeReduction.exists_original_joint_presieved_reduction`: pay the centre and density-attachment reserves, reducing the original count to `fallback + li(N) * nativeMean + jointAP + error * H_N`.
- New `P5OriginalJointPresievedLongAP.lean` (source blob `826fa664c48bace015fe04e2a5ff28b1cd878e1f`, commit `f7ab863b879f8ba5012d40f3706f4bc262ccb819`) proves the exact finite split `jointAP = shortAP + longAP`. Its short support is the actual nonzero common-beta physical support; it has the genuine q-coprimality and unit-amplitude bounds, and remains below the original (N^{153/256}) cap. Ordinary BV pays the short part by (C N/(log N)^4), which is absorbed by the unchanged (H_N). The resulting receiver is `exists_original_joint_longAP_reduction`.

Thus the current direct route has reduced F086 to the one exact remaining term:
[
\left|\sum_{q\in S_{\mathrm{joint}},\ q>Q_{\mathrm{BV}}}
  \widetilde\sigma(q)\,\Delta_{\mathrm{AP}}(N,q)\right|
\le \varepsilon H_N,
]
where `\widetilde\sigma` is the actual ALL16 common-beta `jointPresievedSigma`, not the old all-prime native `sigma`. The coefficient, original mask E, full physical modulus, and W/ordinary source partition are retained.

This route **bypasses** the native-vs-common-beta coefficient-difference estimate for the count upper; it does not prove that difference small or identify the two coefficients. The previous native same-rho audit remains valid as a separate route.

### Remaining bridge and acceptance conditions

1. Connect the global `longAP` sum to the exact F043 WholeCell / three-gamma computed tensor, including both ordinary and W source bands, without dropping the original residual sign or source mask.
2. Prove the actual uniform long-modulus signed prime-AP/PP estimate for that tensor. The existing F043 `RestrictedMediumTarget` remains an open analytic obligation; local tensor identities and finite cap payments do not imply it.
3. Restore the exact historical source-only F043 import closure, replay the blocked WholeOrderCore / All16 roles, and compile the WholeCell computed-tensor candidate.
4. Strict-build the new F086 common-beta chain, inspect all `#print axioms`, then connect the resulting long-tail estimate to the density/H248 receiver.

**Status remains SOURCE ONLY / NOT ROOT ACCEPTED.** The new short-tail receiver is not counted as Lean-compiled evidence. The compile service remained unavailable/queued during this turn. F086 root remains OPEN; no H248, n48, or B48 closure is claimed.

## 8. Active rank stabilization and actual rejected fine key

At the fixed common-beta pair, the earlier existential ALL16 slot-affine supplier is now linked to the unique original PairMark using full-modulus injectivity. New candidates:
- `docs/source-only/20261214-f086-long-tensor/src/ImbalancedChen/P5OriginalJointPresievedRemainderRank.lean` (blob `0d926e4055663fb127f171d836f975434b338c57`): every active pair has rank at most the existing rankBound; Cartesian membership and the actual remainder coefficient stabilize for R >= rankBound. The proof does not require ordinary15 membership.
- `docs/source-only/20261214-f086-long-tensor/src/ImbalancedChen/P5OriginalJointPresievedRejectedCell.lean` (blob `c7a7bcfcdc9558fc58bad4c367b8a9be122cd389`): derives actual marked/residual half-open fine cells, common prime-alphabet membership, small-factor support, true owner, nonfallback tag and common cutoff; a nonzero remainder must reject its WholeCell. The six remaining rejection types are prefix geometry, coarse-owner crossing, residual inner-cell failure, residual lower endpoint, residual upper endpoint, and marked lower endpoint.

No arithmetic wall smallness follows from this finite localization. Next prove each actual failure lies in a controlled proper-face reserve, retaining the literal arithmetic mass and the independent prime test; then pay the signed remainder and F043 tensor error. Both files are SOURCE ONLY, blocked by the historical import closure and unavailable cloud compiler (429). No root acceptance or new green count.


## 9. Literal six-way wall localization (2026-12-14)

The fixed-rank active remainder is now localized at its **actual** canonical prime vectors, without assuming the original gates or the cutoff inequalities at the consumer. New candidate files (historical imports still need exact restoration):
- `P5OriginalJointPresievedRejectedCell.lean` strengthened to retain the literal canonical rough word, blob `16aab99aec8c72d2d12626882e983c97f9b5a275`.
- `P5OriginalJointPresievedWallUnion.lean`, blob `d24ce2bfc1b7c04d3b03a9f1840514a31afcb963`: actual adopted-mask rectangle crossing, original prefix faces, actual coarse owner endpoints, proper Rosser affine-row wall, and three cutoff walls. Coordinate width is h=1/(m+1), pair-order width 2h, rough row width ||L||h.
- `P5OriginalJointPresievedActualWall.lean`, blob `c1841e1247d9100b93cdf4f6e9cf713adada9140`: binds the whole disjunction to each original active adopted-mask PairMark at rankBound, using the original arithmetic selector, coarse owner, retained rough gates and canonical residual word. The unmasked low band is preserved. No new wall assumption is an input.

The proof of **arithmetic signed AP payment** remains OPEN. Existing `AffinePrimeWallReserve.exists_actualPrimeAffineWallStrip_mass_lt` controls an actual reciprocal-prime mass at fixed positive coordinate floor, not the independent prime AP error tested against the complete common-beta modulus. In particular a fixed-width harmonic strip mass tending to zero as the width tends to zero is not itself an o(H_N) estimate. Even a bound of the form |AP error(q)| <= C N/(phi(q) log N) would require the remainder's absolute reciprocal-totient mass to be o(1/log N) for that route, or an additional signed/prime-test payment. The finite localization supplies the real wall family but does not establish this saving.

SOURCE ONLY / NO ROOT ACCEPTANCE. Workspace compiler still returns 429; no new Lean replay or green credit. Next: transport the real wall family into the original independent prime-test / cap / proper-face arithmetic reserve and check the common-beta cost, without claiming a harmonic-only bound pays the signed long AP.


## 10. Quantitative arithmetic wall reserve: pointwise Brun + moving-strip fibres

New SOURCE_ONLY candidates:
- `ImbalancedChen/P5OriginalJointPresievedWallBrun.lean` (blob `ac98b3b5a78eff087d3e13205c674593b84bbe0c`): identifies the inclusive prime AP count with the existing primitiveAPPrimes interval at [0,N+1); takes H=2N in the finite common-scale Brun theorem. For q>0 and q<=N^(153/256), log(2N/q)>=(2/5)log N. Thus the count has bound 600 N/(phi(q) log N); the existing true-li estimate gives the absolute AP bound 602 N/(phi(q) log N) eventually. No cancellation or new external distribution input.
- `ImbalancedChen/P5OriginalJointPresievedMovingStrip.lean` (blob `0739815c875cb640815ece34c495f4ac1fff39f1`): finite arithmetic bound for a moving affine strip, via the actual removeNth fibre. If one coefficient v_j is nonzero, possible prime completions have largest/smallest ratio at most exp(2 delta log N / |v_j|). Their reciprocal-(p-1) mass is at most 2(exp(2 delta log N / |v_j|)-1)+1/(N^(a_j)-1). Multiplication by the genuine remaining prime-box mass bounds the whole strip. The estimate retains exact-wall primes and does not assume uniform PNT in shrinking intervals.
- `docs/source-only/20261214-f086-long-tensor/src/ImbalancedChen/P5OriginalJointPresievedWallMassReceiver.lean` (blob `27f637ee542c732b869399824ceb6e49d4234908`): actual signed long remainder is bounded by (602 N/log N) times its exact absolute reciprocal-totient mass. Active support uses the proved candidate physical profile and the literal cutoff.

Mathematical next step, NOT a compiled conclusion: fix the common beta pair, rho>0 and rank bound. The six wall types form a finite collection of nonzero affine forms for fixed coarse owner/rank, including the actual mask faces. Their prime coordinates have a positive floor min(rho,417/5000) (one may decrease it strictly). Uniformly bounded remaining prime-box masses and the quantitative fibre estimate give an O(h log N + N^(-a)) bound per wall when h log N is small. The active beta factor e<B has absolute reciprocal-totient budget O(log N). To transfer this to the actual remainder, prove the exact injection and totient factorization at the original (t,e,d), and finite wall union/owner/rank summation. With moving h <= log^(-4) N, this would give O(log^(-2) N) absolute reciprocal-totient mass and O(N/log^3 N) signed AP payment. No smallness is claimed for a fixed positive h.

CRITICAL quantifier issue: a moving fine mesh is only a candidate repair. The original fixed-mesh local F043 estimates cannot be applied by changing m after N without proving uniformity. One must bind the actual growing bank and its scalar budget to the original log-saving estimate with a single threshold and constants uniform in the moving cells; otherwise the combined proof is not valid. Do not promote F086 or change the frozen target on the basis of this prospective bound. Workspace compiler returned 429. All three new modules remain SOURCE_ONLY.


## 11. Actual common-beta absolute totient mass and moving scalar budget

Three new SOURCE_ONLY modules in docs/source-only/20261214-f086-long-tensor/src/ImbalancedChen:
- P5OriginalJointPresievedWallBetaMass.lean (blob 894745a0f8aa07165a5895b65b8b50034aa810a8). Nonzero original pairWeight implies 0<e<B by the actual selected small Rosser coefficient. Original pair uniqueness pulls the absolute long remainder back to activeLongRemainderPairs with the literal Q cutoff. The two coprimality suppliers split phi(fullPrefix*(e*d)) into phi(fullPrefix)*phi(e)*phi(d). Injective map (t,e,d) -> (e,(t,d)) embeds the actual carrier into Icc 1 floor(B) times its projected roughWallCarrier. Hence remainderAbsTotientMass <= 4*(1+log(max 1 floor(B)))*roughWallMass. The latter counts each actual (t,d) once.
- P5OriginalJointPresievedWallPrimeVectors.lean (blob 0b02bc87e9d389322ce46ac013283b6646cf1cf8). Every projected (t,d) at rankBound has actual prime vectors (slots t,u), canonical residual product d, strictly descending residual slots, and the literal six-way wall witness. Both vectors belong to the positive-floor prime box with a=min(nu*epsilon^2,417/5000)>0 and b=1. Their separate injective prime-word reciprocal products give exactly roughWallWeight. The two words determine (t,d) without multiplicity.
- P5OriginalJointPresievedMovingMeshBudget.lean (blob 98017de5dd1e466ae15278abc60bc47c2edc75db). For proposed m(N)=ceil(log(N)^4), h<=log(N)^(-4), m+1<=3 log(N)^4 for log(N)>=1. The original scalarBudget <= (R+1)(n+1)^4(m+1)^(4+R), hence <= (R+1)(n+1)^4 3^(4+R) log(N)^(4(4+R)). Uniform per-atom saving N/log(N)^(4(4+R)+4) would absorb this scalar cost alone and leave N/log(N)^4; this is an algebraic conditional consumer, not a proof of the required uniform F043 estimate. Other chart/smoothing costs must still be counted.

Next actual wall payment: sum the projected prime-vector masses over the fixed finite ranks, original coarse owners and proper affine row family, with the exact coordinate embeddings and finite covering inequality. Apply movingStripMass_le and the positive floor. Only then derive the O(log^-3) rough wall mass and O(log^-2) absolute physical wall mass. The moving mesh route remains a proposed refinement, not a replacement of the frozen original proof; F043 uniformity and signed distribution are open. No root acceptance, no Lean replay of these three modules. Workspace Compile returned 429; backup system_info and historical read-only task succeeded, but no new compile receipt.


## 12. Fixed-mesh proper-affine wall families (2026-12-14)

The previous proposed moving mesh (m(N)=\lceil\log^4 N\rceil) is NOT needed for the geometric wall-mass step. The existing `exists_actualPrimeAffineWallStrip_mass_lt` theorem is stronger for this purpose: choose a fixed positive strip width first, obtain one uniform threshold for every later N, then choose a fixed sufficiently fine mesh. This order avoids assuming F043 is uniform in a moving mesh. The moving-mesh scalar budget remains an alternative audit, not the current wall-payment route.

New candidates:
- `P5OriginalJointPresievedWallFamilies.lean` (blob `5f1e06e90c020ba482034238f4039d85c52f453a`): finite index types enumerate every marked prefix face, every pair-order face, every one of the 17,572 adopted E0/E1 rectangle faces, every coarse-owner endpoint, every marked zeta face, every nonzero residual Rosser gate for every coarse owner, and both residual cutoff faces. All listed linear forms are proper/nonzero. The actual inequalities map into the corresponding `primeAffineWallStrip` families with widths 2h on marked coordinates and ((2+\sum_g\|row_g\|)h) on residual coordinates.
- `P5OriginalJointPresievedWallStripReserves.lean` (blob `3282a42ad57a34a6a437245fc47d6668e5ba021d`): independently chooses fixed mark and residual strip widths on the common actual prime box ([\min(\rho,417/5000),59/250)), then chooses a fixed mesh after both widths. A finite sum of row norms gives one scale for every rank (r\le R_*). Every actual nonzero adopted-mask remainder pair is pointwise in either the marked-vector paid strip or the canonical rough-vector paid strip.
- `P5OriginalJointPresievedProductWallMass.lean` (blob `84cd1b8e72ee511740f5ced239e8afe70c287f01`): generic exact finite product inequality. For an injective source mapped into (A\times B), if each source pair lies in a marked wall strip or a rough wall strip, its product weight is bounded by
[
(\text{mark strip mass})(\text{rough box mass})+
(\text{mark box mass})(\text{rough strip mass}).
]
Overlapping wall types are allowed; the bound does not assume disjointness.

The common-beta mass projection from item 11 remains valid. To finish (M_{\rm rough,wall}), instantiate the product inequality on each exact residual rank using the canonical `rowSlots` vector, prove the ((t,d)\mapsto(\text{slots}(t),\text{rowSlots}(t,d))) injection and exact product weight, and sum the finitely many rank contributions (0\le r\le R_*). Then combine with the small-beta factor budget and the fixed strip reserves. This finite product-mass aggregation has NOT yet been completed.

All new modules remain SOURCE_ONLY / UNCOMPILED. The compiler queue did not start a new diagnostic task during this turn. No new green credit or root acceptance.


## 12. Reverted the moving-mesh requirement: one fixed mesh after finite wall reserves

A key quantifier repair was found. The previous proposed m(N)=ceil(log^4 N) was unnecessary for the geometric wall payment and would have imposed an unproved uniform-in-moving-cells F043 estimate. The correct manuscript order is the fixed-width/fixed-mesh order already supported by the existing arithmetic reserve:
1. Fix the common beta pair and the finite rank cap R.
2. For the marked four-prime vector, invoke `exists_actualPrimeAffineWallStrip_mass_lt` on the complete finite family `MarkWallIndex n`; all proper forms include the literal adopted E0/E1 rectangles, original prefix/order faces, fixed coarse-owner faces, and marked zeta faces.
3. For each of the finitely many ranks r<=R, invoke the same supplier on `RoughWallIndex r n`; its rows include the true residual Rosser affine gates and both cutoff faces.
4. Choose one fine mesh m after all strip widths are fixed, with 2*step <= marked strip width and (2+sum_g ||row_g||)*step <= each rank's rough strip width. Then choose one common N threshold. This is a finite maximum over r<=R.
5. The F043 geometric/scalar budget now uses a fixed m, so no moving-mesh uniformity is required.

New SOURCE_ONLY candidates:
- `P5OriginalJointPresievedWallFamilies.lean` (blob `5f1e06e90c020ba482034238f4039d85c52f453a`): finite indexed nonzero forms for the complete marked and residual wall families, and transport of each of the six actual rejection cases into the corresponding prime-affine strip. Marked heights are bound to the same fixed common-beta eta.
- `P5OriginalJointPresievedWallReserve.lean` (blob `e093faf324e21e6abd755ded6db16f9431f07fc2`): monotonicity of actual prime strip mass, a generic fixed-mesh selector, and `exists_common_fixed_wall_mesh`. It selects a single m,N0 that pays the marked family and every rank-specific residual family with the exact required widths.
- `P5OriginalJointPresievedWallCarrier.lean` (blob `248c840074f74e14a01724b1309422ded18e91d3`): each actual projected remainder atom has its original marked prime vector and canonical rough prime vector, with exact factorized weight, and lies in one of the fixed finite marked or rank-specific rough wall strips.

This repairs the geometric reserve quantifier and removes the need to alter the frozen mesh or assert moving-cell F043 uniformity. It does NOT yet prove the full projected carrier mass estimate: the remaining step is to sum the product weights over the injective (marked vector, residual vector, rank) image and factor the two wall-union product sums. Only after this product-mass transfer can the common-beta factor and Brun receiver pay the complete remainder.

All new files remain SOURCE ONLY. Compile service was responsive to system_info but new tasks stayed queued and were cancelled before execution; there is no Lean replay or kernel receipt. Root remains OPEN.


## 13. Injective projected carrier pairing and product majorant

New SOURCE_ONLY module:
- `P5OriginalJointPresievedWallPairing.lean` (blob `32e977fd367edb5f75dc9dc7640fa3269930ab16`): chooses the canonical original rough prime word for each projected (t,d) carrier point; packages it with the marked four-prime vector in a dependent sum over ranks r<=R; proves injectivity using the marked slots and the exact residual product d. It identifies the projected coefficient weight exactly with the product of the two reciprocal-prime vector weights.
- The actual projected carrier is a subset of the product of the marked prime box and all rank-specific residual prime boxes, and its support is contained in the union of the marked and residual fixed affine wall families.
- New majorant `roughWallMass_le_wallPairMajorants` bounds the complete projected rough wall mass by the sum of two finite product sums: (marked-wall weight) + (residual-wall weight). The proof retains the original vector words and does not multiply by any artificial permutation/factorial count.

The remaining product factorization is now isolated: expand the dependent rank sum and the two finite Cartesian products. The marked-wall term should factor as marked strip mass times the sum of residual box masses for r<=R; the residual-wall term should factor as the full marked box mass times the sum of rank-specific residual strip masses. Existing `actualPrimeBoxMass_eq_prod` and `tendsto_actualPrimeBoxMass` supply the uniform box-mass bounds. Then the fixed-mesh reserve `actual_wall_family_mass_small` pays both terms, after choosing its epsilon relative to these finite product constants.

No compiler replay has yet been obtained. The carrier-pairing and product-majorant files are SOURCE ONLY; F086 root remains OPEN. No new formal acceptance is claimed.


## 14. Correct literal mesh width and quantitative all-rank wall payment (2026-12-14)

Audit correction to items 12–13: fixed-width strip mass can be made an arbitrarily small CONSTANT, but the absolute common-beta mass estimate loses a factor O(log N) and the pointwise Brun receiver costs N/log N. Consequently those fixed-width reserve statements alone cannot pay o(H_N). The previous suggestion that moving-mesh uniformity was thereby avoided is NOT justified for the full AP error. Further, the original WholeCell fine cells are on [0,1]; their wall width is h=logPrimeMeshStep 0 1 m, not the smaller mesh step on the arithmetic prime box [a,59/250). The prime-box restriction controls the arithmetic mass only. Finally, the item 13 allWallPairs definition uses Finset.univ of a dependent type containing Fin r -> Nat, which is not finite. Do not use that candidate as an accepted supplier.

New source-only repair route (same actual projected coefficient, same E0/E1 mask):
- P5OriginalJointPresievedWallRankAggregate.lean, blob a68f1b1722c4d5917780b1480acde590f151a844: filter the actual finite carrier by d.primeFactors.card, choose the literal residual vector only on that finite subtype, apply the injective product-mass inequality separately at each rank, and sum over r<=R. Uses literal unit mesh widths 2h and (2+sum_g ||row g||)h. No Fintype on the infinite prime-function space, no smaller width.
- ImbalancedChen/P5OriginalJointPresievedQuantitativeStripUnion.lean, blob e01f720df577b99eca1998c922cbd19f246223d1: sum movingStripMass over the actual finite nonzero affine rows. For each row choose one nonzero coordinate, use its integer-completion ratio bound, fixed positive prime floor, and bounded remaining prime-box masses. If delta<=C/log^4 N, the candidate estimate is O(log^-3 N), uniform in the strip height and permitted width. Includes rank zero separately (there are no proper nonzero forms in zero dimensions).
- P5OriginalJointPresievedWallLogPayment.lean, blob b8758680817185a884b1cb7d503809dd1f2667ae: combine finite rank thresholds and product constants, get roughWallMass <= K/log^3 N for every m with h<=log^-4 N and every cutoff Q. The original beta factor budget is <=4(1+nu*epsilon)log N, so absolute physical wall mass is O(log^-2 N). The 602 Brun receiver then gives O(N/log^3 N), hence arbitrary reserve times singularNormalization N.
- Repaired the source-only product cover nonnegativity callback and the marked width enlargement/rough-coordinate properness and index transport in WallFamilies. These edits are not compiled.

All statements in this round are candidate Lean source, NOT kernel receipts. The mathematical intended thin-mesh receiver is now explicit, but no accepted F086 boundary theorem is claimed. The complementary actual WholeCell tensor still requires a uniform F043 estimate at the growing fine mesh, including all scalar/smoothing costs; neither fixed-mesh reserve nor this wall estimate supplies it. Do not treat an arbitrary long cutoff as a factorized analytic admissibility condition. Next check the actual F043 supplier and its chart/atom constants, and restore the historical imports/strict build. Primary compiler 429; backup read-only diagnostic queued and cancelled without execution. Root OPEN.


## 15. Actual signed bank receiver and exact remaining uniform contract (2026-12-14)

New SOURCE_ONLY module `P5OriginalJointPresievedLongBankReceiver.lean`, blob `21f7cbce59f8f9241756fba4dd25cf8d2a4afb8d`, commit `ff7ebabc8f189251301eb8e772e923cb03f9ec17`.

- `actual_long_bank_abs_le` uses the historical computed scalar mass bound for the actual per-key A and the exact beta-attached tensor, not a proxy coefficient.
- `adopted_longAP_abs_le_bank_add_wall` uses the literal adopted mask, original complete-modulus longTest, and original arithmetic remainder; the bound is scalarBudget * D + W.
- `adopted_logFourMesh_longAP_abs_le` consumes the previously derived moving-mesh scalar budget: for fixed rank R and n, if a SINGLE C bounds each complete atom by C*N/log(N)^(4*(4+R)+4), the certified bank is bounded by ((R+1)*(n+1)^4*3^(4+R))*C*N/log(N)^4. The existing candidate wall bound is O(N/log^3 N). Together these would imply the required reserve times H_N.

F043 source audit at f4a0087657e4d31e64b10c11d32eaf3fc1299c39: the manifest explicitly records the revision to actual per-key A, but the beta-attached third gamma bound, scalar mass, capacities and PP estimate are not inferred by that revision. The historical budget source blob 57312e2e14e78ebfb94b23ce15d1e92349b8cad6 does contain the correct beta-attached gamma and scalar mass CANDIDATES; those still require dependency replay. The old F043V4WholeCellComputedTensor blob 6cc4a7613c20325d7a990eb203f1bce0a982179b instead displays the e sum outside the three prime-only convolutions. Do not infer that its three prime-only gamma bounds license the beta-attached group.

The required uniform contract must include the actual choice of A for each certified key, its genuine F043 role/cap licence, the actual beta-attached gamma, the moving alphabet and all chart/smoothing costs. C and N0 must be independent of N and the growing bank; they may depend on fixed manuscript parameters and requested saving. No arbitrary A licence or arbitrary hard physical-cutoff uniformity is established. If the real F043 supplier only controls the uncut AP test, one alternative is to pay the full adopted jointAP first (wall receiver with Q=0, using positivity of active moduli) and recover the long tail by subtracting the already isolated short BV term. This is a route option, not an assertion of a new analytic estimate. It avoids demanding a stronger arbitrary-Q analytic theorem unnecessarily.

Backup compiler system_info and compiler_info returned normally; read-only diagnostic 9e34f5b925574f52b4ba4f4be942d7ed stayed queued and was cancelled without replay. No new kernel receipts or green credit. Do not promote F086; root OPEN. Next: exact historical import restoration and check the actual F043 capacity/chart uniformity and complete atom bound.


## 16. Uncut full AP receiver and native count composition (2026-12-14)

New SOURCE_ONLY module `P5OriginalJointPresievedFullAPReceiver.lean`, blob `3c858d8de1b08092f7aae3e34d0d333d0ba91684`, commit `229018a4fcaff1934e9760372ee6adb2c1b829cd`.

- `actual_bank_abs_le_test` generalizes the existing actual scalar-bank estimate to the literal arbitrary test F, without changing the coefficient.
- `jointAP_eq_uncut_test`, `actual_wall_uncut_eq_zero_cut`, `adopted_jointAP_eq_uncut_bank_add_wall`: the full original AP error splits into the uncut actual beta-attached tensor and the same wall remainder tested at Q=0. The removal of q=0 is justified only on the nonzero wall coefficient, using its true positive physical modulus. No factor cutoff or changed residue.
- `UniformUncutAtomEstimate`: one constant C and one eventual threshold at fixed (n,eta,nu,epsilon); for each N there exists the actual per-key A for the moving mesh, such that all certified complete tensors with the original uncut part3PrimeAPError test satisfy C*N/log(N)^(4*(4+rankBound)+4). This is an OPEN internal proposition, not a new registered analytic input or a proof.
- `eventually_adopted_jointAP_paid_of_uncut_atoms`: combines the scalar budget and Q=0 arithmetic wall payment with independent half reserves to obtain |jointAP| <= reserve*H_N.
- `longAP_abs_le_full_add_short`: optional exact long-tail recovery by the finite partition and ordinary BV, if a downstream consumer actually needs the tail.
- `eventually_original_adopted_count_upper_of_uncut_atoms`: composes with the original native reduction, bypassing the BV split entirely for the count upper. The adopted mask, fallback count, true Li and nativeMean are unchanged. The sufficient contract quantifies over every eligible epsilon because the count model chooses epsilon before N; it is not claimed to be the weakest possible quantifier. A joint construction selecting one epsilon satisfying BOTH the model and atom estimate would also suffice. No numerical native density/fallback or root result is claimed.

F043 chart/smoothing audit (branch pin f4a0087657e4d31e64b10c11d32eaf3fc1299c39):
- F043V4CapConcreteChart blob f406619be89a88af045a169fd46a2a38d79d89b6 defines H(X)=Nat.log 2 X+1; exact chart bank cardinal H(X)^k. F043V4CapPhysicalScale blob 4d445c176390733bb1d262204f8fefa2d082fcf6 derives H(C*N) <= (2/log 2+1)*log N eventually for fixed C. Thus for k<=4+R actual labelled PRIME slots, the chart count costs at most log^(4+R), and the order-three HB order count 3^k is a fixed constant.
- F043V4HBChartBank blob 7603c3d1170be747d097cb44e05c1b812f8df1da proves an exact chart/HB sum, not an analytic saving. If a licensed beta-attached tensor is bounded by that chart bank with the same coefficient and fixed rank, and a proper-power residual is paid separately (or with the same per-chart saving), a sufficient per-chart/per-HB order saving for the F086 atom is log^(-(5*(4+R)+4)), before any further mixed derivative/Mellin/beta losses. This is conditional bookkeeping, not a proven licence. Counting beta as another prime slot, moving its sum outside and treating it as free, or using a different rho is unjustified.
- F043V4CapSmoothEuler blob 355b453dc8e664d109415646b5d936d293cd8acb proves a uniform single-cap payment and Euler derivative bound log^(2*capWidthHalfOrder(A,j)*d) for derivative order d, j=capPhysicalLogOrder k J m (here m is the WEIGHT exponent, not the fine mesh size). It has eventual quantifiers before the physical radius and W, subject to fixed prime floor, complete product bound and modulus conditions. For a fixed number of sharp original caps per atom, telescoping yields a fixed multiplicative loss if each intermediate weight satisfies these exact conditions. This still needs actual frozen caller binding, both interval endpoints, mixed derivatives, independent HB windows and F041 analytic estimates; one must choose the smoothing accuracy before Mellin height and count the resulting derivative loss. Do not add the chart factor twice to the already chart-summed cap payment.
- F043 historical cut still missing three held drafts, including the direct P5TwoFineUnrestrictedOwnerAtoms import. The existing backup diagnostics ecbd17b1542849ff8ca35ee9052c0aa6 and be9edab1be3c4cfd880108c9f54d49e3 are both QUEUED at this read; left untouched because they belong to F043. Primary workspace system/compiler calls return 429. No new kernel receipts and no additional queue task submitted. F086 remains OPEN.


## 17. Common beta budget synchronized with actual ordinary15/W capacities (2026-12-14)

The existing common beta budget guarantees nu*epsilon<=delta/8 on actual tuples. This does NOT imply the ordinary real whole-word beta requirement nu*epsilon<=kappa/16 when kappa<=delta/64. The physical exponent of the small beta is nu*epsilon (not epsilon). Do not claim that the old count selection already fits the analytic capacity margins.

New SOURCE_ONLY modules:
- `P5OriginalJointPresievedAnalyticBetaChoice.lean`, blob `09f6f009fa764638f4e8e9d7870ba16f158de9d6`, commit `8568f5b4f28266d07d4994b5767570dce85982b5`: generalized versions `exists_original_joint_common_beta_model_below` and `exists_original_joint_presieved_reduction_below`. Exact original proof body reuses the lower-level density comparison with min(original epsilonBudget,epsilonMax), where epsilonMax is an arbitrary positive bound chosen BEFORE the common beta construction. Both count and density refer to the same chosen beta. No subsequent shrinking of an already chosen coefficient is used.
- `P5OriginalJointPresievedBetaCapacity.lean`, blob `9953c3e2c148467a3f6d27ffc0b32f8f3f5ae45f`, commit `d505f7d6b31dccc4760a581dbbb0601458f16cee`: define commonAnalyticKappa=kappaMax(n,eta) and analyticBetaMax=kappaMax/(16*nu). Positivity and the actual WholeCell.tag imply common kappa<=cellDelta/64 for every certified key (including empty arithmetic boxes), and the smaller common beta gives nu*epsilon<=kappa/16 and <=cellDelta/4.
- The full beta endpoint envelope is C=N^(nu*epsilon)*c. Apply the existing third-factor cost algebra with the REAL e=B, not an assumed active integer. The ordinary15 envelopes retain margins kappa,kappa,kappa/2. The W envelope uses the LITERAL real-whole-word pre-beta second margin 15*delta/4, not the stronger 4*delta of another W supplier; after attachment the margins are 3*delta,3*delta,4*delta. These are conditional numerical consequences of the existing prime endpoint monomials, not a support/geometry or analytic proof.
- The refined count receiver now requires UniformUncutAtomEstimate only on epsilon<min(original budget,analyticBetaMax). It selects a single beta from the density/count construction before N and then uses the atom supplier at that SAME epsilon. No new registered external input.

Source audit: historical P5ActualSmallBetaMonomialCost blob a862823444d15ded425719e6b8df3bd8b497ccf9; historical P5OriginalWWholeRealAssignment blob 0b7d2c9e8980930310a39b4e04c58cc300082879; ordinary P5OriginalOrdinaryWholeAtomMonomials blob 988b56a3107d75561659c256b662dd6053e7b078 at F086 branch. The F043 attached bridge is now recorded at d1802d4fdb5884f86911f7df39a887b0eacb7b56, candidate blob 5aa728311e08890f66122ff868b5cf2017f04558. It does not close the endpoint licence.

Remaining: derive actual upper-endpoint geometry from certifiedKeys and literal moving mesh, including padded owner endpoints, W ordering, residual cubes and mesh width; bind the real computed occurrenceGroups to both endpoint suppliers and support of the actual nonzero attachedGamma. In particular no claim is made that every element of attachedSupport satisfies e<B: the displayed carrier can contain zero beta weights. The capacity envelope must apply to effective nonzero gamma support. Also verify the real F043 query A/kappa range and analytic estimate; choosing the maximum common kappa here is a sufficient candidate choice only if the original analytic query range permits it (an arbitrary smaller fixed kappa and corresponding smaller beta budget may be required). No weakening of any genuine licence or proof of PP cancellation.

Compiler status: primary Workspace system/compiler calls return 429. Backup F043 diagnostic ecbd17b1542849ff8ca35ee9052c0aa6 finished exit 0 but zero output (no recovered draft can be inferred); be9edab1be3c4cfd880108c9f54d49e3 exit 0 found MathlibNt candidate objects in four roots, no provenance closure established. New F086 read-only diagnostic 3ecb0347296c49e49b965f6d523b99ff submitted to inspect actual direct object availability only; no compile receipt from it. New modules SOURCE_ONLY, root OPEN, zero new formal credit.


## 18. Literal certified WholeCell geometry and effective attached support (2026-12-14)

Three new SOURCE_ONLY modules, all on the same actual common-beta tensor:
- `P5OriginalJointPresievedWholeCellGeometry.lean` blob `2f7a88c1030b1bea7ba51ccff145308e512dda05`, commit `8cc0a97b37cbbdcf93bd66d8f816f7b6171cf951`: use lower endpoint membership (upper endpoint is not a member of the half-open box), owner bounds, translation by h preserving strict anti-order, and rough cubic-prefix inflation at most (r+3)h. Derive late rough upper <= marked upper slot 2 from the original cutoff separation. Take a positive finite minimum of genuine selected owner paddings, with a default 1 for an empty selected bank, and a common width threshold p/(R+3). This is a fixed threshold, not dependent on arithmetic tuples or growing fine keys. The log-four mesh tends to zero; connecting the threshold to an explicit eventual moving-mesh caller is still to replay.
- `P5OriginalJointPresievedComputedCapacity.lean` blob `432fe7662ed61c298ee05a318255d7d188d3ba7c`, commit `bbf4ba01832062da9a515ca17ec365c505bdd5f4`: define computedEndpointFactors from the actual occurrenceGroups, prove branch-specific definitional bindings, invoke original ordinary and W real endpoint monomials from selected-cell certificates and the new geometric width conditions, then consume the full beta envelope. No regrouping based on integer products or choice of a new allocation. The true A query range remains explicit.
- `P5OriginalJointPresievedEffectiveBetaSupport.lean` blob `a4db1c5265a2a50f23ae7dfb2238812fb7e7ae40`, commit `521a0481ac852f715409039576a76e800ecaa6e0`: recover an actual e,d witness of a nonzero attachedGamma via the exact attached_fullq_sum and a singleton test, retaining both nonzero coefficients. Apply the actual raw beta cap and ordered prime product upper bound to get q3<=B*computedEndpointFactors.3. Does not bound every element of the displayed attachedSupport by B. The first two group support transport and complete F043 admissibility/length/analytic estimate remain distinct, as do any required dyadic lower endpoints and mixed derivative bounds.

Read-only object diagnostic 3ecb0347296c49e49b965f6d523b99ff returned exit 0. NativeReduction and JointCommonBetaModel objects were found at /workspace/f028-f029-object-location-20261210.mdDeML/lib; another JointCommonBetaModel object exists in the b-f043 archive. This is location evidence only. Submitted isolated replay of the earlier AnalyticBetaChoice module, task f8b57e49c1034a6ba5c9c4ee5a78938b, with Git blob check, Mathlib pin check, direct dependency hashes and axiom audit. Last state: queued. No full dependency replay is inferred and no new geometry/capacity/support module has been compiled. F086 root OPEN; zero new green credit.


## 19. Effective three-gamma profile and common capacity across the moving bank (2026-12-14)

New SOURCE_ONLY module `P5OriginalJointPresievedEffectiveThreeGroups.lean`, final blob `bb34c0a45a8d6a94d4f353600b6c3ce648b7476c`, commits `5760aba30cc433025724c4447a25929fe711f119`, `49a50d38c483786aeea4262c1ebae20a6f9dc5c1`, `896b9acdbd5c57c921d22834e7fded030bceb560`.
- Recover actual nonzero prime-group product fibres from the original normalized gamma. The actual first two nonzero supports are positive and bounded by a,b from computedEndpointFactors, and the third is positive and bounded by B*c from the nonzero beta witness. The empty prime word contributes product 1. Transport the actual occurrence endpoint products to the label lists of the same tensor; no regrouping.
- `actual_three_gamma_effective_profile` combines these bounds with the three historical candidate unit bounds, on all natural inputs. It is not a claim that the displayed attachedSupport itself is bounded by B*c.
- `eventually_logFourMesh_endpoint_width` consumes the positive finite minimum from section 18 and the literal log-four mesh width; a single eventual threshold works simultaneously over all ranks r<=R and certified keys.
- `eventually_actual_three_group_endpoint_capacity` uses that threshold and the prior analytic-beta budget to obtain common ordinary/W margins kappa,kappa,kappa/2, with kappa=commonAnalyticKappa n eta and C=B*c, for every A in the stated real endpoint query range. This is the numeric capacity certificate; it does not establish that the actual F043 query family uses only this range, nor the effective dyadic endpoint, SW, HB or PP licence.

F043 branch audit pin 8bbb39031dddba638956554f1827a73ed7980d04: candidate F043V4UniformLiveMedium (blob 396a64b0a87dc65ac3463b031b78260efbd469bf), AllGroupLiveWindow (6252709370ad30a13d6bd6ee0a9d0bf6f343ae0d) and AllGroupMediumSW (492f8da3541d0e83818908e4bee10bc45affbd3a) operate on an actual labelled integerChartWeight, complete product of HB occurrences, original firstMedium and retained frequency. Their uniform scale uses the trim N^(1-trim) on that complete integer, NOT the F086 modulus q<N^(153/256). The F086 three-gamma endpoint profile alone does not bind the actual atlas, independent prime-test group, or F043 MediumAtom hAdm/hSW. In particular cannot substitute the small modulus product for the complete PP chart scale. Next bind actual effective gamma to the original independent test/atlas and individual HB occurrence windows, retain full chart/role capacities and uniform thresholds, then address actual F041 spectral inputs and PP estimate. No new external input.

Replay f8b57e49c1034a6ba5c9c4ee5a78938b exited 1 before Lean: source hash precheck emitted 4d9dce80f43a74d8a30897626894355dcd9d320f instead of expected 09f6f009fa764638f4e8e9d7870ba16f158de9d6. The previous here-document transfer may have added a final newline; do not classify as a proof failure. Submitted exact GitHub base64-decoded source replay 6e03a2e937ca43adb736c477c34f4455, with the same hash/pin checks and isolated root; state QUEUED at last read. No Lean proof replay/axiom receipt obtained in this round. F086 root OPEN, acceptance credit 0.


## 20. Actual independent singleton PP and low-prime trim (2026-12-14)

New SOURCE_ONLY modules:
- `P5OriginalJointPresievedSingletonPPBridge.lean`, final blob `f3d102f189dd794c1de4cffb9dca974e54d69654`, commits `41e235225af035dec47bb20cb2b193a39a4a7a97`, `64932eb334e7bfbb93454ba34e1fc6656c577198`: eight candidate theorems. The independent source has rank ONE, the literal inclusive prime prefix [2,N]. On the actual common-beta active physical support, the original singleton PP is the same computed ALL16 bank on the exact primitive test plus the real wall remainder. The true-Li AP sum equals this PP plus (pi(N)-Li(N))*jointDensity minus the modulus-prime correction. No identity with native sigma is used. The uniform global absolute centre difference is bounded by 4(1+log N)|pi(N)-Li(N)|+4(1+log N)^2, using the actual squarefree/unit-amplitude support and reciprocal-totient budget. This is a finite bound; the quantitative pi-Li estimate (e.g. ordinary BV at q=1 after verifying its cutoff) must still be connected, not replaced by a leading-one PNT equivalence. The existing full-PNT/AP supplier, not an invented external input, should be used.
- `P5OriginalJointPresievedSingletonTrim.lean`, final blob `77a455fa587c3134ef46de8ed87259bc2b974593`, commits `26bc6b0a51da0d419d8593339a1679b3adfb82d1`, `352fde2e5903f5479b12b4e4de82a0ea0af2d8ad`: six candidate theorems. Exact rank-one PP prefix split retains the low part. For all q>0, quotient injection in the original residue class gives pi(Y;q,N)<=floor(Y/q)+1. Its primitive mean is at most (Y+1)/phi(q). Hence the absolute signed low part is bounded by Q+8(Y+1)(1+log(max(1,Q))) on actual unit-amplitude support q<=Q. Apply actual Q=floor(N^(153/256)), Y<=N^(1-trim), and the existing power-log absorption. This pays the sharp low-prime prefix for every fixed 0<trim<1, uniformly in the actual pair mask. No atom-count multiplier, no high-modulus AP estimate. The smooth eta transition still requires the weighted version and exact atlas binding; the sharp trim alone is not a full smooth atlas proof.

F043 branch audit pin `de873d8055d6bc2070fe5a3a782819b18ec8e0ca`: `F043V4FixedBetaMediumGates` (40f7f61758c72781d82753766dedff66e2009a0e) uses the existing ordinary delta-scale supplier `P5OriginalOrdinaryWholeAtomMediumGates` (770a0c3cd09d908fc0eff8033145a7db928d6e90), which pays beta with nu0*epsilon<=delta/8 and has residue exponent 7/32. The frozen analytic query is A=innerQuery x U zeta=U*x^(-zeta), with zeta and beta before analytic kappa and trim. The earlier F086 smaller beta/commonAnalyticKappa construction is a sufficient alternative budget for a different numerical lemma, NOT necessary to this original fixed-beta route and must not be substituted for the actual local query. `F043V4LiveMediumAtom` (039626426ae5c9278105d2e40bee78ed152dbd54) is a candidate conditional actual MediumAdmissible and HeadWindow receiver. Requires actual integerChartWeight, atlas/owner dictionary, fixed rank, original first-medium and live three modulus owners; no uniform PP conclusion yet. The independent test now identified here is rank one, with prime p (or complete HB occurrence product after expansion) in (N^(1-trim),N], never q as the PP product. Next attach its exact smooth weight and actual atlas, including all low transition/coprime-centre corrections; use F043's original fixed-beta query and uniform analytic inputs, without strengthening the frozen proof.

Compile replay `6e03a2e937ca43adb736c477c34f4455` exit 1: exact source blob 09f6f009fa764638f4e8e9d7870ba16f158de9d6 verified, Lean 4.33.0-rc1 and Mathlib pin precheck passed. Direct NativeReduction/CommonBetaModel object SHA256 4cb981daf3860b81f731b8aed6bbf146b88367e4d7917e12c6f8984ab49e6efc / 86ca96699079d251751f2882e4302a3462bcae841de667a03020a6a46f49ed1a. Lean stopped at line 1 unknown module prefix MathlibNt; proof body not elaborated. New isolated diagnostic/replay `01b11a5d4ae54d1487131771c7977c70` uses exact base64 source and read-only external namespace links only (no merge of another ImbalancedChen tree), last state: queued. This is a compatibility test, not a full verified source closure. No kernel receipt for the new modules. F086 remains OPEN and zero new acceptance credit.


## 21. Quantitative pi-Li correction and literal smooth singleton trim (2026-12-14)

Three SOURCE_ONLY modules (14 candidate theorems total):
- `P5OriginalJointPresievedPiLi.lean`, final blob `3c4d116623345aed06b31afb1f65ad3a385cebff`, 2 candidate theorems.
- `P5OriginalJointPresievedTrueLiPayment.lean`, final blob `ead99e41c8949fb48ef99d43b57462f508b7731d`, 1 candidate theorems.
- `P5OriginalJointPresievedSmoothTrim.lean`, final blob `fb8c28eacb6c881b45e1a9875a0fe3e706351859`, 11 candidate theorems.
- Source commits 836ffa1761b3f796ba1d693cb0e301a35651439c (true-Li), 8c0544adc769babe4c73ff7046b8e8ea511684f5 (isolated pi-Li), 6a85dda0659cd2ebd08b8b1d36dffcd771f5bb5f (global receiver), 145685b6ebf74c7a974b984231a50453c94c5286 (smooth trim), 3e39f44d68177e2c6bf1457dcbf0ca9c02e1f0df (literal chi partition).
- Use `part3_sum_abs_primeAPError_log_saving 4` and the existing `AnalyticNumberTheory.LargeSieve.PanPrincipal.eventually_one_le_panModulusCutoff` (already used in P5OriginalU5ClassicalBV) at the literal modulus one. This gives |pi(N)-Li(N)|<=C*N/log^4 N, not just leading PNT. The global AP/primitive-PP difference is thus bounded by 8*C*N/log^3 N+4*(1+log N)^2, absorbed by the existing root normalization log-cube and log-square receivers with independent half-reserves. No new analytic input, no per-cell loss. Quantitative argument is a source candidate, not yet kernel-verified.
- The exact historical eta is `ActualEtaPsiOccurrenceBudget.eta(s)=smoothTransition(s-1)`. The independent rank-one prime weight is eta(p/N^(1-trim)), equal to the 20261210 historical primeTrim; the complementary residual has amplitude in [0,1] and vanishes for p>=2*N^(1-trim). Extend the elementary prefix payment to any nonnegative weight <=1 by both congruence and coprime mass monotonicity. Restrict the actual smooth residual to min(N,floor(2*N^(1-trim))) by exact zero extension, and pay the global same-rho sum by N^(153/256)+48*N^(1-trim)*log N. This is o(H_N) for every fixed trim in (0,1); do not use the earlier sharp-trim coefficient 32 for the full smooth transition.
- The original independent singleton PP splits exactly into the retained eta weight and its paid residual. The retained weight admits the exact dyadic partition with the literal historical chi=1-eta, not an unrelated smooth profile. The source chart bank cardinal is Nat.log 2 N+2. This rank-one SOURCE chart count is separate from the modulus-side moving marked+rough key bank (rank 4+r). Do not count the modulus labels as HB source slots. This exact partition is not yet a binding of the historical full HB Atlas (including rough replacement, proper-power correction and Fourier row reindex).
- F043 latest audit pin 848979f83e447c5e8a0992c7fe31154d8ec645ba: candidate AtlasRowDictionary blob acc4de52c7808355a70b26b70db7095149d47843 preserves complete product and bounds HB occurrence dimension by 6 times source rank, conditional on actual row well-formedness. For the independent singleton source the intended occurrence bound is 6, not 6*(4+r); the actual row/owner binding and Fourier restoration still require replay. Use original fixed-beta query A=U*x^(-zeta) and not commonQuery; no new PP estimate.

Compiler: previous task 01b11a5d4ae54d1487131771c7977c70 exit 1, exact source pin and direct object hashes retained; G19 namespace root lacks MathlibNt.SieveTheory.LiLiuPrereqBuchstabBounds.olean. F043 read-only diagnostic 0b5885b83ce944bbbacf701520012036 located the aggregate AnalyticNumberTheory.olean and Buchstab object in the same restored all16-pushforward lib. Submitted one isolated replay 1588c810f8b74885a9d55be5734e25e5 for PiLi and earlier AnalyticBetaChoice, using one historical external root including aggregate objects, no second ImbalancedChen merge and no shared cache writes; per-module exit/hash/axiom audits. Last state: queued. No new kernel receipts; source-only declarations retain zero acceptance credit. F086 root OPEN.


## 22. Exact common-beta rank-one atlas and its actual rough/proper-power reserves (2026-12-14)

New source-only modules (zero new acceptance credit until coherent replay):
- `P5OriginalJointCommonBetaModelBelow.lean`, blob `20f301d1421122e5e021c97e82c511b6b7a15302`, 1 theorem declarations.
- `P5OriginalJointPresievedAnalyticBetaChoice.lean`, blob `03ea5a417cd14df9a2f9f75318962f98d8dade1e`, 1 theorem declarations.
- `P5OriginalJointPresievedSingletonAtlas.lean`, blob `4a55009e104afdd58071b197c4ffa8cbb33e5ca4`, 5 theorem declarations.
- `P5OriginalJointPresievedAtlasProperPower.lean`, blob `f14a21be9ae004560ced6e161b89ba0e1324cdd9`, 9 theorem declarations.
- `f4abb93a1c0572ddd21cd7e75ae08175552f3a14`: constant-one rank-one `Licence` (smooth integer extension only, NOT a complete uniform geometric Family), exact `original_prime_discrepancy_mode_carriers` specialization to actual new jointPresievedSigma and activeSupport, retaining original trim, medium, no-medium, proper-power and rough-prime terms. At every live prime word, its sole coordinate equals its product, lies in (N^(1-trim),N], and has the literal original psi window. Use the existing `independent_test_chart_cutoff_eventual 1 (1-trim)` on that very chart, so roughPrimeReserve is eventually identically zero. This does not delete the proper-power projector or change the physical coefficient.
- `0179253e2b309a09a515dc60799e707aeeeec801`: actual chart-dependent proper-power payment. Identify properChartWords N 1 with singleton lists of the actual inclusive proper-power carrier. Monotonicity of the pinned Mathlib smoothTransition implies antitone chi=1-eta; nonnegative bump and exact chart_partition give sum_js norm(originalChart [b])<=1. Lambda/log and roughWord norm bounds are retained on the real chart-specific rough threshold. Hence norm(sum_js properPowerReserve) <= sum_(proper b<=N) norm(wordKernel [b]). This is not an inference from the older signed unprojected proper-power sum. For b<N the congruence part has at most tau(N-b) moduli, with the exact centre b=N paid separately by |Q|<=N^(153/256). The mean part retains the actual reciprocal-totient sum, <=8 log N. Historical proper-power cardinal bound C*N^(1/2)log N and divisor subpower D*N^(1/4) give global bound (C*D)*N^(3/4)log N+8*C*N^(1/2)(log N)^2+N^(153/256)=o(H_N); C=4/log 2 and D is the existing subpower constant. No chart-count multiplier. The proof is a candidate and must be elaborated/replayed before any acceptance. Uses actual positive cap and unit amplitude, not an additional PP input.
- Latest F043 head f56cfe93712a7c9253742d6602111530baf9d6cc: AtlasTailAssembly (b02d507026cd6cb17595332351be139d5cb3d2cb) and RetainedFrequency (4ed210ea9044bd172ab2bb7488503d65cec34555) are source candidates. They use actual Family, row skeleton, uniform derivative and retained cube bounds. The rank-one unit licence above does not instantiate Family.support for all real u. Next construct the actual smooth ambient extension on the retained independent integer support (or use the exact cap/trim version of the historical row identity), bind the literal row atlas to F043 skeleton and retained Fourier cube; for each local chart/fibre the query A=U*x^(-zeta) must be used with the exact same rho decomposition. Do not silently exchange an A chosen once before the atlas for A dependent on the local HB fibre; the needed equality is finite pushforward on the unchanged q-test, with any smoothing/normalization costs tracked. Full medium/no-medium signed estimate remains OPEN.

Compiler audit: task 1588c810f8b74885a9d55be5734e25e5 failed (exit 1). PiLi stopped at missing LiuPanPrincipalPNT.olean. AnalyticBetaChoice first declaration exists_original_joint_common_beta_model_below elaborated and printed [propext, choice, Quot.sound]; second failed at missing JointNearCapPrimeReserve namespace and originalCubeMassBound, and its reported sorryAx is from the failed elaboration, NOT an accepted theorem. Isolated first declaration in P5OriginalJointCommonBetaModelBelow (commit 7b53d854f6e937318d816a0dab8163adbc22ce8d); original consumer imports it and explicitly imports real reserve module (cfa9fbe3384094f15090a120463f54945305195f). No duplication of the declaration. Tagged isolated strict source/hash/axiom and import replay submitted as F086, ID 196fddbf6e334647af7be333a107bf8f, parallel_safe=true (2 CPU, 4096 MiB, writes under /job, original caches read-only). Last state: failed; WORKDIR=/job/f086-model-below.n23A7U
SOURCE_BLOB=20f301d1421122e5e021c97e82c511b6b7a15302
Lean (version 4.33.0-rc1, x86_64-unknown-linux-gnu, commit 62eed1db4d67327ec8120be05f1a1b0847d74561, Release)
ImbalancedChen/P5OriginalJointCommonBetaModelBelow.lean:1:0: error: object file '/job/f086-model-below.n23A7U/ImbalancedChen/P5OriginalJointCommonBetaModel.olean' of module ImbalancedChen.P5OriginalJointCommonBetaModel does not exist
. No accepted F086 root or new formal credit is inferred; even isolated first-theorem replay does not establish full dependency provenance. No new axiom, no scope expansion.

Tagged replay correction: 196fddbf6e334647af7be333a107bf8f exited 1 at import lookup because /job source namespace shadowed historical ImbalancedChen. Source blob verified; no elaboration in this task. Retry cc5978e40d1d46198ef5745fb6a9ea7b, task_tag=F086, parallel_safe=true, 2 CPU/4096 MiB, uses private directory of file-level links to one historical ImbalancedChen root with new object written separately. State QUEUED at submission. No kernel receipt or source closure yet.


## 23. Exact local A re-query and F043 medium interface (2026-12-14)

New SOURCE_ONLY modules, no kernel receipts:
- `P5OriginalJointPresievedLocalQuery.lean`, blob `a11201dc6e56f28cb1f94876793ae8cd9b08635d`, 6 candidate theorem declarations.
- `P5OriginalJointPresievedLocalMedium.lean`, blob `6ee213bec00fd84567bdb564562a2008f16c4c85`, 2 candidate theorem declarations.
Commits 17f53df8f5e3c57b950528651aedb070c9e6ac85 (local query) and bc8dc4503ed2885f999b6becc4f96c9de931f86c (actual medium receiver).

- Historical computed marked tensor budget blob 57312e2e14e78ebfb94b23ce15d1e92349b8cad6 proves raw_atom_eq_computed_tensor for every real full-q test and every A on certifiedKeys. From the genuine strict-label multiplicity-one lemmas the signed restoring scalar at epsilon=1 equals (-1)^r, not merely absolute value one. Complexify the literal rawAtomLinear by its real and imaginary parts, recover the actual pair-mark sum, and derive the identical signed complex tensor for every H. This proves independence of the COMPLETE signed tensor from A, not independence of individual gamma supports or allocations. Therefore the independent finite HB fibre/test bank can be expanded BEFORE selecting A separately for each fibre/key; the exact wall keeps the full original test sum. No regrouping based on individual q or prime tuples and no absolute value inside the signed tensor.
- F043 sibling pin fcf3396f54b6d2f483f51f48001affd19e8a8975, LiveMediumTensor blob 01914ae03f223a58d7a968b54f937a652e4e15ca. The new LocalMedium module imports that SOURCE CANDIDATE, not an installed/accepted dependency; its literal tensorMode is definitionally the new cellTensorMode. Instantiate the actual local A=innerQuery(localX bs i C,lower(bs i),zeta) before frequency and modulus summation, and use the original independentFibreTest (ordered HB occurrence weights, same mode and primitive residue kernel) with F043 tensorMode_eq_signed_atoms. The resulting actual local owner sum includes BOTH (-1)^r and the original HB log restoration scalar. No claim that the abstract test expansion already equals the actual full retained Fourier integral; no hAdm/hSW or analytic error assumed/proved by this equality.
- Next: exact original rank-one atlas row-bank/skeleton coverage and retained Fourier integral interchange. F043 AtlasTailAssembly/RetainedFrequency are conditional on the geometric Family, whereas singletonUnitLicence is only a constant-one ambient licence, not Family.support for all real u. In particular the literal sharp inclusive upper cap p<=N must not silently become a smooth full-real support bound. Either use the historical exact finite-cap version of the row identity or construct the manuscript-compatible collar and pay its discrepancy before applying Family. The no-medium branch requires its own real supplier; the medium equality is not that estimate. Uniform constants must precede the growing keys and mode/owner indices. No external input added.
- F086 tagged replay cc5978e40d1d46198ef5745fb6a9ea7b still QUEUED (2 CPU, 4096 MiB, parallel_safe=true, task_tag=F086). No duplicate job submitted. Previous partial first-theorem elaboration remains separate from full import replay; no new formal acceptance. F086 root OPEN.
