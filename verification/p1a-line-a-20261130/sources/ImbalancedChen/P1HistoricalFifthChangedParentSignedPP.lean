import ImbalancedChen.P1HistoricalFifthChangedParentPhysicalRange
import ImbalancedChen.P4BLabelledPairDictionary
import ImbalancedChen.P4BSmoothPhysicalMassReserve
import ImbalancedChen.P4BSmoothOuterRampRoughness

/-! P1.5: the literal changed-parent coefficient is the difference of two
actual upper attachments on the same prime carrier.  No PP estimate is
asserted for an arbitrary bounded signed coefficient. -/
namespace ImbalancedChen.P1HistoricalFifthChangedParentSignedPP
noncomputable section
open scoped Classical BigOperators
open Part3
open P1HistoricalFifthChangedParentDistributionDecomposition
open P1HistoricalFifthChangedParentCoefficientSupport
open P1HistoricalFifthChangedParentRoughSupport
open P1HistoricalFifthChangedParentDensityPerturbation
open P1HistoricalFifthChangedParentPhysicalRange
open P1HistoricalFifthCommonSourceData
open P2OriginalFourthCapProducerInterface

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

variable (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
  (e : ℚ) (q : ℕ) (chi omega : ℝ)

abbrev oldPolicy (N : ℕ) :=
  oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ)

abbrev commonPolicy (N : ℕ) :=
  P5OriginalCommonRefinedConstructor.policy5
    (sourceData rows4 licensed4 e q chi omega) (N : ℝ)

theorem oldPolicy_even (N : ℕ) (pre : List ℕ) :
    oldPolicy rows4 licensed4 e q chi omega N true pre = true := by
  unfold oldPolicy oldParentOnCommonBasePolicy
  exact UpperPolicyFiniteBridge.firstExitDepthSplicePolicy_even_retained 4 _ _
    (P5OriginalCommonRefinedConstructor.common3_even
      (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
    (fun p => frozenParityRosserPolicy_upper_even 5 _ p) pre

private theorem padded_sum_eq_actual (N cap : ℕ) (w z L : ℝ)
    (P : Bool → List ℕ → Bool) (heven : ∀ pre, P true pre = true)
    (hsub : firstExitRetainedModuli P (roughPrimeUniverse N cap w z) ⊆
      changedParentRoughUnionModuli rows4 licensed4 e q chi omega N cap w z)
    (F : ℕ → ℝ) :
    (∑ d ∈ changedParentPhysicalModuli rows4 licensed4 e q chi omega N cap w z,
      smallRoughRho (actualSmallRosserSupport N cap w)
        (changedParentRoughUnionModuli rows4 licensed4 e q chi omega N cap w z)
        (fun b => (firstExitRetainedCoefficient P (roughPrimeUniverse N cap w z) b : ℝ))
        (actualSmallRosserMinus N cap w L) (actualSmallRosserPlus N cap w L) d * F d) =
    ∑ d ∈ actualSmallRoughModuli (P false) N cap w z,
      actualSmallRoughRho (P false) N cap w z L d * F d := by
  rw [UpperPolicyFiniteBridge.actualSmallRoughRho_eq_firstExitAttachment P heven N cap w z L]
  unfold actualSmallRoughModuli changedParentPhysicalModuli
  rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
    P heven N cap w z]
  apply sum_smallRoughRho_mul_eq_of_rough_enlargement _ hsub
  intro b _hb hnot
  simp [firstExitRetainedCoefficient, hnot]

theorem active_sum_eq_actual_sub (N cap : ℕ) (w z L : ℝ) (F : ℕ → ℝ) :
    (∑ d ∈ changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L,
      (changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
        changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d) * F d) =
      (∑ d ∈ actualSmallRoughModuli (commonPolicy rows4 licensed4 e q chi omega N false) N cap w z,
        actualSmallRoughRho (commonPolicy rows4 licensed4 e q chi omega N false) N cap w z L d * F d) -
      (∑ d ∈ actualSmallRoughModuli (oldPolicy rows4 licensed4 e q chi omega N false) N cap w z,
        actualSmallRoughRho (oldPolicy rows4 licensed4 e q chi omega N false) N cap w z L d * F d) := by
  have hf :
      (∑ d ∈ changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L,
        (changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
          changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d) * F d) =
      ∑ d ∈ changedParentPhysicalModuli rows4 licensed4 e q chi omega N cap w z,
        (changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
          changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d) * F d := by
    unfold changedParentActivePhysicalModuli
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hn
    have hz : changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
          changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hd,h⟩)
    rw [hz, zero_mul]
  rw [hf]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1
  · unfold changedParentCommonPhysicalRho changedParentCommonRoughCoefficient
    exact padded_sum_eq_actual rows4 licensed4 e q chi omega N cap w z L
      (commonPolicy rows4 licensed4 e q chi omega N)
      (P5OriginalCommonRefinedConstructor.policy5_even
        (sourceData rows4 licensed4 e q chi omega) (N : ℝ))
      (by
        change firstExitRetainedModuli (commonPolicy rows4 licensed4 e q chi omega N)
          (roughPrimeUniverse N cap w z) ⊆ _ ∪ _
        exact Finset.subset_union_left) F
  · unfold changedParentOldPhysicalRho changedParentOldRoughCoefficient
    exact padded_sum_eq_actual rows4 licensed4 e q chi omega N cap w z L
      (oldPolicy rows4 licensed4 e q chi omega N)
      (oldPolicy_even rows4 licensed4 e q chi omega N)
      (by
        change firstExitRetainedModuli (oldPolicy rows4 licensed4 e q chi omega N)
          (roughPrimeUniverse N cap w z) ⊆ _ ∪ _
        exact Finset.subset_union_right) F

/-- Exact two-actual-coefficient decomposition for every labelled weight.
It works equally for the sharp source and its smooth approximations. -/
theorem active_PP_eq_actual_sub (N cap : ℕ) (w z L : ℝ)
    (V : (Fin 2 → Fin (N+1)) → ℝ) :
    primeProductSignedError 2 N N
      (changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L)
      (fun d => changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
        changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d) V =
      primeProductSignedError 2 N N
        (actualSmallRoughModuli (commonPolicy rows4 licensed4 e q chi omega N false) N cap w z)
        (actualSmallRoughRho (commonPolicy rows4 licensed4 e q chi omega N false) N cap w z L) V -
      primeProductSignedError 2 N N
        (actualSmallRoughModuli (oldPolicy rows4 licensed4 e q chi omega N false) N cap w z)
        (actualSmallRoughRho (oldPolicy rows4 licensed4 e q chi omega N false) N cap w z L) V := by
  exact active_sum_eq_actual_sub rows4 licensed4 e q chi omega N cap w z L _

/-- The actual sharp changed-parent primitive error is the same labelled PP
expression. In particular this retains the exact coprime mean. -/
theorem sharp_primitive_eq_active_PP (b T : ℝ) (N cap : ℕ) (w z L : ℝ) :
    changedParentPrimitiveError (realHalfProductSource b N T) (fun _ => (1 : ℝ))
      rows4 licensed4 e q chi omega N cap w z L =
    primeProductSignedError 2 N N
      (changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L)
      (fun d => changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
        changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d)
      (P4BLabelledPairDictionary.W b N T) := by
  rw [changedParentPrimitiveError_eq_active_sum,
    P4BLabelledPairDictionary.primeProductSignedError_eq_realPhysicalDistributionError]
  unfold realPhysicalDistributionError
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  simp [finitePrimitiveDiscrepancy, finiteCongruenceMass, finiteCoprimeMass,
    realHalfProductCongruenceMass, realHalfProductCoprimeMass]

/-- Inner smooth counterpart of the existing physical outer ramp.  The
shift by width gives zero on all four walls, including the strict wall. -/
def smoothPhysicalPairInnerRamp (b : ℝ) (N : ℕ) (T width : ℝ)
    (t : Fin 2 → Fin (N+1)) : ℝ :=
  ∏ i : Fin 4, P4B.smoothGateUpperStep width
    (P4B.physicalPairMargins b N T t i - width)

theorem innerRamp_bounds (b : ℝ) (N : ℕ) (T width : ℝ)
    (t : Fin 2 → Fin (N+1)) :
    0 ≤ smoothPhysicalPairInnerRamp b N T width t ∧
    smoothPhysicalPairInnerRamp b N T width t ≤ 1 := by
  unfold smoothPhysicalPairInnerRamp
  exact P4B.finite_gate_ramp_product_bounds Finset.univ _
    (fun i _ => P4B.smoothGateUpperStep_bounds width _)

theorem innerRamp_le_sharp {b T width : ℝ} {N : ℕ}
    (hN : (1 : ℝ) < N) (hT : 0 < T) (hw : 0 < width)
    {t : Fin 2 → Fin (N+1)} (ht : t ∈ labelledPrimeTuples 2 N) :
    smoothPhysicalPairInnerRamp b N T width t ≤ P4BLabelledPairDictionary.W b N T t := by
  have h := P4B.allStrictPhysicalMargins_indicator_le_W (b := b) hN hT ht
  by_cases hs : ∀ i : Fin 4, 0 < P4B.physicalPairMargins b N T t i
  · rw [if_pos hs] at h
    exact (innerRamp_bounds b N T width t).2.trans h
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    have hz : smoothPhysicalPairInnerRamp b N T width t = 0 := by
      unfold smoothPhysicalPairInnerRamp
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (P4B.smoothGateUpperStep_eq_zero hw (by linarith))
    rw [hz]
    exact P4BLabelledPairDictionary.W_nonneg b N T t

/-- Genuine continuous inner profile, with the exact same physical margins. -/
def smoothPhysicalInnerProfile (b : ℝ) (N : ℕ) (T width : ℝ)
    (v : Fin 2 → ℝ) : ℝ :=
  ∏ i : Fin 4, P4B.smoothGateUpperStep width
    (P4B.smoothPhysicalProfileMargin b N T v i - width)

theorem innerRamp_eq_profile (b : ℝ) (N : ℕ) (T width : ℝ)
    (t : Fin 2 → Fin (N+1)) :
    smoothPhysicalPairInnerRamp b N T width t =
      smoothPhysicalInnerProfile b N T width (P4BLabelledLogGeometry.logPoint N t) := rfl

theorem contDiff_innerProfile (b : ℝ) (N : ℕ) (T width : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothPhysicalInnerProfile b N T width) := by
  unfold smoothPhysicalInnerProfile
  apply contDiff_prod
  intro i hi
  exact (P4B.contDiff_smoothGateUpperStep width).comp
    ((P4B.contDiff_smoothPhysicalProfileMargin b N T i).sub contDiff_const)

/-- The PP error equals a weighted actual sieve count minus its *same*
density times the labelled mass, if all nonzero tuples are rough enough.
The integer shift also covers exterior products m > N. -/
theorem pp_eq_sieve_sub_density (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (V : (Fin 2 → Fin (N+1)) → ℝ)
    (hc : ∀ t ∈ labelledPrimeTuples 2 N, V t ≠ 0 →
      ∀ d ∈ Q, Nat.Coprime (labelledProduct t) d) :
    primeProductSignedError 2 N N Q rho V =
      (∑ t ∈ labelledPrimeTuples 2 N, V t *
        physicalDivisorSum Q rho (((N : ℤ) - (labelledProduct t : ℤ)).natAbs)) -
      physicalDensitySum Q rho * (∑ t ∈ labelledPrimeTuples 2 N, V t) := by
  unfold primeProductSignedError
  calc
    _ = ∑ t ∈ labelledPrimeTuples 2 N, V t *
        (∑ d ∈ Q, rho d *
          ((if Nat.ModEq d (labelledProduct t) N then (1 : ℝ) else 0) -
            (if Nat.Coprime (labelledProduct t) d then (1 : ℝ) else 0) /
              (Nat.totient d : ℝ))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = ∑ t ∈ labelledPrimeTuples 2 N, V t *
        (physicalDivisorSum Q rho (((N : ℤ) - (labelledProduct t : ℤ)).natAbs) -
          physicalDensitySum Q rho) := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hv : V t = 0
      · simp [hv]
      · congr 1
        unfold physicalDivisorSum physicalDensitySum
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        have hiff : d ∣ ((N : ℤ) - (labelledProduct t : ℤ)).natAbs ↔
            Nat.ModEq d (labelledProduct t) N := by
          rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
        by_cases hm : Nat.ModEq d (labelledProduct t) N
        · rw [if_pos (hc t ht hv d hd), if_pos hm, if_pos (hiff.mpr hm)]
          ring
        · rw [if_pos (hc t ht hv d hd), if_neg hm, if_neg (fun h => hm (hiff.mp h))]
          ring
    _ = _ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm
        (∑ t ∈ labelledPrimeTuples 2 N, V t)]

/-- A two-sided smooth comparison for one physical upper attachment.
The price is a mass gap times the absolute actual density, NOT a sum of
absolute modulus errors.  Only the two signed PP inputs remain. -/
theorem abs_pp_le_bracketing_errors
    (N cap : ℕ) (w z L : ℝ) (retain : List ℕ → Bool)
    (hL : 1 < L) (hwL : w ≤ L) (hwz : w ≤ z) (hzcap : z ≤ (cap : ℝ))
    (lo V hi : (Fin 2 → Fin (N+1)) → ℝ)
    (hlo : ∀ t ∈ labelledPrimeTuples 2 N, 0 ≤ lo t)
    (hbr : ∀ t ∈ labelledPrimeTuples 2 N, lo t ≤ V t ∧ V t ≤ hi t)
    (hrough : ∀ t ∈ labelledPrimeTuples 2 N, hi t ≠ 0 →
      ∀ d ∈ actualSmallRoughModuli retain N cap w z, Nat.Coprime (labelledProduct t) d) :
    |primeProductSignedError 2 N N (actualSmallRoughModuli retain N cap w z)
        (actualSmallRoughRho retain N cap w z L) V| ≤
      |primeProductSignedError 2 N N (actualSmallRoughModuli retain N cap w z)
        (actualSmallRoughRho retain N cap w z L) lo| +
      |primeProductSignedError 2 N N (actualSmallRoughModuli retain N cap w z)
        (actualSmallRoughRho retain N cap w z L) hi| +
      |physicalDensitySum (actualSmallRoughModuli retain N cap w z)
        (actualSmallRoughRho retain N cap w z L)| *
        ((∑ t ∈ labelledPrimeTuples 2 N, hi t) - ∑ t ∈ labelledPrimeTuples 2 N, lo t) := by
  let Q := actualSmallRoughModuli retain N cap w z
  let rho := actualSmallRoughRho retain N cap w z L
  let K := physicalDensitySum Q rho
  let M := fun U : (Fin 2 → Fin (N+1)) → ℝ => ∑ t ∈ labelledPrimeTuples 2 N, U t
  let C := fun U : (Fin 2 → Fin (N+1)) → ℝ => ∑ t ∈ labelledPrimeTuples 2 N,
    U t * physicalDivisorSum Q rho (((N : ℤ) - (labelledProduct t : ℤ)).natAbs)
  let E := fun U : (Fin 2 → Fin (N+1)) → ℝ => primeProductSignedError 2 N N Q rho U
  have hcop (U : (Fin 2 → Fin (N+1)) → ℝ)
      (hU : ∀ t ∈ labelledPrimeTuples 2 N, 0 ≤ U t ∧ U t ≤ hi t) :
      E U = C U - K * M U := by
    apply pp_eq_sieve_sub_density
    intro t ht hn d hd
    exact hrough t ht (ne_of_gt (lt_of_lt_of_le
      (lt_of_le_of_ne (hU t ht).1 (Ne.symm hn)) (hU t ht).2)) d hd
  have hElo := hcop lo (fun t ht => ⟨hlo t ht, (hbr t ht).1.trans (hbr t ht).2⟩)
  have hEV := hcop V (fun t ht => ⟨(hlo t ht).trans (hbr t ht).1, (hbr t ht).2⟩)
  have hEhi := hcop hi (fun t ht => ⟨(hlo t ht).trans ((hbr t ht).1.trans (hbr t ht).2), le_rfl⟩)
  have hclo : C lo ≤ C V := by
    apply Finset.sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_right (hbr t ht).1
    exact actualSmallRoughRho_divisorSum_nonneg retain N cap w z L
      hL hwL hwz hzcap ((N : ℤ) - (labelledProduct t : ℤ))
  have hchi : C V ≤ C hi := by
    apply Finset.sum_le_sum
    intro t ht
    apply mul_le_mul_of_nonneg_right (hbr t ht).2
    exact actualSmallRoughRho_divisorSum_nonneg retain N cap w z L
      hL hwL hwz hzcap ((N : ℤ) - (labelledProduct t : ℤ))
  have hmlo : M lo ≤ M V := Finset.sum_le_sum fun t ht => (hbr t ht).1
  have hmhi : M V ≤ M hi := Finset.sum_le_sum fun t ht => (hbr t ht).2
  have hpay (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ M hi - M lo) :
      K * x ≤ |K| * (M hi - M lo) := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self K) hx).trans
      (mul_le_mul_of_nonneg_left hx' (abs_nonneg K))
  have hpl := hpay (M V - M lo) (sub_nonneg.mpr hmlo) (by linarith)
  have hph := hpay (M hi - M V) (sub_nonneg.mpr hmhi) (by linarith)
  change |E V| ≤ |E lo| + |E hi| + |K| * (M hi - M lo)
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (E lo), abs_nonneg (E hi)]
  · linarith [le_abs_self (E hi), abs_nonneg (E lo)]

/-- The actual changed-parent sharp error has a signed smooth two-policy
bound on the original source, with a single shared mass gap.  This invokes
neither an unsigned discrepancy estimate nor an unproved smooth PP theorem. -/
theorem abs_sharp_primitive_le_actual_brackets
    (b T width : ℝ) (N cap : ℕ) (w z L : ℝ)
    (hN : (1 : ℝ) < N) (hT : 0 < T) (hw : 0 < width)
    (hL : 1 < L) (hwL : w ≤ L) (hwz : w ≤ z) (hzcap : z ≤ (cap : ℝ))
    (hrough : ∀ t ∈ labelledPrimeTuples 2 N,
      P4B.smoothPhysicalPairOuterRamp b N T width t ≠ 0 →
      Nat.Coprime (labelledProduct t) (sieveProduct N (Nat.ceil z))) :
    let lo := smoothPhysicalPairInnerRamp b N T width
    let hi := P4B.smoothPhysicalPairOuterRamp b N T width
    let old := oldPolicy rows4 licensed4 e q chi omega N false
    let new := commonPolicy rows4 licensed4 e q chi omega N false
    let E := fun retain U => primeProductSignedError 2 N N
      (actualSmallRoughModuli retain N cap w z) (actualSmallRoughRho retain N cap w z L) U
    let D := fun retain => physicalDensitySum
      (actualSmallRoughModuli retain N cap w z) (actualSmallRoughRho retain N cap w z L)
    |changedParentPrimitiveError (realHalfProductSource b N T) (fun _ => (1 : ℝ))
      rows4 licensed4 e q chi omega N cap w z L| ≤
      (|E new lo| + |E new hi| + (|E old lo| + |E old hi|)) +
        (|D new| + |D old|) *
          ((∑ t ∈ labelledPrimeTuples 2 N, hi t) - ∑ t ∈ labelledPrimeTuples 2 N, lo t) := by
  dsimp only
  rw [sharp_primitive_eq_active_PP, active_PP_eq_actual_sub]
  let lo := smoothPhysicalPairInnerRamp b N T width
  let hi := P4B.smoothPhysicalPairOuterRamp b N T width
  let V := P4BLabelledPairDictionary.W b N T
  have hbr : ∀ t ∈ labelledPrimeTuples 2 N, lo t ≤ V t ∧ V t ≤ hi t :=
    fun t ht => ⟨innerRamp_le_sharp hN hT hw ht, P4B.actual_W_le_smoothPhysicalPairOuterRamp hN hT hw ht⟩
  have hbounds (retain : List ℕ → Bool) :=
    abs_pp_le_bracketing_errors N cap w z L retain hL hwL hwz hzcap lo V hi
      (fun t _ => (innerRamp_bounds b N T width t).1) hbr
      (fun t ht hn d hd => (hrough t ht hn).of_dvd_right
        (actualSmallRoughModuli_dvd_sieveProduct_ceil retain N cap w z hwz hd))
  have hn := hbounds (commonPolicy rows4 licensed4 e q chi omega N false)
  have ho := hbounds (oldPolicy rows4 licensed4 e q chi omega N false)
  refine (abs_sub _ _).trans ?_
  linarith only [hn, ho]

open P4BOuterRampRoughness

/-- The actual manuscript cutoff and relaxed walls force both original
prime factors above the entire sieve interval. -/
theorem manuscript_outer_coprime
    {b kappa width theta z : ℝ} {N : ℕ}
    (hb : 0 < b) (hN : 2 ≤ N) (hw : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hz : z ≤ (N : ℝ)^theta)
    {t : Fin 2 → Fin (N+1)} (ht : t ∈ labelledPrimeTuples 2 N)
    (hn : P4B.smoothPhysicalPairOuterRamp b N
      (manuscriptHalfProductCutoff kappa N) width t ≠ 0) :
    Nat.Coprime (labelledProduct t) (sieveProduct N (Nat.ceil z)) := by
  apply coprime_sieveProduct_ceil_of_prime_divisor_rough
  intro ell hell hdvd
  exact hz.trans_lt
    (P4BSmoothOuterRampRoughness.smooth_physical_ramp_nonzero_prime_divisor_rough
      hb hN hw hgap ht hn hell hdvd)

/-- Literal two-sided strip: both ramps can differ only here.  The common
soft support is kept, so unrelated exterior primes are never charged. -/
def twoSidedPhysicalStrip (b : ℝ) (N : ℕ) (T width : ℝ) (i : Fin 4) :
    Finset (Fin 2 → Fin (N+1)) :=
  (labelledPrimeTuples 2 N).filter (fun t =>
    -width < P4B.physicalPairMargins b N T t i ∧
    P4B.physicalPairMargins b N T t i < width ∧
    ∀ j : Fin 4, -width < P4B.physicalPairMargins b N T t j)

/-- Boundary cost is a finite sum of actual two-sided strip cardinalities.
All four original walls, including the closed endpoints, are retained. -/
theorem outer_sub_inner_le_twoSidedStrip_sum
    (b : ℝ) (N : ℕ) (T width : ℝ) (hw : 0 < width)
    {t : Fin 2 → Fin (N+1)} (ht : t ∈ labelledPrimeTuples 2 N) :
    P4B.smoothPhysicalPairOuterRamp b N T width t -
      smoothPhysicalPairInnerRamp b N T width t ≤
      ∑ i : Fin 4, if t ∈ twoSidedPhysicalStrip b N T width i then (1 : ℝ) else 0 := by
  have hhi := P4B.smoothPhysicalPairOuterRamp_bounds b N T width t
  have hlo := innerRamp_bounds b N T width t
  by_cases hgap : 0 < P4B.smoothPhysicalPairOuterRamp b N T width t -
    smoothPhysicalPairInnerRamp b N T width t
  · have hnonzero : P4B.smoothPhysicalPairOuterRamp b N T width t ≠ 0 := by
      intro heq
      rw [heq] at hgap
      linarith only [hgap, hlo.1]
    have hs := P4B.smoothPhysicalPairOuterRamp_nonzero_margin_support hw hnonzero
    have hn : ¬ ∀ i : Fin 4, width ≤ P4B.physicalPairMargins b N T t i := by
      intro hall
      have hinner : smoothPhysicalPairInnerRamp b N T width t = 1 := by
        unfold smoothPhysicalPairInnerRamp
        apply Finset.prod_eq_one
        intro i hi
        exact P4B.smoothGateUpperStep_eq_one hw (sub_nonneg.mpr (hall i))
      linarith only [hhi.2, hinner, hgap]
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    have hmem : t ∈ twoSidedPhysicalStrip b N T width i :=
      Finset.mem_filter.mpr ⟨ht, hs i, hi, hs⟩
    calc
      _ ≤ 1 := by linarith only [hhi.2, hlo.1]
      _ = (if t ∈ twoSidedPhysicalStrip b N T width i then (1 : ℝ) else 0) :=
        (if_pos hmem).symm
      _ ≤ _ := Finset.single_le_sum
        (f := fun j : Fin 4 => if t ∈ twoSidedPhysicalStrip b N T width j then (1 : ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
  · exact (le_of_not_gt hgap).trans
      (Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num))

theorem massGap_le_twoSidedStrip_cards
    (b : ℝ) (N : ℕ) (T width : ℝ) (hw : 0 < width) :
    (∑ t ∈ labelledPrimeTuples 2 N, P4B.smoothPhysicalPairOuterRamp b N T width t) -
      (∑ t ∈ labelledPrimeTuples 2 N, smoothPhysicalPairInnerRamp b N T width t) ≤
      ∑ i : Fin 4, ((twoSidedPhysicalStrip b N T width i).card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ labelledPrimeTuples 2 N, ∑ i : Fin 4,
        if t ∈ twoSidedPhysicalStrip b N T width i then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun t ht => outer_sub_inner_le_twoSidedStrip_sum b N T width hw ht
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      have heq : (labelledPrimeTuples 2 N).filter
          (fun t => t ∈ twoSidedPhysicalStrip b N T width i) =
          twoSidedPhysicalStrip b N T width i := by
        ext t
        constructor
        · exact fun h => (Finset.mem_filter.mp h).2
        · intro h
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, h⟩
      rw [heq]
      simp

/-- Concrete 1106 cutoff specialization.  The original sharp source has
a bound by four signed PP errors for actual upper coefficients and one
geometric strip payment.  No abstract roughness premise remains. -/
theorem abs_manuscript_primitive_le_fourPP_add_strip
    (b kappa width theta : ℝ) (N cap : ℕ) (w z L : ℝ)
    (hb : 0 < b) (hN : 2 ≤ N) (hw : 0 < width)
    (hgap : 2 * width ≤ baseline b kappa - theta)
    (hz : z ≤ (N : ℝ)^theta)
    (hL : 1 < L) (hwL : w ≤ L) (hwz : w ≤ z) (hzcap : z ≤ (cap : ℝ)) :
    let T := manuscriptHalfProductCutoff kappa N
    let lo := smoothPhysicalPairInnerRamp b N T width
    let hi := P4B.smoothPhysicalPairOuterRamp b N T width
    let old := oldPolicy rows4 licensed4 e q chi omega N false
    let new := commonPolicy rows4 licensed4 e q chi omega N false
    let E := fun retain U => primeProductSignedError 2 N N
      (actualSmallRoughModuli retain N cap w z) (actualSmallRoughRho retain N cap w z L) U
    let D := fun retain => physicalDensitySum
      (actualSmallRoughModuli retain N cap w z) (actualSmallRoughRho retain N cap w z L)
    |changedParentPrimitiveError (realHalfProductSource b N T) (fun _ => (1 : ℝ))
      rows4 licensed4 e q chi omega N cap w z L| ≤
      (|E new lo| + |E new hi| + (|E old lo| + |E old hi|)) +
        (|D new| + |D old|) *
          (∑ i : Fin 4, ((twoSidedPhysicalStrip b N T width i).card : ℝ)) := by
  dsimp only
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hT : 0 < manuscriptHalfProductCutoff kappa N :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (zero_lt_one.trans hNr) _)
  have h := abs_sharp_primitive_le_actual_brackets rows4 licensed4 e q chi omega
    b (manuscriptHalfProductCutoff kappa N) width N cap w z L
    hNr hT hw hL hwL hwz hzcap
    (fun t ht hn => manuscript_outer_coprime hb hN hw hgap hz ht hn)
  dsimp only at h
  refine h.trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left
  · exact massGap_le_twoSidedStrip_cards b N _ width hw
  · positivity

end
end ImbalancedChen.P1HistoricalFifthChangedParentSignedPP
