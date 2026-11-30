import ImbalancedChen.P1HistoricalFifthChangedParentRationalSourceBridge
import ImbalancedChen.P5ActualCommonRefinedRange

/-!
P1.5: the actual active changed-parent physical moduli, not the padded
display carrier, obey the manuscript's inflated level.  The old hybrid
policy has the same common third branch and a weakly smaller fifth cap.
-/
namespace ImbalancedChen.P1HistoricalFifthChangedParentPhysicalRange
noncomputable section
open scoped Classical BigOperators
open P1HistoricalFifthChangedParentDistributionDecomposition
open P1HistoricalFifthChangedParentPrimitiveSelector
open P1HistoricalFifthChangedParentRoughSupport
open P1HistoricalFifthChangedParentCoefficientSupport
open P1HistoricalFifthChangedParentDensityPerturbation
open P1HistoricalFifthCommonSourceData
open P1HistoricalFifthParentExcessControl
open P2OriginalFourthCapProducerInterface
open P5Z.ActualCommonRefinedRange
open P5Z.OriginalFifthPhysicalRange

attribute [local irreducible] ImbalancedChen.P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

theorem oldParent_approval_implies_common
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega N : ℝ) (hN : 1 ≤ N)
    (positive : Bool) (pre : List ℕ)
    (hp : oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega N positive pre = true) :
    P5OriginalCommonRefinedConstructor.policy5
      (sourceData rows4 licensed4 e q chi omega) N positive pre = true := by
  by_cases h4 : pre.length ≤ 4
  · simpa only [oldParentOnCommonBasePolicy, P5OriginalCommonRefinedConstructor.policy5,
      firstExitDepthSplicePolicy, if_pos h4] using hp
  · cases positive with
    | true =>
      simp [P5OriginalCommonRefinedConstructor.policy5, firstExitDepthSplicePolicy, h4,
        frozenParityRosserPolicy, ancestorFrozenPolicy]
    | false =>
      have hi : ordinaryRosserPrefixAdmissible false
          (oldParentFifthLevel rows4 licensed4 e q chi omega N (rosserAncestor 5 pre)) pre := by
        simpa [oldParentOnCommonBasePolicy, firstExitDepthSplicePolicy, h4,
          frozenParityRosserPolicy, ancestorFrozenPolicy,
          ordinaryParityRosserPolicy, oddFirstExitPolicy] using hp
      have hlevel : oldParentFifthLevel rows4 licensed4 e q chi omega N (rosserAncestor 5 pre) ≤
          P5OriginalCommonRefinedConstructor.level5
            (sourceData rows4 licensed4 e q chi omega) N (rosserAncestor 5 pre) := by
        unfold oldParentFifthLevel P5OriginalCommonRefinedConstructor.level5
        exact Real.rpow_le_rpow_of_exponent_le hN
          (sub_nonneg.mp (common_fifth_excess_nonneg rows4 licensed4 e q chi omega N
            (rosserAncestor 5 pre)))
      have ha := ordinaryRosserPrefixAdmissible_mono false pre hlevel hi
      simpa [P5OriginalCommonRefinedConstructor.policy5, firstExitDepthSplicePolicy, h4,
        frozenParityRosserPolicy, ancestorFrozenPolicy,
        ordinaryParityRosserPolicy, oddFirstExitPolicy] using ha

theorem changedParentRoughUnionModuli_lt_theta
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (N cap : ℕ) (w z : ℝ) (he : 0 ≤ e) (hN : 2 ≤ N)
    {b : ℕ} (hb : b ∈ changedParentRoughUnionModuli rows4 licensed4 e q chi omega N cap w z) :
    (b : ℝ) < (N : ℝ) ^ (299/500 : ℝ) := by
  let P := P5OriginalCommonRefinedConstructor.policy5
    (sourceData rows4 licensed4 e q chi omega) (N : ℝ)
  let R := (N : ℝ) ^ (299/500 : ℝ)
  let U := roughPrimeUniverse N cap w z
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hR : 1 < R := Real.one_lt_rpow hNr (by norm_num)
  have hcommon : b ∈ firstExitRetainedModuli P U := by
    change b ∈ firstExitRetainedModuli P U ∪ firstExitRetainedModuli
      (oldParentOnCommonBasePolicy rows4 licensed4 e q chi omega (N : ℝ)) U at hb
    rcases Finset.mem_union.mp hb with hc | ho
    · exact hc
    · obtain ⟨chosen, hsub, hvalid, hprod⟩ :=
        (mem_firstExitRetainedModuli_iff_validSelection _ _ b).mp ho
      exact (mem_firstExitRetainedModuli_iff_validSelection _ _ b).mpr
        ⟨chosen, hsub, validSelection_mono _ _
          (oldParent_approval_implies_common rows4 licensed4 e q chi omega (N : ℝ) hNr.le)
          [] chosen true hvalid, hprod⟩
  obtain ⟨chosen, hsub, hvalid, hprod⟩ :=
    (mem_firstExitRetainedModuli_iff_validSelection _ _ b).mp hcommon
  have hv := validSelection_mono P (ordinaryParityRosserPolicy false R)
    (actualPolicy5_implies_root (sourceData rows4 licensed4 e q chi omega)
      he (N : ℝ) hNr.le) [] chosen true hvalid
  have hroot : b ∈ firstExitRetainedModuli (ordinaryParityRosserPolicy false R) U :=
    (mem_firstExitRetainedModuli_iff_validSelection _ _ b).mpr ⟨chosen, hsub, hv, hprod⟩
  rw [ordinaryParityRosserRetainedModuli_eq false R hR U
    (roughPrimeUniverse_pairwise_gt N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) (by simp [U])] at hroot
  exact ((mem_ordinaryRosserRetainedModuli_iff false R hR U
    (roughPrimeUniverse_pairwise_gt N cap w z)
    (fun _ hp => mem_roughPrimeUniverse_prime hp) b).mp hroot).2.1

/-- The exact signed difference is zero when its small factor is out of level.
No positivity or sign simplification of the difference is imposed. -/
theorem changedParent_active_factor_lt_L
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) (N cap : ℕ) (w z L : ℝ)
    {a b : ℕ} (ha : a ∈ actualSmallRosserSupport N cap w)
    (hb : b ∈ changedParentRoughUnionModuli rows4 licensed4 e q chi omega N cap w z)
    (hne : changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L (a*b) -
      changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L (a*b) ≠ 0) :
    (a : ℝ) < L := by
  have hsmall := fun d hd => actualSmallRosserSupport_smallPrimeSupportedAt N cap w (d := d) hd
  have hrough := fun d hd => changedParentRoughUnionModuli_roughPrimeSupportedAt
    rows4 licensed4 e q chi omega N cap w z (d := d) hd
  unfold changedParentCommonPhysicalRho changedParentOldPhysicalRho at hne
  rw [smallRoughRho_mul hsmall hrough _ _ _ ha hb,
    smallRoughRho_mul hsmall hrough _ _ _ ha hb] at hne
  by_contra h
  have hm : actualSmallRosserMinus N cap w L a = 0 := by
    by_contra hn
    exact h (actualSmallRosserMinus_active hn).2.1
  have hp : actualSmallRosserPlus N cap w L a = 0 := by
    by_contra hn
    exact h (actualSmallRosserPlus_active hn).2.1
  apply hne
  simp [smallRoughPairCoefficient, signAttachedCoefficient, hm, hp]

/-- Nonzero coefficients, not all padded moduli, have strict physical range. -/
theorem changedParent_activePhysicalModulus_lt_inflatedTheta
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) (N cap : ℕ) (w z L eps : ℝ)
    (he : 0 ≤ e) (hN : 2 ≤ N) (heps : eps ≤ 1/1000)
    (hL : L ≤ (N : ℝ)^eps) {d : ℕ}
    (hd : d ∈ changedParentPhysicalModuli rows4 licensed4 e q chi omega N cap w z)
    (hne : changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
      changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d ≠ 0) :
    (d : ℝ) < (N : ℝ)^(599/1000 : ℝ) := by
  change d ∈ smallRoughModuli (actualSmallRosserSupport N cap w)
    (changedParentRoughUnionModuli rows4 licensed4 e q chi omega N cap w z) at hd
  rcases Finset.mem_image.mp hd with ⟨⟨a,b⟩, hab, rfl⟩
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  have haL := changedParent_active_factor_lt_L rows4 licensed4 e q chi omega N cap w z L ha hb hne
  have hbR := changedParentRoughUnionModuli_lt_theta rows4 licensed4 e q chi omega N cap w z he hN hb
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hNr
  calc
    ((a*b : ℕ) : ℝ) = (a : ℝ)*(b : ℝ) := Nat.cast_mul _ _
    _ ≤ (N : ℝ)^eps*(b : ℝ) := mul_le_mul_of_nonneg_right (haL.le.trans hL) (Nat.cast_nonneg _)
    _ < (N : ℝ)^eps*(N : ℝ)^(299/500 : ℝ) :=
      mul_lt_mul_of_pos_left hbR (Real.rpow_pos_of_pos hN0 _)
    _ = (N : ℝ)^(eps + 299/500) := by rw [Real.rpow_add hN0]
    _ ≤ (N : ℝ)^(599/1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith)

def changedParentActivePhysicalModuli
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) (N cap : ℕ) (w z L : ℝ) : Finset ℕ :=
  (changedParentPhysicalModuli rows4 licensed4 e q chi omega N cap w z).filter
    (fun d => changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
      changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d ≠ 0)

theorem changedParentActivePhysicalModuli_subset_Icc
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) (N cap : ℕ) (w z L eps : ℝ)
    (he : 0 ≤ e) (hN : 2 ≤ N) (heps : eps ≤ 1/1000)
    (hL : L ≤ (N : ℝ)^eps) :
    changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L ⊆
      Finset.Icc 1 (Nat.floor ((N : ℝ)^(599/1000 : ℝ))) := by
  intro d hd
  have ⟨hm, hn⟩ := Finset.mem_filter.mp hd
  have hpos := changedParentPhysicalModuli_pos rows4 licensed4 e q chi omega N cap w z hm
  have hr := changedParent_activePhysicalModulus_lt_inflatedTheta rows4 licensed4 e q chi omega
    N cap w z L eps he hN heps hL hm hn
  exact Finset.mem_Icc.mpr ⟨hpos, (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr hr.le⟩

/-- Exact signed primitive error on the restricted active carrier. -/
theorem changedParentPrimitiveError_eq_active_sum
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) (N cap : ℕ) (w z L : ℝ) :
    changedParentPrimitiveError S weight rows4 licensed4 e q chi omega N cap w z L =
      ∑ d ∈ changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L,
        (changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
          changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d) *
        finitePrimitiveDiscrepancy S weight N d := by
  unfold changedParentPrimitiveError changedParentActivePhysicalModuli
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro d hd hn
  have hz : changedParentCommonPhysicalRho rows4 licensed4 e q chi omega N cap w z L d -
      changedParentOldPhysicalRho rows4 licensed4 e q chi omega N cap w z L d = 0 := by
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hd,hne⟩)
  rw [hz, zero_mul]

open Filter
open P1HistoricalFifthChangedParentRationalSourceBridge

theorem abs_changedParentPrimitiveError_le_active_discrepancy
    (S : Finset ℕ) (weight : ℕ → ℝ)
    (rows4 : Finset ProducerRow) (licensed4 : ProducerRow → Prop)
    (e : ℚ) (q : ℕ) (chi omega : ℝ) (N cap : ℕ) (w z L : ℝ) :
    |changedParentPrimitiveError S weight rows4 licensed4 e q chi omega N cap w z L| ≤
      ∑ d ∈ changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L,
        |finitePrimitiveDiscrepancy S weight N d| := by
  rw [changedParentPrimitiveError_eq_active_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro d hd
  have hm := (Finset.mem_filter.mp hd).1
  rw [abs_mul]
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right
      (changedParentPhysicalRho_difference_abs_le_one rows4 licensed4 e q chi omega N cap w z L hm)
      (abs_nonneg (finitePrimitiveDiscrepancy S weight N d)))

/-- Curved-source reduction on the *actual active* moduli: the former
whole-display inclusion hypothesis is eliminated by the proven range. -/
theorem eventually_abs_changedParentPrimitiveError_rational_le_activeGridRectangles
    {num den k : ℕ} (hden : 0 < den)
    (hb : 0 < (num : ℝ) / (den : ℝ))
    (hb1 : (num : ℝ) / (den : ℝ) < 1) (hk : 4 < k) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ N : ℕ in atTop,
        ∀ T : ℝ, ∀ rows4 : Finset ProducerRow,
        ∀ licensed4 : ProducerRow → Prop, ∀ e : ℚ, ∀ q : ℕ,
        ∀ chi omega : ℝ, ∀ cap : ℕ, ∀ w z L eps : ℝ,
        0 ≤ T → T ≤ (N : ℝ) → 0 ≤ e →
        eps ≤ 1/1000 → L ≤ (N : ℝ)^eps →
        |changedParentPrimitiveError
          (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
          (fun _ => (1 : ℝ)) rows4 licensed4 e q chi omega N cap w z L| ≤
          (∑ ij ∈ actualGridIntersectingIndices num den N T (1 + boundaryLogMesh k N),
            ∑ d ∈ changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L,
              |actualGridRectangleDiscrepancy (1 + boundaryLogMesh k N) ij N d|) +
          epsilon * singularNormalization N := by
  intro epsilon hepsilon
  filter_upwards
    [eventually_sum_abs_halfProductPrimitiveDiscrepancy_le_actualGridRectangles
      hden hb hb1 hk epsilon hepsilon,
      eventually_ge_atTop (2 : ℕ)] with N hreduce hN
  intro T rows4 licensed4 e q chi omega cap w z L eps hT hTN he heps hL
  let A := changedParentActivePhysicalModuli rows4 licensed4 e q chi omega N cap w z L
  let D := Nat.floor ((N : ℝ)^(599/1000 : ℝ))
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hDreal : (D : ℝ) ≤ (N : ℝ) := by
    calc
      (D : ℝ) ≤ (N : ℝ)^(599/1000 : ℝ) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (N : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hD : D ≤ N := by exact_mod_cast hDreal
  have hA : A ⊆ Finset.Icc 1 D :=
    changedParentActivePhysicalModuli_subset_Icc rows4 licensed4 e q chi omega
      N cap w z L eps he hN heps hL
  refine (abs_changedParentPrimitiveError_le_active_discrepancy
    (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
    (fun _ => (1 : ℝ)) rows4 licensed4 e q chi omega N cap w z L).trans ?_
  have heq :
      (∑ d ∈ A, |finitePrimitiveDiscrepancy
        (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
        (fun _ => (1 : ℝ)) N d|) =
      (∑ d ∈ A, |halfProductCongruenceMass num den N T d -
        halfProductCoprimeMass num den N T d / (Nat.totient d : ℝ)|) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [finitePrimitiveDiscrepancy_realHalfProductSource_rational num den N T d hden]
  change (∑ d ∈ A, |finitePrimitiveDiscrepancy
    (realHalfProductSource ((num : ℝ) / (den : ℝ)) N T)
    (fun _ => (1 : ℝ)) N d|) ≤ _
  rw [heq]
  exact hreduce T D A hT hTN hD hA

end
end ImbalancedChen.P1HistoricalFifthChangedParentPhysicalRange
