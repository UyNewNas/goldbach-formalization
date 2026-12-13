import ImbalancedChen.F096ActualDeletedSwitchCore
import ImbalancedChen.F096FullFibreSum
import ImbalancedChen.Certificates.P2ContinuousFibreFubini

/-!
SOURCE_ONLY / NOT_ROOT_ACCEPTED.
Full open fibres with MOVING wall z<u, on the literal adopted pair cells.
For the lower bound it suffices to embed their disjoint union into the
actual half-open deleted domain: no null-wall equality is needed.
No arithmetic count is subtracted.
-/
namespace ImbalancedChen.F096FullDeletedHalf

noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval
open ImbalancedChen.Certificates
open PairedV2 PairedV2.FullMask
open P2AdoptedUnion P2PairedSupportFubini P2ContinuousFibreFubini
open P2SemanticGainSetIntegral
open F096ActualDeletedSwitch

def fullSupport (r : Row) : Set Point := {x |
  x 0 ∈ tInterval r ∧ x 1 ∈ uInterval r ∧
  (a : ℝ) < x 3 ∧ x 3 < x 2 ∧ x 2 < x 1}

theorem fullSupport_measurable (r : Row) : MeasurableSet (fullSupport r) := by
  apply IsOpen.measurableSet
  exact (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_Ioo.preimage (continuous_apply 1)).inter
      ((isOpen_lt continuous_const (continuous_apply 3)).inter
        ((isOpen_lt (continuous_apply 3) (continuous_apply 2)).inter
          (isOpen_lt (continuous_apply 2) (continuous_apply 1)))))

theorem fullSupport_subset_deleted (r : Row) :
    fullSupport r ⊆ deletedDomain := by
  intro x hx
  obtain ⟨⟨htl,htr⟩,⟨hul,hur⟩,haw,hwz,hzu⟩ := hx
  obtain ⟨_,_,_,hurh,hht,_,htrd,_⟩ := row_endpoint_bounds r
  have h1 := hur.trans_le (Rat.cast_le.mpr hurh)
  have h0lo := (Rat.cast_lt.mpr hht).trans htl
  have h0hi := htr.trans_le (Rat.cast_le.mpr htrd)
  have hp : (x 0,x 1) ∈ P1E0E1.pairCell r :=
    ⟨htl.le,htr,hul.le,hur⟩
  norm_num [a] at haw
  norm_num [h] at h1 h0lo
  norm_num [d] at h0hi
  exact ⟨⟨haw.le,hwz,hzu,h1,h0lo.le,h0hi,by simp⟩,⟨r,hp⟩⟩

theorem fullSupport_disjoint : Pairwise (fun r s : Row =>
    Disjoint (fullSupport r) (fullSupport s)) := by
  intro r s hrs
  apply Set.disjoint_left.mpr
  intro x hr hs
  have hpr : (x 0,x 1) ∈ P1E0E1.pairCell r :=
    ⟨hr.1.1.le,hr.1.2,hr.2.1.1.le,hr.2.1.2⟩
  have hps : (x 0,x 1) ∈ P1E0E1.pairCell s :=
    ⟨hs.1.1.le,hs.1.2,hs.2.1.1.le,hs.2.1.2⟩
  exact hrs (P1E0E1.pairCell_unique_owner hpr hps)

theorem fullSupport_integrable (r : Row) : IntegrableOn rawKernel (fullSupport r) :=
  integrableOn_box.mono_set ((fullSupport_subset_deleted r).trans deleted_subset_box)

theorem full_indicator_vector (r : Row) (F : Point → ℝ) (t u z w : ℝ) :
    (fullSupport r).indicator F ![t,u,z,w] =
    (tInterval r).indicator (fun t =>
      (uInterval r).indicator (fun u =>
        (Ioo (a : ℝ) u).indicator (fun z =>
          (Ioo (a : ℝ) z).indicator (fun w => F ![t,u,z,w]) w) z) u) t := by
  have hm : ![t,u,z,w] ∈ fullSupport r ↔
      t ∈ tInterval r ∧ u ∈ uInterval r ∧
        z ∈ Ioo (a : ℝ) u ∧ w ∈ Ioo (a : ℝ) z := by
    change (t ∈ tInterval r ∧ u ∈ uInterval r ∧
      (a : ℝ)<w ∧ w<z ∧ z<u) ↔ _
    constructor
    · rintro ⟨ht,hu,haw,hwz,hzu⟩
      exact ⟨ht,hu,⟨haw.trans hwz,hzu⟩,haw,hwz⟩
    · rintro ⟨ht,hu,⟨_,hzu⟩,haw,hwz⟩
      exact ⟨ht,hu,haw,hwz,hzu⟩
  by_cases hs : ![t,u,z,w] ∈ fullSupport r
  · obtain ⟨ht,hu,hz,hw⟩ := hm.mp hs
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem ht]
    try dsimp only
    rw [Set.indicator_of_mem hu]
    try dsimp only
    rw [Set.indicator_of_mem hz]
    try dsimp only
    rw [Set.indicator_of_mem hw]
  · rw [Set.indicator_of_notMem hs]
    by_cases ht : t ∈ tInterval r
    · rw [Set.indicator_of_mem ht]
      try dsimp only
      by_cases hu : u ∈ uInterval r
      · rw [Set.indicator_of_mem hu]
        try dsimp only
        by_cases hz : z ∈ Ioo (a : ℝ) u
        · rw [Set.indicator_of_mem hz]
          try dsimp only
          have hw : w ∉ Ioo (a : ℝ) z := fun hw => hs (hm.mpr ⟨ht,hu,hz,hw⟩)
          rw [Set.indicator_of_notMem hw]
        · rw [Set.indicator_of_notMem hz]
      · rw [Set.indicator_of_notMem hu]
    · rw [Set.indicator_of_notMem ht]

theorem fullSupport_setIntegral_eq_Ioo (r : Row) (F : Point → ℝ)
    (hF : IntegrableOn F (fullSupport r)) :
    (∫ x : Point in fullSupport r,F x) =
      ∫ t in tInterval r, ∫ u in uInterval r,
      ∫ z in Ioo (a : ℝ) u, ∫ w in Ioo (a : ℝ) z,F ![t,u,z,w] := by
  rw [← integral_indicator (fullSupport_measurable r)]
  rw [integral_fin_four _ (hF.integrable_indicator (fullSupport_measurable r))]
  simp_rw [full_indicator_vector,integral_fixed_indicator]
  simp only [tInterval,uInterval,integral_indicator measurableSet_Ioo]

theorem fullSupport_setIntegral_eq_fourfold (r : Row) (F : Point → ℝ)
    (hF : IntegrableOn F (fullSupport r)) :
    (∫ x : Point in fullSupport r,F x) =
      ∫ t in (tLower (indices r).1 : ℝ)..(tUpper (indices r).1 : ℝ),
      ∫ u in (uLower (indices r).2 : ℝ)..(uUpper (indices r).2 : ℝ),
      ∫ z in (a : ℝ)..u, ∫ w in (a : ℝ)..z,F ![t,u,z,w] := by
  obtain ⟨haZ,hZl,huu,_,_,htu,_,_⟩ := row_endpoint_bounds r
  have htuR : (tLower (indices r).1 : ℝ) ≤ tUpper (indices r).1 :=
    Rat.cast_le.mpr htu.le
  have huuR : (uLower (indices r).2 : ℝ) ≤ uUpper (indices r).2 :=
    Rat.cast_le.mpr huu.le
  have hal : (a : ℝ) ≤ uLower (indices r).2 := Rat.cast_le.mpr (haZ.le.trans hZl)
  rw [fullSupport_setIntegral_eq_Ioo r F hF]
  unfold tInterval uInterval
  rw [setIntegral_Ioo_eq_interval htuR]
  apply intervalIntegral.integral_congr
  intro t _
  try dsimp only
  rw [setIntegral_Ioo_eq_interval huuR]
  apply intervalIntegral.integral_congr
  intro u hu
  try dsimp only
  rw [uIcc_of_le huuR] at hu
  have hau := hal.trans hu.1
  rw [setIntegral_Ioo_eq_interval hau]
  apply intervalIntegral.integral_congr
  intro z hz
  try dsimp only
  rw [uIcc_of_le hau] at hz
  exact setIntegral_Ioo_eq_interval hz.1 _

theorem fullSupport_half_eq_rowIntegral (r : Row) :
    (∫ x : Point in fullSupport r,halfBaselineKernel x) =
      F096FullFibreSum.rowIntegral r := by
  have he (x : Point) : halfBaselineKernel x = ((K : ℝ)/8)*rawKernel x := by
    rw [halfBaselineKernel,weight_eq_raw]
    ring
  simp_rw [he]
  rw [integral_const_mul,fullSupport_setIntegral_eq_fourfold r rawKernel
    (fullSupport_integrable r)]
  rfl

/-- The open full fibres are sufficient for the lower bound. The
half-open arithmetic mask remains unchanged even on the null walls. -/
theorem full_half_baseline_lower :
    (5894675/1000000000 : ℝ) <
      ∫ x : Point in deletedDomain,halfBaselineKernel x := by
  let U := ⋃ r : Row, fullSupport r
  have hU : U ⊆ deletedDomain := by
    exact iUnion_subset fullSupport_subset_deleted
  have hm : MeasurableSet U := MeasurableSet.iUnion fullSupport_measurable
  have hi : ∀ r : Row, IntegrableOn halfBaselineKernel (fullSupport r) :=
    fun r => integrableOn_deleted_half.mono_set (fullSupport_subset_deleted r)
  have he : (∫ x : Point in U,halfBaselineKernel x) =
      ∑ r : Row, F096FullFibreSum.rowIntegral r := by
    rw [integral_iUnion_fintype fullSupport_measurable fullSupport_disjoint hi]
    exact Finset.sum_congr rfl (fun r _ => fullSupport_half_eq_rowIntegral r)
  have hmono : (∫ x : Point in U,halfBaselineKernel x) ≤
      ∫ x : Point in deletedDomain,halfBaselineKernel x := by
    apply setIntegral_mono_set integrableOn_deleted_half
    · filter_upwards [ae_restrict_mem measurableSet_deletedDomain] with x hx
      rw [halfBaselineKernel,weight_eq_raw]
      exact mul_nonneg (mul_nonneg (by norm_num [K])
        (rawKernel_nonneg (deleted_subset_box hx))) (by norm_num)
    · exact Filter.Eventually.of_forall (fun x hx => hU hx)
  rw [he] at hmono
  exact F096FullFibreSum.full_iterated_half_baseline_strict.trans_le hmono

end
end ImbalancedChen.F096FullDeletedHalf
