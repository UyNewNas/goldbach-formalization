import ImbalancedChen.P5U6ManuscriptCellCertificate
import ImbalancedChen.LogPrimeBoxMesh
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two genuine 128 by 128 grids of the F084 sixth rectangle.
Each accepted cell appears once with its directed integer credit. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

open Set MeasureTheory
open scoped BigOperators
open OriginalU2CoupledRecurrenceSourceOnly (L lower lower_nonneg)
open Part5OriginalUpsilon5CausalDictionary (adoptedH248Floor)
open P5OriginalU5HistoricalCorrection (adoptedH248Floor_nonneg)

abbrev SixthGridIndex := Bool × Fin 128 × Fin 128

private def tLo (enhanced : Bool) : ℚ := if enhanced then 19 / 125 else 25 / 128
private def tHi (enhanced : Bool) : ℚ := if enhanced then 25 / 128 else 59 / 250

private def point (lo hi : ℚ) (j : ℕ) : ℚ := lo + (j : ℚ) * ((hi - lo) / 128)

def sixthGridCell (i : SixthGridIndex) : SixthCell :=
  ⟨point (417 / 5000) (19 / 125) i.2.1.val,
    point (417 / 5000) (19 / 125) (i.2.1.val + 1),
    point (tLo i.1) (tHi i.1) i.2.2.val,
    point (tLo i.1) (tHi i.1) (i.2.2.val + 1), i.1⟩

def sixthGridNumerator (i : SixthGridIndex) : ℤ :=
  if (sixthGridCell i).Valid then ⌊(sixthGridCell i).credit * (2 : ℚ) ^ (80 : ℕ)⌋ else 0

def sixthGridColumnNumerator (band : Bool) (i : Fin 128) : ℤ :=
  ∑ j : Fin 128, sixthGridNumerator (band, i, j)

theorem sum_sixthGridNumerator_eq_columns :
    (∑ i : SixthGridIndex, sixthGridNumerator i) =
      ∑ band : Bool, ∑ i : Fin 128, sixthGridColumnNumerator band i := by
  simp only [sixthGridColumnNumerator, Fintype.sum_prod_type]

def sixthGridBlockNumerator (band : Bool) (block : Fin 16) : ℤ :=
  ∑ col : Fin 8, sixthGridColumnNumerator band (finProdFinEquiv (block, col))

theorem sum_sixthGridNumerator_eq_blocks :
    (∑ i : SixthGridIndex, sixthGridNumerator i) =
      ∑ band : Bool, ∑ block : Fin 16, sixthGridBlockNumerator band block := by
  rw [sum_sixthGridNumerator_eq_columns]
  apply Finset.sum_congr rfl
  intro band _
  have hb := (finProdFinEquiv : Fin 16 × Fin 8 ≃ Fin 128).sum_comp
    (sixthGridColumnNumerator band)
  simpa only [Fintype.sum_prod_type, sixthGridBlockNumerator] using hb.symm

noncomputable section

private def selectedRegion (i : SixthGridIndex) : Set Point :=
  if (sixthGridCell i).Valid then (sixthGridCell i).region else ∅

private theorem point_cast (lo hi : ℚ) (j : ℕ) :
    (point lo hi j : ℝ) = logPrimeMeshPoint (lo : ℝ) (hi : ℝ) 127 j := by
  norm_num [point, logPrimeMeshPoint, logPrimeMeshStep]

private theorem gridRegion_bounds {i : SixthGridIndex} {x : Point}
    (hx : x ∈ (sixthGridCell i).region) :
    (logPrimeMeshPoint (417 / 5000) (19 / 125) 127 i.2.1.val ≤ x 0 ∧
      x 0 < logPrimeMeshPoint (417 / 5000) (19 / 125) 127 (i.2.1.val + 1)) ∧
    (logPrimeMeshPoint (tLo i.1 : ℝ) (tHi i.1 : ℝ) 127 i.2.2.val ≤ x 1 ∧
      x 1 < logPrimeMeshPoint (tLo i.1 : ℝ) (tHi i.1 : ℝ) 127 (i.2.2.val + 1)) := by
  have hh := mem_logPrimeBox.mp hx
  have hu : (point (417 / 5000) (19 / 125) i.2.1.val : ℝ) ≤ x 0 ∧
      x 0 < (point (417 / 5000) (19 / 125) (i.2.1.val + 1) : ℝ) := hh 0
  have ht : (point (tLo i.1) (tHi i.1) i.2.2.val : ℝ) ≤ x 1 ∧
      x 1 < (point (tLo i.1) (tHi i.1) (i.2.2.val + 1) : ℝ) := hh 1
  exact ⟨by simpa only [point_cast, Rat.cast_div, Rat.cast_ofNat] using hu,
    by simpa only [point_cast] using ht⟩

private theorem gridPoint_owner {l r x : ℝ} (hlr : l ≤ r) {i j : Fin 128}
    (hi : logPrimeMeshPoint l r 127 i.val ≤ x ∧ x < logPrimeMeshPoint l r 127 (i.val+1))
    (hj : logPrimeMeshPoint l r 127 j.val ≤ x ∧ x < logPrimeMeshPoint l r 127 (j.val+1)) : i = j := by
  have hi' : (fun _ : Fin 1 => x) ∈ logPrimeMeshCell l r 127 (fun _ => i) :=
    mem_logPrimeMeshCell.mpr fun _ => hi
  have hj' : (fun _ : Fin 1 => x) ∈ logPrimeMeshCell l r 127 (fun _ => j) :=
    mem_logPrimeMeshCell.mpr fun _ => hj
  exact congrFun (logPrimeMeshCell_unique hlr hi' hj') 0

private theorem gridRegion_owner {i j : SixthGridIndex} {x : Point}
    (hi : x ∈ (sixthGridCell i).region) (hj : x ∈ (sixthGridCell j).region) : i = j := by
  have ux := gridRegion_bounds hi
  have uy := gridRegion_bounds hj
  have hm (s : SixthGridIndex) (hs : x ∈ (sixthGridCell s).region) :
      if s.1 then x 1 < (25 / 128 : ℝ) else (25 / 128 : ℝ) ≤ x 1 := by
    have hh := (gridRegion_bounds hs).2
    cases hb : s.1
    · simp only [hb, Bool.false_eq_true, if_false, tLo, tHi, Rat.cast_div, Rat.cast_ofNat] at hh ⊢
      simpa only [logPrimeMeshPoint_zero] using
        (logPrimeMeshPoint_mono (by norm_num : (25 / 128 : ℝ) ≤ 59 / 250) 127
          (Nat.zero_le s.2.2.val)).trans hh.1
    · simp only [hb, if_true, tLo, tHi, Rat.cast_div, Rat.cast_ofNat] at hh ⊢
      simpa only [logPrimeMeshPoint_last] using
        hh.2.trans_le (logPrimeMeshPoint_mono (by norm_num : (19 / 125 : ℝ) ≤ 25 / 128) 127
          (show s.2.2.val + 1 ≤ 127 + 1 from s.2.2.isLt))
  have hb : i.1 = j.1 := by
    have hI := hm i hi
    have hJ := hm j hj
    cases hI' : i.1 <;> cases hJ' : j.1 <;> simp_all <;> linarith
  have huv : i.2.1 = j.2.1 := gridPoint_owner (by norm_num) ux.1 uy.1
  have ht : (tLo i.1 : ℝ) ≤ tHi i.1 := by cases i.1 <;> norm_num [tLo, tHi]
  have htv : i.2.2 = j.2.2 := gridPoint_owner ht ux.2 (by rw [hb]; exact uy.2)
  exact Prod.ext hb (Prod.ext huv htv)

private theorem selectedRegion_subset_region (i : SixthGridIndex) :
    selectedRegion i ⊆ (sixthGridCell i).region := by
  unfold selectedRegion
  split_ifs
  · exact subset_rfl
  · exact empty_subset _

private theorem selectedRegion_subset_domain (i : SixthGridIndex) :
    selectedRegion i ⊆ manuscriptAdoptedDomain := by
  unfold selectedRegion
  split_ifs with hi
  · exact (sixthGridCell i).subset_domain hi
  · exact empty_subset _

private theorem selectedRegion_measurable (i : SixthGridIndex) : MeasurableSet (selectedRegion i) := by
  unfold selectedRegion
  split_ifs
  · exact measurableSet_logPrimeBox _ _
  · exact MeasurableSet.empty

private theorem kernel_nonneg_on_domain {x : Point} (hx : x ∈ manuscriptAdoptedDomain) :
    0 ≤ manuscriptAdoptedKernel x := by
  have hargs := manuscriptAdoptedDomain_argument_mem hx
  have hcoords := mem_currentChenUpsilon6LogRectangle.mp hx.1
  have ha : 0 < a := by norm_num [a]
  have h0 : 0 < x 0 := ha.trans_le hcoords.1
  have h1 : 0 < x 1 := (by norm_num [h] : 0 < h).trans_le hcoords.2.2.1
  have hr : 0 < residual x := (mul_pos (by norm_num) ha).trans_le ((le_div_iff₀ ha).mp hargs.1)
  unfold manuscriptAdoptedKernel L
  exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (by linarith only [hargs.1]) (lower_nonneg hargs.1))
    (adoptedH248Floor_nonneg hargs))) (mul_nonneg (mul_nonneg hr.le h0.le) h1.le)

private theorem numerator_le_cell (i : SixthGridIndex) :
    (sixthGridNumerator i : ℝ) / 2 ^ 80 ≤ ∫ x in selectedRegion i, manuscriptAdoptedKernel x := by
  unfold sixthGridNumerator selectedRegion
  split_ifs with hi
  · refine le_trans ?_ ((sixthGridCell i).credit_le_integral hi)
    apply (div_le_iff₀ (by positivity)).mpr
    have hf := Int.floor_le ((sixthGridCell i).credit * (2 : ℚ) ^ (80 : ℕ))
    have hcast := (Rat.cast_le (K := ℝ)).mpr hf
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using hcast
  · simp

theorem sum_sixthGridNumerator_le_integral :
    (∑ i : SixthGridIndex, sixthGridNumerator i : ℤ) / (2 ^ 80 : ℝ) ≤ manuscriptAdoptedIntegral := by
  classical
  let S := ⋃ i ∈ (Finset.univ : Finset SixthGridIndex), selectedRegion i
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset SixthGridIndex))
      (fun i j => Disjoint (selectedRegion i) (selectedRegion j)) := by
    intro i _ j _ hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact hij (gridRegion_owner (selectedRegion_subset_region _ hi) (selectedRegion_subset_region _ hj))
  have hsub : S ⊆ manuscriptAdoptedDomain :=
    iUnion₂_subset fun i _ => selectedRegion_subset_domain i
  have hnonneg : 0 ≤ᵐ[volume.restrict manuscriptAdoptedDomain] manuscriptAdoptedKernel := by
    change ∀ᵐ x ∂volume.restrict manuscriptAdoptedDomain, 0 ≤ manuscriptAdoptedKernel x
    rw [ae_restrict_iff' measurableSet_manuscriptAdoptedDomain]
    exact ae_of_all _ (fun _ hx => kernel_nonneg_on_domain hx)
  push_cast
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ i : SixthGridIndex, ∫ x in selectedRegion i, manuscriptAdoptedKernel x :=
      Finset.sum_le_sum fun i _ => numerator_le_cell i
    _ = ∫ x in S, manuscriptAdoptedKernel x :=
      (integral_biUnion_finset _ (fun i _ => selectedRegion_measurable i) hdisj
        (fun i _ => integrableOn_manuscriptAdoptedKernel.mono_set (selectedRegion_subset_domain i))).symm
    _ ≤ _ := setIntegral_mono_set integrableOn_manuscriptAdoptedKernel hnonneg
      (ae_of_all _ (fun _ hx => hsub hx))

end
end ImbalancedChen.P5U6CausalLevelGeometry
