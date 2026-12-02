import ImbalancedChen.P5OriginalRestoreSourceBank
import ImbalancedChen.ActualLowerFirstExitDensityProjection

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope
noncomputable section
open scoped Classical BigOperators
open P5OriginalStartsCommonBetaCount

/-- F072 (sv:restore-gates) on the literal selected m800 source bank.
The inherited third envelope is stronger than any admitted third cap.
The winning fourth mask, full and selected square tests and the strict
lower endpoint are all supplied by the original row and clipped region. -/
theorem sourceBank_restore_gates (box : RestoreBox) (hb : box ∈ sourceBank)
    (t : Fin 4 → ℝ) (ht : t ∈ m800Region box (qA0 box : ℝ) (qA1 box : ℝ)) :
    let I := qMask (winningCode box)
    let c : ℝ := qCap box (winningCode box)
    (3 : Fin 4) ∈ I ∧
    m800U3 box ≤ primeTupleOwnCubeForm (k:=3) t ∧
    primeTupleOwnCubeForm (k:=3) t < c ∧
    (∀ j : Fin 4, (∑ i ∈ Finset.univ.filter (fun i => i < j), t i) + 2*t j < c) ∧
    (∀ j : Fin 4, j ∉ I →
      (∑ i ∈ I, t i) +
      (∑ i ∈ Finset.univ.filter (fun i => i < j ∧ i ∉ I), t i) + 2*t j < c) ∧
    c < min ((1+∑ i ∈ I, t i)/2)
      (min ((32-34*(∑ i ∈ I, t i))/39) (57/64-3*(∑ i ∈ I, t i)/2)) := by
  classical
  dsimp only
  have hbank := hb
  unfold sourceBank at hbank
  obtain ⟨_, _, helig, _⟩ := Finset.mem_filter.mp hbank
  have hwin := (winningCode_mem box helig).1
  unfold eligibleMasks at hwin
  have hmask := Finset.mem_image_of_mem qMask (Finset.mem_filter.mp hwin).1
  rw [masks_source_exact] at hmask
  obtain ⟨_, hlo, _, _, hc, hFull, hSel, ha0, ha1⟩ := sourceBank_row box hb
  obtain ⟨hcoords, hslab⟩ := (mem_m800Region box (qA0 box : ℝ) (qA1 box : ℝ) t).mp ht
  have hg := slanted_restore_gates (m800Lo box) (m800Hi box) t
    (qMask (winningCode box)) 13977600 (m800U3 box) (m800U3 box)
    (qCap box (winningCode box) : ℝ) (qA0 box : ℝ) (qA1 box : ℝ)
    (by norm_num) (fun i => ⟨(hcoords i).1.le, (hcoords i).2.le⟩)
    hlo (le_max_left _ _) le_rfl hc hFull hSel ha0 ha1 hslab
  exact ⟨(Finset.mem_filter.mp hmask).2, hg.1, hg.2.1, hg.2.2.1,
    hg.2.2.2.1, hg.2.2.2.2.1⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

namespace ImbalancedChen

noncomputable section

/-- F074 (sv:lower-projection), on the same actual prime carrier and
fixed even-first-exit coefficients.  The negative sum of continuation
corrections is precisely the sum of full even exits whose final
selected prime belongs to the small carrier. -/
theorem fixedEvenRoughDensity_presieveProjection_exact
    (retainEven : List ℕ → Bool) (N cap : ℕ) (w z : ℝ) (hwz : w ≤ z) :
    let h : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let rough := roughPrimeUniverse N cap w z
    let small := roughPrimeUniverse N cap 0 w
    let correction := -((firstExitRetainedLeaves (evenFirstExitPolicy retainEven)
      h [] true 1 rough).map (fun leaf =>
        firstExitCorrection (evenFirstExitPolicy retainEven) h leaf.selected
          leaf.positive leaf.mass small)).sum
    actualSmallEulerProduct N cap w *
      reciprocalTotientDensity (fixedEvenRoughSupport retainEven N cap w z)
        (fixedEvenRoughCoefficient retainEven N cap w z) -
      reciprocalTotientDensity (fixedEvenRoughSupport retainEven N cap 0 z)
        (fixedEvenRoughCoefficient retainEven N cap 0 z) = correction ∧
    0 ≤ correction := by
  dsimp only
  let h : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
  let rough := roughPrimeUniverse N cap w z
  let small := roughPrimeUniverse N cap 0 w
  have heq := firstExitRetainedPolynomial_append_eq_mul_product_add_corrections
    (evenFirstExitPolicy retainEven) h [] rough small true 1
  change firstExitRetainedPolynomial (evenFirstExitPolicy retainEven) h [] true 1
      (roughPrimeUniverse N cap w z ++ roughPrimeUniverse N cap 0 w) =
    firstExitRetainedPolynomial (evenFirstExitPolicy retainEven) h [] true 1 rough *
      ((roughPrimeUniverse N cap 0 w).map (fun p => 1 - h p)).prod + _ at heq
  rw [show (fun p => 1 - h p) = (fun p : ℕ => 1 - 1 / ((p : ℝ) - 1)) from rfl,
    roughPrimeUniverse_small_eulerProduct, ← roughPrimeUniverse_split N cap w z hwz] at heq
  change evenFirstExitRetainedPolynomial retainEven h (roughPrimeUniverse N cap 0 z) =
    evenFirstExitRetainedPolynomial retainEven h rough * actualSmallEulerProduct N cap w + _ at heq
  rw [show h = (fun p : ℕ => 1 / ((p : ℝ) - 1)) from rfl,
    evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity,
    evenFirstExitRetainedPolynomial_eq_fixedEvenRoughDensity] at heq
  have hle := fixedEvenRoughDensity_presieveProjection retainEven N cap w z hwz
  change _ = -((firstExitRetainedLeaves (evenFirstExitPolicy retainEven) h [] true 1 rough).map
    (fun leaf => firstExitCorrection (evenFirstExitPolicy retainEven) h leaf.selected
      leaf.positive leaf.mass small)).sum ∧ _
  constructor
  · linarith only [heq]
  · linarith only [heq, hle]

end
end ImbalancedChen
