import ImbalancedChen.Part3ActualQuotientMaassPeriod
import ImbalancedChen.Part3ActualSignedTraceApplication

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Set Complex MeasureTheory
open scoped BigOperators ComplexConjugate
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open OriginalPositiveMaassCentralTransform20261110
open ActualOppositeBesselTransform20261112 (kTransform)
open ActualOppositeBruhatCoordinates20261112 (posMeasure)
open ExceptionalWeightExtension (tau)
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

/-- Identify the literal opposite-sign B15 Maass coefficient with the
regular atom and the exceptional term of S01, on the same eigenvalue
labels and signed Fourier rows. The exceptional labels are the actual
complement, not an independent family. -/
theorem opposite_maass_split_same_rows {ι : Type} (z : ℕ+)
    (lambda : ι → ℝ) (R : Bool → ι → ℤ → ℂ)
    [Fintype {r : ι // ¬ (1/4 : ℝ) ≤ lambda r}]
    (l : D4 → ℤ) (Y : ℝ) {m : ℤ} (hm : m < 0) (n : ℕ)
    (hS : Summable (fun r : ι => 8 * kTransform (maassOrderAt (lambda r)) (spectralTest l Y) *
      R true r m * conj (R false r (n : ℤ)))) :
    let M := {r : ι // (1/4 : ℝ) ≤ lambda r}
    let t : M → ℝ := fun r => Real.sqrt (lambda r.val - 1/4)
    let RM : Bool → M → ℤ → ℂ := fun one r i => R one r.val i
    (∑' r : ι, 8 * kTransform (maassOrderAt (lambda r)) (spectralTest l Y) *
      R true r m * conj (R false r (n : ℤ))) =
      (∑' r : M, ((1 / Real.cosh (Real.pi * t r) : ℝ) : ℂ) *
        regularAtom (z := z) t (holomorphicWeight z.val) RM (holomorphicRow z.val)
          true l Y m n (.inl r)) +
      (∑ r : {r : ι // ¬ (1/4 : ℝ) ≤ lambda r},
        exceptionalMultiplier l Y m (lambda r.val) * R true r.val m * conj (R false r.val (n : ℤ))) := by
  classical
  dsimp only
  let s : Set ι := {r | (1/4 : ℝ) ≤ lambda r}
  let F (r : ι) : ℂ := 8 * kTransform (maassOrderAt (lambda r)) (spectralTest l Y) *
    R true r m * conj (R false r (n : ℤ))
  change (∑' r : ι, F r) = _
  rw [← hS.tsum_subtype_add_tsum_subtype_compl s]
  congr 1
  · apply tsum_congr
    intro r
    let t := Real.sqrt (lambda r.val - 1/4)
    have hK : KIntegral l Y t = kTransform ((t : ℂ)*I) (spectralTest l Y) := by
      rw [KIntegral_eq_complexOrderK, kTransform]
      unfold posMeasure
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q _
      push_cast
      ring
    have hc : (Real.cosh (Real.pi*t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    change F r.val = ((1 / Real.cosh (Real.pi*t) : ℝ) : ℂ) *
      (signedRegularTransform true l Y t * R true r.val m * conj (R false r.val (n : ℤ)))
    have hr : (1/4 : ℝ) ≤ lambda r.val := r.property
    simp only [F,maassOrderAt,if_pos hr,signedRegularTransform,if_true,Complex.ofReal_div,Complex.ofReal_one]
    change 8 * kTransform ((t : ℂ)*I) (spectralTest l Y) * R true r.val m * conj (R false r.val (n : ℤ)) = _
    rw [← hK]
    field_simp [hc]
  · change (∑' r : {r : ι // ¬ (1/4 : ℝ) ≤ lambda r}, F r.val) = _
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro r _
    have hr : ¬ (1/4 : ℝ) ≤ lambda r.val := r.property
    have hh : 0 ≤ (1/4 : ℝ) - lambda r.val := by linarith [lt_of_not_ge hr]
    simp only [F,maassOrderAt,if_neg hr,exceptionalMultiplier,decide_eq_true_eq,if_pos hm,tau,max_eq_left hh]
    push_cast
    ring

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
