import ImbalancedChen.P5OriginalWActualSmoothWeight
import ImbalancedChen.P5WPrimeLogProfile

namespace ImbalancedChen.P5Z.WActualPrefixProfileBinding
noncomputable section
open Classical
open scoped BigOperators ContDiff
open U11Integral U1011OriginalFifteenNativeGridCells
open OriginalPresievedOuterAtomSupport OriginalPresievedOuterAtomCoefficient
open OriginalPresievedOuterAtomArithmetic OriginalPresievedOuterSmoothRow
open OriginalCommonBetaActualParameters OriginalOrdinaryCommonBetaModel
open OriginalOrdinaryResidualArithmeticFactor
open OriginalWActualSmoothWeight WPrimeLogProfile
open U1011CompactLogIntervalSmoothing

/-- Actual original four labels and mesh. The unchanged small and retained
rough product is carried in the same physical weight, not a real-variable
extension of its completely multiplicative arithmetic definition. -/
theorem actual_prefix_profile_product
    {N cap e d : ℕ} {w Z L : ℝ}
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine)
    (hdis : ∀ i k : ℕ, i ≠ k →
      Disjoint (OriginalWWholeAtomNormalized.labelSet N cap w Z aP bP aR bR i)
        (OriginalWWholeAtomNormalized.labelSet N cap w Z aP bP aR bR k))
    (hwZ : w ≤ Z) (hcut : ∀ i, Z ≤ (N : ℝ) ^ aP i)
    (t : Fin 4 → ℕ) (ht : t ∈ actualPrimeBoxTuples N aP bP)
    (he : e ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    let f := fun i : Fin 4 => prefixProfile inner delta
        (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
        (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i) (N : ℝ)
    (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∏ i : Fin 4, f i (t i : ℝ)) =
        ((smoothWeight N aP bP inner delta fine cell ((∏ i, t i) * (e * d)) *
          ∏ i : Fin 4, 1 / Real.log (t i : ℝ) : ℝ) : ℂ) := by
  dsimp only
  refine ⟨fun i => prefixProfile_smooth _ _ _ _ _, ?_⟩
  have hphys := smoothWeight_actual_physical_product aP bP inner delta fine cell
    (prefixPrimeSet_disjoint_of_alphabet N cap w Z aP bP aR bR hdis)
    hwZ hcut t ht he hd
  rw [hphys, ← Finset.prod_mul_distrib]
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have hp : Nat.Prime (t i) := (mem_actualPrimeBoxTuples_iff.mp ht i).1
  exact (prefixProfile_eq inner delta
    (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
    (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i) (N : ℝ)
    (show 2 ≤ (t i : ℝ) by exact_mod_cast hp.two_le))

end
end ImbalancedChen.P5Z.WActualPrefixProfileBinding
