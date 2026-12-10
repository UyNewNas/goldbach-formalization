import ImbalancedChen.P5WActualPrefixProfileBinding

namespace ImbalancedChen.P5Z.WActualAllPrimeProfiles
noncomputable section
open Classical
open scoped BigOperators ContDiff
open U11Integral U1011OriginalFifteenNativeGridCells
open OriginalPresievedOuterAtomSupport OriginalPresievedOuterAtomCoefficient
open OriginalPresievedOuterAtomArithmetic OriginalPresievedOuterSmoothRow
open OriginalCommonBetaActualParameters OriginalOrdinaryCommonBetaModel
open OriginalOrdinaryResidualArithmeticFactor
open OriginalWActualSmoothWeight WPrimeLogProfile WActualPrefixProfileBinding
open PresievedFineLabelPrimeBoxes

/-- Original four prefix primes and every labelled retained rough prime.
The small Rosser factor stays outside Lambda/log replacement. The actual
rough carrier and selector are preserved, including repeated labels and
rank zero. No analytic estimate or removal of the selector is asserted. -/
theorem actual_all_prime_profile_product
    {r N cap e : ℕ} {w Z L : ℝ}
    (aP bP : Fin 4 → ℝ) (aR bR : ℕ → ℝ) (labels : Fin r → ℕ)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine)
    (hdis : ∀ i k : ℕ, i ≠ k →
      Disjoint (OriginalWWholeAtomNormalized.labelSet N cap w Z aP bP aR bR i)
        (OriginalWWholeAtomNormalized.labelSet N cap w Z aP bP aR bR k))
    (hwZ : w ≤ Z) (hcut : ∀ i, Z ≤ (N : ℝ) ^ aP i)
    (t : Fin 4 → ℕ) (ht : t ∈ actualPrimeBoxTuples N aP bP)
    (he : e ∈ actualSmallRosserSupport N cap w)
    (p : Fin r → ℕ)
    (hp : List.ofFn p ∈ actualPrimeSlotBox
      (fun i : ℕ => finePrimeSet N cap w Z (aR i) (bR i)) (List.ofFn labels))
    (hd : (∏ i, p i) ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    let f := fun i : Fin 4 => prefixProfile inner delta
        (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
        (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i) (N : ℝ)
    let g := fun x : ℝ => (reciprocalLog x : ℂ)
    (∀ i, ContDiff ℝ ∞ (f i)) ∧ ContDiff ℝ ∞ g ∧
      (∏ i : Fin 4, f i (t i : ℝ)) * (∏ i : Fin r, g (p i : ℝ)) =
        ((smoothWeight N aP bP inner delta fine cell
          ((∏ i, t i) * (e * (∏ i, p i))) *
          (∏ i : Fin 4, 1 / Real.log (t i : ℝ)) *
          (∏ i : Fin r, 1 / Real.log (p i : ℝ)) : ℝ) : ℂ) := by
  dsimp only
  have hpre := actual_prefix_profile_product aP bP aR bR inner delta fine cell
    hdis hwZ hcut t ht he hd
  dsimp only at hpre
  refine ⟨hpre.1, Complex.ofRealCLM.contDiff.comp reciprocalLog_smooth, ?_⟩
  have hmem := (mem_primeSlotBox_ofFn
    (fun i : ℕ => finePrimeSet N cap w Z (aR i) (bR i)) labels p).mp hp
  have hrest : (∏ i : Fin r, (reciprocalLog (p i : ℝ) : ℂ)) =
      ((∏ i : Fin r, 1 / Real.log (p i : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hprime := finePrimeSet_prime (hmem i)
    rw [reciprocalLog_eq (show 2 ≤ (p i : ℝ) by exact_mod_cast hprime.two_le)]
  rw [hpre.2, hrest, ← Complex.ofReal_mul]

end
end ImbalancedChen.P5Z.WActualAllPrimeProfiles
