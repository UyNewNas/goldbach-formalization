import ImbalancedChen.P2LowerFiniteCellBetaCompiler

/-!
The working lower coefficient uses the canonical rough labels of the
finite-cell compiler. A single fine cell fixes the squarefree Möbius sign
and the ALL/ANY test. At a fixed actual small factor it consequently also
fixes the value of the compiled physical coefficient.
-/

namespace ImbalancedChen.P2LowerRoundedCellCoefficientBinding

open P2LowerFiniteCellRounding
open P2LowerFiniteCellBetaCompiler (rho rho_at_product)

/-- Matching original rounded labels on the complete rough carrier give
exactly the same signed rounded coefficient. Both signs use the unchanged
ALL/ANY test of the original compiler. -/
theorem coefficient_eq_of_label_eq (retainEven : List ℕ → Bool) (N cap : ℕ)
    (w z tau : ℝ) {d d' : ℕ} (hd : d ∈ «universe» N cap w z)
    (hd' : d' ∈ «universe» N cap w z) (hlabel : label N tau d = label N tau d') :
    coefficient retainEven N cap w z tau d = coefficient retainEven N cap w z tau d' := by
  classical
  have hcount : ArithmeticFunction.cardFactors d = ArithmeticFunction.cardFactors d' := by
    simpa only [label, List.length_map, List.length_reverse, ArithmeticFunction.cardFactors_apply]
      using congrArg List.length hlabel
  have hmu : (ArithmeticFunction.moebius d : ℝ) = (ArithmeticFunction.moebius d' : ℝ) := by
    have hmuInt : ArithmeticFunction.moebius d = ArithmeticFunction.moebius d' := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree (universe_squarefree N cap w z hd),
        ArithmeticFunction.moebius_apply_of_squarefree (universe_squarefree N cap w z hd'),
        hcount]
    exact_mod_cast hmuInt
  have hcell : cell N cap w z tau d = cell N cap w z tau d' := by
    unfold cell
    rw [hlabel]
  have hinner : inner retainEven N cap w z tau d ↔ inner retainEven N cap w z tau d' := by
    simp only [P2LowerFiniteCellRounding.inner, hcell]
  have houter : outer retainEven N cap w z tau d ↔ outer retainEven N cap w z tau d' := by
    simp only [outer, hcell]
  by_cases hsign : 0 ≤ (ArithmeticFunction.moebius d' : ℝ)
  · simp only [coefficient, if_pos hd, if_pos hd', hmu, if_pos hsign]
    exact if_congr hinner rfl rfl
  · simp only [coefficient, if_pos hd, if_pos hd', hmu, if_neg hsign]
    exact if_congr houter rfl rfl

/-- The actual physical coefficient at one fixed small factor is constant
on the very same original rounded rough cell. The choice of small weight
is determined by the unchanged signed rough coefficient. -/
theorem rho_eq_of_label_eq (retainEven : List ℕ → Bool) (N cap : ℕ)
    (w z tau L : ℝ) {e d d' : ℕ} (he : e ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w z) (hd' : d' ∈ «universe» N cap w z)
    (hlabel : label N tau d = label N tau d') :
    rho retainEven N cap w z tau L (e * d) = rho retainEven N cap w z tau L (e * d') := by
  rw [rho_at_product retainEven N cap w z tau L he hd,
    rho_at_product retainEven N cap w z tau L he hd',
    coefficient_eq_of_label_eq retainEven N cap w z tau hd hd' hlabel]

end ImbalancedChen.P2LowerRoundedCellCoefficientBinding
