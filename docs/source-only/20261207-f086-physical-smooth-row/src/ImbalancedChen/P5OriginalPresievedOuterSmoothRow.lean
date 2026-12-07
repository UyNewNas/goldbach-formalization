import ImbalancedChen.P5OriginalPresievedOuterAtomCoefficient
import ImbalancedChen.P5OriginalPresievedRoughPrimeSlots

/-!
F086: bind the actual independent outer coefficient to its original
rough-rank sign, the same common small-prime beta pair, and the four
literal smooth prime factors.  The original retained rough support is
kept in the statement, including its upper gates and squarefreeness.

This is the physical-row input to the fixed W atom expansion.  It does
not identify the existing unweighted group gammas with smooth weights.
-/

namespace ImbalancedChen.P5Z.OriginalPresievedOuterSmoothRow

noncomputable section
open Classical
open scoped BigOperators
open U11Integral
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapBoxProfiles
open OriginalCommonBetaActualParameters OriginalOrdinaryCommonBetaModel
open OriginalOrdinaryResidualArithmeticFactor OriginalPresievedRoughPrimeSlots
open OriginalPresievedOuterAtomSupport OriginalPresievedOuterAtomCoefficient
open U1011FourDimensionalSmoothBoxAtoms U1011CompactLogIntervalSmoothing

/-- Exact value on the original physical support, including rough rank
zero and beta values equal to zero.  The small level and all four smooth
coordinates are those of the frozen row at N. -/
theorem actual_outerSigma_eq_rank_beta_smooth {n N e d : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} (hN : 1 < N) (heta : 0 < eta)
    (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : Grid n) (hj : j ∈ selectedCells n)
    (a b : Fin 4 → ℝ)
    (hsep : ∀ i : Fin 3, b i.succ ≤ a i.castSucc)
    (hcut : ∀ i, (cutoffExponent (boxPolicy (gridBox n j))
      (gridBox n j) eta : ℝ) ≤ a i)
    (t : Fin 4 → ℕ) (ht : t ∈ actualPrimeBoxTuples N a b)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) :
    let p := boxPolicy (gridBox n j)
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
    let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
    let w := (N : ℝ) ^ (nu * epsilon ^ 2)
    let betaLevel := (N : ℝ) ^ (nu * epsilon)
    e ∈ actualSmallRosserSupport N (Nat.ceil Z) w →
    d ∈ fixedRoughSupport (ordinaryRetainOdd L) N (Nat.ceil Z) w Z →
    outerSigma n eta j N w (nu * epsilon) a b inner delta fine cell
        ((∏ i, t i) * (e * d)) =
      (-1 : ℝ) ^ d.primeFactors.card *
        (if Even d.primeFactors.card then
          actualSmallRosserPlus N (Nat.ceil Z) w betaLevel e
        else actualSmallRosserMinus N (Nat.ceil Z) w betaLevel e) *
        ∏ i : Fin 4, weight inner delta
          (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
          (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i)
          (Real.log (t i : ℝ) / Real.log (N : ℝ)) := by
  dsimp only
  let p := boxPolicy (gridBox n j)
  let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
  let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
  let w := (N : ℝ) ^ (nu * epsilon ^ 2)
  let betaLevel := (N : ℝ) ^ (nu * epsilon)
  intro he hd
  have hcert := (boxPolicy_certificate (gridBox n j) ((mem_selectedCells j).mp hj)).2
  have hpars := rational_parameters p (gridBox n j) eta
    (gridBox_valid n j) (gridBox_lower_positive n j 3) hcert heta
  have hL : 1 < L := by
    apply Real.one_lt_rpow (by exact_mod_cast hN)
    exact_mod_cast hpars.2.2.2.2.2.1
  have hm : (t, e * d) ∈ outerMarks n eta j N w a b := by
    apply Finset.mem_product.mpr
    refine ⟨ht, ?_⟩
    exact Finset.mem_image.mpr ⟨(e, d), Finset.mem_product.mpr ⟨he, hd⟩, rfl⟩
  have hrow := outerSigma_eq_mark hN hnu heps heBudget j hj a b hsep hcut
    inner delta fine cell hm
  change outerSigma n eta j N w (nu * epsilon) a b inner delta fine cell
      ((∏ i, t i) * (e * d)) =
    frozenCoefficient n eta j N w (nu * epsilon) (e * d) *
      boxAtom inner delta fine cell (actualPrimeTupleLog N t) at hrow
  rw [hrow]
  change presievedCoefficient N (Nat.ceil Z) w Z L betaLevel (e * d) *
      boxAtom inner delta fine cell (actualPrimeTupleLog N t) = _
  rw [presieved_coefficient_value hL he hd, native_boxAtom_separated]
  have hsign : roughWeight N (Nat.ceil Z) w Z L d =
      (-1 : ℝ) ^ d.primeFactors.card := by
    rw [roughWeight_eq_slot_sign hL hd, canonicalSlots_length hd]
  unfold commonSmallWeight
  rw [hsign]
  by_cases hr : Even d.primeFactors.card <;> norm_num [neg_one_pow_eq_ite, hr, betaLevel]

/-- The actual frozen outer coefficient, at every physical modulus, is the
finite prefix/small/retained-rough fibre sum.  The retained rough support
keeps its original upper gates; no Cartesian coverage or PP is assumed. -/
theorem actual_outerSigma_eq_rank_beta_smooth_fibres {n N : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} (hN : 1 < N) (heta : 0 < eta)
    (hnu : 0 < nu) (heps : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (j : Grid n) (hj : j ∈ selectedCells n)
    (a b : Fin 4 → ℝ)
    (hsep : ∀ i : Fin 3, b i.succ ≤ a i.castSucc)
    (hcut : ∀ i, (cutoffExponent (boxPolicy (gridBox n j))
      (gridBox n j) eta : ℝ) ≤ a i)
    (inner : Bool) (delta : ℝ) (fine : ℕ) (cell : Grid fine) (q : ℕ) :
    let p := boxPolicy (gridBox n j)
    let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
    let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
    let w := (N : ℝ) ^ (nu * epsilon ^ 2)
    let betaLevel := (N : ℝ) ^ (nu * epsilon)
    let small := actualSmallRosserSupport N (Nat.ceil Z) w
    let rough := fixedRoughSupport (ordinaryRetainOdd L) N (Nat.ceil Z) w Z
    outerSigma n eta j N w (nu * epsilon) a b inner delta fine cell q =
      ∑ t ∈ actualPrimeBoxTuples N a b, ∑ e ∈ small, ∑ d ∈ rough,
        if (∏ i, t i) * (e * d) = q then
          (-1 : ℝ) ^ d.primeFactors.card *
            (if Even d.primeFactors.card then
              actualSmallRosserPlus N (Nat.ceil Z) w betaLevel e
            else actualSmallRosserMinus N (Nat.ceil Z) w betaLevel e) *
            ∏ i : Fin 4, weight inner delta
              (logPrimeMeshLo (lower : ℝ) (upper : ℝ) fine cell i)
              (logPrimeMeshHi (lower : ℝ) (upper : ℝ) fine cell i)
              (Real.log (t i : ℝ) / Real.log (N : ℝ))
        else 0 := by
  dsimp only
  let p := boxPolicy (gridBox n j)
  let Z := U1011OriginalSixteenJointNearCapCompiler.rowZ p (gridBox n j) eta N
  let L := U1011OriginalSixteenJointNearCapCompiler.rowD p (gridBox n j) eta N
  let w := (N : ℝ) ^ (nu * epsilon ^ 2)
  let small := actualSmallRosserSupport N (Nat.ceil Z) w
  let rough := fixedRoughSupport (ordinaryRetainOdd L) N (Nat.ceil Z) w Z
  have hsmall : ∀ e ∈ small, SmallPrimeSupportedAt w e :=
    fun e he => actualSmallRosserSupport_smallPrimeSupportedAt N (Nat.ceil Z) w he
  have hrough : ∀ d ∈ rough, RoughPrimeSupportedAt w d :=
    fun d hd => fixedRoughSupport_roughPrimeSupportedAt
      (ordinaryRetainOdd L) N (Nat.ceil Z) w Z hd
  rw [outerSigma, Finset.sum_filter, outerMarks, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t ht
  change (∑ v ∈ smallRoughModuli small rough,
      if (∏ i, t i) * v = q then
        frozenCoefficient n eta j N w (nu * epsilon) v *
          boxAtom inner delta fine cell (actualPrimeTupleLog N t)
      else 0) = _
  rw [sum_smallRoughModuli hsmall hrough, smallRoughPairs, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hmod : (∏ i, t i) * (e * d) = q
  · simp only [if_pos hmod]
    have hm : (t, e * d) ∈ outerMarks n eta j N w a b := by
      apply Finset.mem_product.mpr
      refine ⟨ht, ?_⟩
      exact Finset.mem_image.mpr ⟨(e, d), Finset.mem_product.mpr ⟨he, hd⟩, rfl⟩
    have hrow := outerSigma_eq_mark hN hnu heps heBudget j hj a b hsep hcut
      inner delta fine cell hm
    change outerSigma n eta j N w (nu * epsilon) a b inner delta fine cell
        ((∏ i, t i) * (e * d)) =
      frozenCoefficient n eta j N w (nu * epsilon) (e * d) *
        boxAtom inner delta fine cell (actualPrimeTupleLog N t) at hrow
    have hsigned := actual_outerSigma_eq_rank_beta_smooth hN heta hnu heps heBudget
      j hj a b hsep hcut t ht inner delta fine cell he hd
    exact hrow.symm.trans hsigned
  · simp only [if_neg hmod]

end
end ImbalancedChen.P5Z.OriginalPresievedOuterSmoothRow
