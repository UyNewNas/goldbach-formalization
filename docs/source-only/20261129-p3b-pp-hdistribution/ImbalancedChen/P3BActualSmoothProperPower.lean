import ImbalancedChen.P3BActualSmoothChartPartition

/-!
# Logarithmic saving for the actual smooth proper-power residual

The signed residual uses the complete-product carrier of the rank-two
Heath–Brown chart identity. Its modulus range is needed only where the
literal attached coefficient is nonzero.
-/

namespace ImbalancedChen.P3BActualSmoothProperPower

noncomputable section
open Filter
open Part3 Part3.ProperPowerActualPair P4B P3BActualSmoothChartPartition

/-- At fixed width, the single global proper-power residual of the actual
smooth pair has arbitrary logarithmic saving. The same-policy active
modulus range and the smooth source roughness gap are explicit inputs. -/
theorem eventually_actual_smooth_properPower_logAccuracy
    {b kappa nu r epsilon width a K theta : ℝ}
    (hb : 0 < b) (ha : 0 < a) (hwidth : 0 < width)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b kappa - a)
    (hK : 0 < K) (htheta0 : 0 ≤ theta) (htheta1 : theta < 1)
    (retain : ℕ → List ℕ → Bool) (cap : ℕ → ℕ)
    (hActive : ∀ᶠ N : ℕ in atTop, Even N →
      ∀ q ∈ attachedUpperModuli nu r epsilon retain cap N,
        attachedUpperCoefficient nu r epsilon retain cap N q ≠ 0 →
          (q : ℝ) ≤ K * (N : ℝ) ^ theta)
    (A error : ℝ) (hError : 0 < error) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ‖finiteProductSignedError (Finset.Icc 1 (Nat.ceil (Real.exp width * (N : ℝ))))
        (attachedUpperModuli nu r epsilon retain cap N) N
        (fun q => (attachedUpperCoefficient nu r epsilon retain cap N q : ℂ))
        (labelledProperPowerResidual 2 N
          (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width))‖ ≤
        error * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  classical
  have hBase := eventually_smoothPair_properPower_logAccuracy 0
    (K := K) (Cρ := 1) hb ha hwidth hgap hK (by norm_num) htheta0 htheta1 A error hError
  filter_upwards [hBase, hActive] with N hBaseN hActiveN
  intro hEven
  let Q := attachedUpperModuli nu r epsilon retain cap N
  let rho := attachedUpperCoefficient nu r epsilon retain cap N
  let B := Finset.Icc 1 (Nat.ceil (Real.exp width * (N : ℝ)))
  let residual := labelledProperPowerResidual 2 N
    (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff kappa N) width)
  let Qactive := Q.filter (fun q => rho q ≠ 0)
  have hSame : finiteProductSignedError B Qactive N (fun q => (rho q : ℂ)) residual =
      finiteProductSignedError B Q N (fun q => (rho q : ℂ)) residual := by
    unfold finiteProductSignedError
    dsimp only [Qactive]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q hq hnot
    have hzero : rho q = 0 := by
      by_contra hnonzero
      exact hnot (Finset.mem_filter.mpr ⟨hq, hnonzero⟩)
    simp only [hzero, Complex.ofReal_zero, zero_mul]
  change ‖finiteProductSignedError B Q N (fun q => (rho q : ℂ)) residual‖ ≤ _
  rw [← hSame]
  refine hBaseN B Qactive (fun q => (rho q : ℂ)) dyadicCutoff (fun _ h => h) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    change q ∈ Q.filter (fun q => rho q ≠ 0) at hq
    obtain ⟨hqQ, hqActive⟩ := Finset.mem_filter.mp hq
    have hSquarefree : Squarefree q :=
      actualSmallRoughModuli_squarefree (retain N) N (cap N) _ _ hqQ
    exact ⟨Nat.pos_of_ne_zero hSquarefree.ne_zero, hActiveN hEven q hqQ hqActive⟩
  · intro q _
    have hRho : |rho q| ≤ 1 :=
      actualSmallRoughRho_abs_le_one (retain N) N (cap N) _ _ _ q
    simpa only [Complex.norm_real, Real.norm_eq_abs, pow_zero, mul_one] using hRho
  · intro s hs
    change smoothGateUpperStep 1 (1 - s) = 1
    exact smoothGateUpperStep_eq_one (by norm_num) (sub_nonneg.mpr hs)
  · intro s hs
    change smoothGateUpperStep 1 (1 - s) = 0
    exact smoothGateUpperStep_eq_zero (by norm_num) (by linarith)
  · intro s
    exact smoothGateUpperStep_bounds 1 (1 - s)

end
end ImbalancedChen.P3BActualSmoothProperPower
