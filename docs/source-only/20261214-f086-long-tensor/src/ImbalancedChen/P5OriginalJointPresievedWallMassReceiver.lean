import ImbalancedChen.P5OriginalJointPresievedActualWall
import ImbalancedChen.P5OriginalJointPresievedWallBrun

/-! F086: the actual long remainder is controlled by its absolute
reciprocal-totient mass, using the explicit physical Brun bound.
This receiver does not assert that the mass is small. SOURCE ONLY. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open OriginalCommonBetaActualParameters OriginalPresievedRoughRank
open All16MarkedCommonFineAssembly OriginalJointPresievedWallBrun

def remainderAbsTotientMass (R n N m Q : ℕ) (eta : ℚ) (rho B : ℝ)
    (M : Set (ℝ × ℝ)) : ℝ :=
  ∑ q ∈ (remainderSupport R n N m eta rho M).filter (fun q => Q < q),
    |remainderRho R n N m eta rho B M q| / (Nat.totient q : ℝ)

/-- The exact original signed AP remainder, not a different coefficient,
has a uniform explicit positive majorant on its full physical modulus. -/
theorem eventually_abs_actual_long_remainder_le_totient_mass :
    ∀ᶠ N : ℕ in atTop, ∀ n m Q R : ℕ, ∀ eta : ℚ, 0 < eta →
      ∀ nu epsilon : ℝ, 0 < nu → 0 < epsilon →
      epsilon < epsilonBudget n eta nu → ∀ M : Set (ℝ × ℝ),
        |∑ q ∈ remainderSupport R n N m eta (nu*epsilon^2) M,
          remainderRho R n N m eta (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) M q *
            longTest N Q q| ≤
        (602*(N:ℝ)/Real.log (N:ℝ)) *
          remainderAbsTotientMass R n N m Q eta (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) M := by
  filter_upwards [eventually_abs_APError_le_physicalBrun,
    eventually_gt_atTop (1 : ℕ)] with N hBrun hN
  intro n m Q R eta heta nu epsilon hnu he heBudget M
  let rho := nu*epsilon^2
  let B := (N:ℝ)^(nu*epsilon)
  let S := remainderSupport R n N m eta rho M
  let f := remainderRho R n N m eta rho B M
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hlog := Real.log_pos hn
  have hfac : 0 ≤ 602*(N:ℝ)/Real.log (N:ℝ) := by positivity
  change |∑ q ∈ S, f q * longTest N Q q| ≤ _
  calc
    _ ≤ ∑ q ∈ S, |f q * longTest N Q q| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ S, if Q < q then
        (602*(N:ℝ)/Real.log (N:ℝ)) * (|f q|/(Nat.totient q:ℝ)) else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases hQ : Q < q
      · rw [if_pos hQ]
        simp only [longTest, if_pos hQ, abs_mul]
        by_cases hz : f q = 0
        · simp [hz]
        · have hprofile := active_remainder_profile hN heta hnu he heBudget hz
          have hphi : (0:ℝ)<Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hprofile.1
          calc
            _ ≤ |f q|*(602*(N:ℝ)/((Nat.totient q:ℝ)*Real.log (N:ℝ))) :=
              mul_le_mul_of_nonneg_left (hBrun q hprofile.1 hprofile.2.2.2.2.le) (abs_nonneg _)
            _ = _ := by field_simp [hphi.ne',hlog.ne'] <;> ring
      · simp [longTest,hQ]
    _ = _ := by
      unfold remainderAbsTotientMass
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hQ : Q < q <;> simp [hQ,rho,B,f]

#print axioms eventually_abs_actual_long_remainder_le_totient_mass
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
