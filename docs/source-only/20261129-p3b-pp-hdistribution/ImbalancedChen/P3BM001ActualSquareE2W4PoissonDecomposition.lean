import ImbalancedChen.P3BM001ActualSquareE2W4PoissonZero
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonTail

/-! Exact F041 split into determinant diagonal, zero Poisson mode,
retained nonzero modes and discarded modes on the same signed beta. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonSmoothCutoff OriginalSmoothPoissonTail
open scoped BigOperators

def f041BetaKernelCommonNonzeroPoisson (a : MediumAtom) (p : F041W4Block)
    (q : F041BetaKey) (X : ℝ) : ℂ :=
  let D : ℝ := 2^p.1
  let C : ℝ := 2^p.2.1
  ∑ c ∈ smoothMajorantCarrier C,
    if q.2.Coprime c then (scaledDyadicCutoff C c : ℂ) *
      ∑ m ∈ (f041RetainedPoissonFrequency (f041CommonPoissonCutoff D C X)).erase 0,
        frequency D c a.residue q.1 (q.2 : ℤ) m
    else 0

private theorem f041BetaKernelCommonPoisson_eq_zero_add_retained
    (a : MediumAtom) (p : F041W4Block) (q : F041BetaKey) (X : ℝ) :
    f041BetaKernelCommonPoisson a p q X =
      f041BetaPoissonZeroKernel a p q + f041BetaKernelCommonNonzeroPoisson a p q X := by
  unfold f041BetaKernelCommonPoisson f041BetaPoissonZeroKernel f041BetaKernelCommonNonzeroPoisson
  dsimp only
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases hq : q.2.Coprime c
  · simp only [if_pos hq]
    let U := f041RetainedPoissonFrequency
      (f041CommonPoissonCutoff ((2 : ℝ)^p.1) ((2 : ℝ)^p.2.1) X)
    let f := frequency ((2 : ℝ)^p.1) c a.residue q.1 (q.2 : ℤ)
    let w : ℂ := (scaledDyadicCutoff ((2 : ℝ)^p.2.1) c : ℂ)
    have h0 : (0 : ℤ) ∈ U := (f041_mem_retainedPoissonFrequency 0 _).mpr (by simp)
    change w * (∑ m ∈ U, f m) = w * f 0 + w * ∑ m ∈ U.erase 0, f m
    rw [← sum_erase_add U f h0, mul_add]
    exact add_comm _ _
  · simp only [if_neg hq, add_zero]

/-- The actual W4 block now has a single disjoint frequency decomposition.
The level coprimality restriction removes only zero beta coefficients. -/
theorem f041W4SmoothBlock_eq_diagonal_add_zero_add_retained_add_tail
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (X : ℝ) :
    let I := f041BetaImage a k S i y H p
    let T := (I.filter (fun q => q.1 ≠ 0)).filter (fun q => a.residue.natAbs.Coprime q.2)
    let β := f041ActualBeta a k S i y p₁ t H p
    (f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p : ℂ) =
      (∑ q ∈ I.filter (fun q => q.1 = 0), β q * f041BetaKernel a dyadicCutoff p q) +
      ((∑ q ∈ T, β q * f041BetaPoissonZeroKernel a p q) +
        (∑ q ∈ T, β q * f041BetaKernelCommonNonzeroPoisson a p q X) +
        ∑ q ∈ T, β q * f041BetaKernelPoissonTail a p q X) := by
  intro I T β
  rw [f041W4SmoothBlock_eq_diagonal_add_offDiagonal]
  congr 1
  have hGate : (∑ q ∈ I.filter (fun q => q.1 ≠ 0), β q * f041BetaKernel a dyadicCutoff p q) =
      ∑ q ∈ T, β q * f041BetaKernel a dyadicCutoff p q := by
    simp only [T, sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hq : a.residue.natAbs.Coprime q.2
    · simp only [if_pos hq]
    · simp only [if_neg hq, show β q = 0 from
        f041ActualBeta_eq_zero_of_not_level_coprime a k S i y p₁ t H p q hq, zero_mul, ite_self]
  change (∑ q ∈ I.filter (fun q => q.1 ≠ 0), β q * f041BetaKernel a dyadicCutoff p q) = _
  rw [hGate]
  simp_rw [f041BetaKernel_eq_commonPoisson_add_tail a p _ X,
    f041BetaKernelCommonPoisson_eq_zero_add_retained a p _ X, mul_add, sum_add_distrib]

end
end ImbalancedChen.Part3.M001
