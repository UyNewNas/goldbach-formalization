import ImbalancedChen.P3BM001ActualCross
import ImbalancedChen.Part3E1PhysicalTail

/-!
Bind the restored M-001 cross sum to the existing Gevrey Poisson consumer.
The restored sum and its consumer use the same physical moduli, carriers,
cutoff, sign and literal Lambda coefficient.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

private theorem cross_restored_row_eq_existing
    (a : MediumAtom) (q d r s n : ℕ) :
    crossWeight a (actualDispersionLambda a)
        (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) q d r s n *
      (∑ m ∈ smoothMajorantCarrier a.V,
        if n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m
        then (GevreyCutoff.cutoff ((m : ℝ) / a.V) : ℂ) else 0) =
    ∑ n' ∈ a.alphaCarrier,
      E1Finite.physicalSameCutoffS2Fibre a.V a.residue q d r s n n'
        ((GevreyCutoff.cutoff ((q : ℝ) / a.Q1) : ℂ) *
          actualDispersionLambda a d r * star (actualDispersionLambda a d s) *
          a.alpha n * star (a.alpha n')) := by
  by_cases hn : n.Coprime (q * d * r)
  · have hprogression :
        (∑ m ∈ smoothMajorantCarrier a.V,
          if n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m
          then (GevreyCutoff.cutoff ((m : ℝ) / a.V) : ℂ) else 0) =
        E1Finite.physicalSameCutoffS2Progression a.V a.residue (q * d * r) n := by
      unfold E1Finite.physicalSameCutoffS2Progression E1Finite.physicalProfileS2Progression
      apply sum_congr rfl
      intro m _
      have hcast : GevreyCutoff.cutoffSchwartz ((m : ℝ) / a.V) =
          (GevreyCutoff.cutoff ((m : ℝ) / a.V) : ℂ) := rfl
      rw [hcast, Nat.mul_comm m n]
      by_cases hc : crossCongruent a (q * d) r n m
      · have hmod : Int.ModEq ((q * d * r : ℕ) : ℤ) ((n * m : ℕ) : ℤ) a.residue := hc
        simp only [if_pos (And.intro hn hc), if_pos hmod]
      · have hmod : ¬Int.ModEq ((q * d * r : ℕ) : ℤ) ((n * m : ℕ) : ℤ) a.residue := hc
        have hkeep : ¬(n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m) :=
          fun h => hc h.2
        simp only [if_neg hkeep, if_neg hmod]
    rw [hprogression]
    simp only [crossWeight, mass, star_mul, star_div₀, star_natCast, star_sum, sum_div,
      mul_sum, sum_mul]
    apply sum_congr rfl
    intro n' _
    by_cases hn' : n'.Coprime (q * d * s)
    · simp only [if_pos hn', E1Finite.physicalSameCutoffS2Fibre, if_pos (And.intro hn hn'),
        div_eq_mul_inv]
      ring
    · have hkeep : ¬(n.Coprime (q * d * r) ∧ n'.Coprime (q * d * s)) := fun h => hn' h.2
      simp only [if_neg hn', star_zero, zero_div, mul_zero, zero_mul,
        E1Finite.physicalSameCutoffS2Fibre, if_neg hkeep]
  · have hkeep (m : ℕ) : ¬(n.Coprime (q * d * r) ∧ crossCongruent a (q * d) r n m) :=
      fun h => hn h.1
    simp only [if_neg (hkeep _), sum_const_zero, mul_zero]
    symm
    apply sum_eq_zero
    intro n' _
    exact if_neg (fun h => hn h.1)

/-- The full restored term in the exact `ana:cross` split is the already
defined physical Poisson block. -/
theorem actualDyadicCrossSum_restored_eq_physicalSameCutoffS2
    (a : MediumAtom) (j k : ℕ) :
    actualDyadicCrossSum a j k GevreyCutoff.cutoff (fun ell r _ n m =>
      n.Coprime (ell * r) ∧ crossCongruent a ell r n m) =
    ∑ d ∈ dyadicCarrier j, E1Finite.physicalSameCutoffS2FixedD
      (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha := by
  unfold actualDyadicCrossSum crossSum E1Finite.physicalSameCutoffS2FixedD
  simp only [cross_restored_row_eq_existing]
  rw [sum_comm (s := primitiveSmoothMajorantCarrier a) (t := dyadicCarrier j)]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro q _
  let F (r s n n' : ℕ) :=
    E1Finite.physicalSameCutoffS2Fibre a.V a.residue q d r s n n'
      ((GevreyCutoff.cutoff ((q : ℝ) / a.Q1) : ℂ) *
        actualDispersionLambda a d r * star (actualDispersionLambda a d s) *
        a.alpha n * star (a.alpha n'))
  change (∑ r ∈ dyadicCarrier k, ∑ s ∈ dyadicCarrier k,
      ∑ n ∈ a.alphaCarrier, ∑ n' ∈ a.alphaCarrier, F r s n n') =
    ∑ n ∈ a.alphaCarrier, ∑ s ∈ dyadicCarrier k, ∑ n' ∈ a.alphaCarrier,
      ∑ r ∈ dyadicCarrier k, F r s n n'
  calc
    _ = ∑ s ∈ dyadicCarrier k, ∑ r ∈ dyadicCarrier k,
        ∑ n ∈ a.alphaCarrier, ∑ n' ∈ a.alphaCarrier, F r s n n' := sum_comm
    _ = ∑ s ∈ dyadicCarrier k, ∑ n ∈ a.alphaCarrier,
        ∑ n' ∈ a.alphaCarrier, ∑ r ∈ dyadicCarrier k, F r s n n' := by
      apply sum_congr rfl
      intro s _
      rw [sum_comm (s := dyadicCarrier k) (t := a.alphaCarrier)]
      apply sum_congr rfl
      intro n _
      exact sum_comm
    _ = _ := sum_comm

/-- On the actual dyadic carriers the restored progression minus its
exact zero term is the complete signed Gevrey Fourier series. -/
theorem actualDyadicCrossSum_restored_sub_zero_eq_full
    {B : ℕ} {sigma kappa c0 : ℝ} {a : MediumAtom}
    (hAdm : MediumAdmissible B sigma kappa c0 a) (j k : ℕ) :
    actualDyadicCrossSum a j k GevreyCutoff.cutoff (fun ell r _ n m =>
        n.Coprime (ell * r) ∧ crossCongruent a ell r n m) -
      (∑ d ∈ dyadicCarrier j, E1Finite.physicalSameCutoffS2ZeroFixedD
        (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
        (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha) =
    ∑ d ∈ dyadicCarrier j, E1Finite.sameCutoffFullS2FixedD
      (smoothMajorantCarrier a.Q1) (dyadicCarrier k) a.alphaCarrier d a.residue a.V
      (fun q => GevreyCutoff.cutoff ((q : ℝ) / a.Q1)) (actualDispersionLambda a d) a.alpha := by
  obtain ⟨_, hV, hQ, _⟩ := hAdm
  rw [actualDyadicCrossSum_restored_eq_physicalSameCutoffS2, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  exact E1Finite.physicalSameCutoffS2FixedD_sub_zero _ _ _ _ _ _ _
    (zero_lt_one.trans_le hV) (dyadicCarrier_pos hd)
    (fun _ hq => smoothMajorantCarrier_pos hQ hq) (fun _ hr => dyadicCarrier_pos hr)

end
end ImbalancedChen.Part3.M001
