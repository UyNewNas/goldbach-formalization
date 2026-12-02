import ImbalancedChen.P3BM001ActualSquareE2W4PoissonSeparation
import ImbalancedChen.Part3OriginalNonzeroCuspOneSource

/-! Arithmetic conversion of the signed W4 Poisson modes to the fixed cusp-one chart. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonSmoothCutoff
open OriginalSmoothPoissonTail OriginalSmoothPoissonTail.Physical
open OriginalNonzeroCuspOneSource20261102
open scoped FourierTransform SchwartzMap

private theorem kloosterman_both_negative {c : ℕ} [NeZero c] (m n : ℤ) :
    kloosterman c (-m) (-n) = kloosterman c m n := by
  rw [kloosterman_eq_zmod (c := c), kloosterman_eq_zmod (c := c)]
  have hbij : Function.Bijective (fun u : ZMod c => -u) :=
    ⟨fun u v h => neg_injective h, fun u => ⟨-u, neg_neg u⟩⟩
  apply Fintype.sum_bijective (fun u : ZMod c => -u) hbij
  intro u
  by_cases hu : IsUnit u
  · have hnu : IsUnit (-u) := hu.neg
    have hi : (-u)⁻¹ = -u⁻¹ := ZMod.inv_eq_of_mul_eq_one c (-u) (-u⁻¹)
      (by simpa only [neg_mul_neg] using ZMod.mul_inv_of_unit u hu)
    simp only [if_pos hu, if_pos hnu, Int.cast_neg, hi]
    congr 1
    ring
  · have hnu : ¬IsUnit (-u) := fun h => hu (by simpa only [neg_neg] using h.neg)
    simp only [if_neg hu, if_neg hnu]

/-- The actual W4 complete sum in the manuscript's fixed cusp chart. Making
the first frequency positive changes the second signed index by the same
sign, before forming the inverse cusp phase. -/
theorem f041SignedPoissonKloosterman_eq_positive_cuspOne
    (a : MediumAtom) (q : F041BetaKey) (c n : ℕ) [NeZero c]
    (hz : 0 < q.2) (hzc : q.2.Coprime c) (negativeM : Bool) :
    let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
    let h : ℤ := if negativeM then -(a.residue * q.1) else a.residue * q.1
    kloosterman c (m * inverseResidue c q.2) (a.residue * q.1) =
      P3Period64NativeReconstructionSourceOnly.e (-(h : ℝ) / (q.2 : ℝ)) *
        cuspOneMatrixSum q.2 c hzc (n : ℤ) h := by
  cases negativeM
  · simpa only [Bool.false_eq_true, if_false, neg_div] using
      physical_kloosterman_eq_cuspOne q.2 c hz hzc (n : ℤ) (a.residue * q.1)
  · simp only [if_true, neg_mul]
    rw [show kloosterman c (-((n : ℤ) * inverseResidue c q.2)) (a.residue * q.1) =
      kloosterman c ((n : ℤ) * inverseResidue c q.2) (-(a.residue * q.1)) by
      simpa only [neg_neg] using
        kloosterman_both_negative (c := c) ((n : ℤ) * inverseResidue c q.2)
          (-(a.residue * q.1))]
    simpa only [neg_div] using
      physical_kloosterman_eq_cuspOne q.2 c hz hzc (n : ℤ) (-(a.residue * q.1))

/-- The same conversion with the original signed Schwartz Fourier argument. -/
theorem f041SignedPoissonFrequency_eq_positive_cuspOne
    (a : MediumAtom) (q : F041BetaKey) (D : ℝ) (c n : ℕ) [NeZero c]
    (hz : 0 < q.2) (hzc : q.2.Coprime c) (negativeM : Bool) :
    let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
    let h : ℤ := if negativeM then -(a.residue * q.1) else a.residue * q.1
    frequency D c a.residue q.1 (q.2 : ℤ) m =
      (D / (c : ℝ)) • (𝓕 dyadicCutoffSchwartz) ((D / (c : ℝ)) * (m : ℝ)) *
        (P3Period64NativeReconstructionSourceOnly.e (-(h : ℝ) / (q.2 : ℝ)) *
          cuspOneMatrixSum q.2 c hzc (n : ℤ) h) := by
  intro m h
  unfold frequency
  rw [f041SignedPoissonKloosterman_eq_positive_cuspOne a q c n hz hzc negativeM]

end
end ImbalancedChen.Part3.M001
