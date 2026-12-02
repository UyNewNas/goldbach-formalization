import ImbalancedChen.P3BM001ActualSquareE2W4B15PositiveHolomorphic
import ImbalancedChen.Part3OriginalHolomorphicWeightSum

/-! Absolute summability over individual vectors of all even weights at the
actual B15 level, signed mark in absolute value, and compact spectral test. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Finset CommonIntervalFourier ActualPoissonNormalizedFSourceOnly
open OriginalHolomorphicWeightSum20261112 (basisTerm holomorphic_absolute)
open OriginalHolomorphicPeterssonSpace20261112 (BasisIndex)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open private b15_scales_pos from ImbalancedChen.P3BM001ActualSquareE2W4B15NegativeTensor

/-- Absolute summability before grouping the basis at each occupied member of
the original signed dyadic carrier and each occupied original Poisson index. -/
theorem f041ActualBeta_signedPoissonBlock_holomorphic_absolute
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (H : ℝ) (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0)
    {q : ℤ × ℕ} (hq : q ∈ f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU)
    {n : ℕ} (hn : n ∈ commonBlock (f041CommonPoissonCutoff (2^p.1) (2^p.2.1) X) j)
    (l : D4 → ℤ) :
    letI : NeZero q.2 := ⟨(b15_scales_pos a k S i y H p Y Z negativeU hq).2.2.ne'⟩
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let Φ := spectralTest l (spectralScale (a.residue.natAbs : ℝ) (2^j) Y Z (2^p.2.1))
    Summable (fun t : (Σ r : ℕ, BasisIndex q.2 (r+1)) => ‖basisTerm q.2 n h.natAbs Φ t.1 t.2‖) := by
  intro h Φ
  obtain ⟨hY,hZ,hz⟩ := b15_scales_pos a k S i y H p Y Z negativeU hq
  let : NeZero q.2 := ⟨hz.ne'⟩
  have hA : 0 < (a.residue.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  have hscale : 0 < spectralScale (a.residue.natAbs : ℝ) (2^j) Y Z (2^p.2.1) := by
    unfold spectralScale
    positivity
  have hU := (Finset.mem_filter.mp hq).2.2.1
  have hq0 : q.1 ≠ 0 := by
    cases negativeU
    · exact ne_of_gt hU
    · exact ne_of_lt hU
  have hh : 0 < h.natAbs := Int.natAbs_pos.mpr (by
    cases negativeM <;> simp [h, mul_ne_zero ha hq0])
  have hnPos : 0 < n := (pow_pos (by decide : 0 < (2 : ℕ)) j).trans_le (Finset.mem_Ico.mp hn).1
  exact holomorphic_absolute q.2 n h.natAbs hnPos hh l hscale

end
end ImbalancedChen.Part3.M001
