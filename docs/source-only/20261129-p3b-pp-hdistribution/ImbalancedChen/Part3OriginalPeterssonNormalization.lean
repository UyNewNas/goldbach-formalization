import ImbalancedChen.Part3OriginalPeterssonPretrace

namespace ImbalancedChen.Part3.OriginalPeterssonNormalization20261112

noncomputable section
open Complex Matrix
open scoped MatrixGroups UpperHalfPlane ComplexConjugate
open OriginalHolomorphicCuspFrames20261110 OriginalHolomorphicPeterssonSpace20261112
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalPeterssonPretrace20261112 NativeHolomorphicFourierNormalization20261102s

theorem raw_eq_scaled_R (N : ℕ) (hN : 0 < N) (j : ℕ) (f : Forms N (j+1))
    (g : SL(2,ℤ)) {m : ℕ} (hm : 0 < m) :
    raw N hN (j+1) g m f = (coefficientScale j m : ℂ)*frameR N hN (j+1) f g m :=
  frame_qExpansion_eq_scaled_R N hN j f g hm

/-- The factor 4π follows from the literal vertical integral and (4.7). -/
theorem normalized_P_coefficient (N : ℕ) [NeZero N] (j : ℕ) (g h : SL(2,ℤ))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (((Real.sqrt m / Real.sqrt n)^(2*j+1) : ℝ) : ℂ) *
      raw N (NeZero.pos N) (j+1) h n (Pvector N (j+1) g m) =
      ((4*Real.pi*Real.Gamma (2*(j:ℝ)+1) : ℝ) : ℂ) *
        ∑ i, conj (frameR N (NeZero.pos N) (j+1) (formsBasis N (j+1) i) g m) *
          frameR N (NeZero.pos N) (j+1) (formsBasis N (j+1) i) h n := by
  rw [coefficient_of_Pvector, ← normalization_factor hm hn]
  simp only [Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [raw_eq_scaled_R N _ j _ g hm, raw_eq_scaled_R N _ j _ h hn, map_mul,
    Complex.conj_ofReal]
  ring

end
end ImbalancedChen.Part3.OriginalPeterssonNormalization20261112
