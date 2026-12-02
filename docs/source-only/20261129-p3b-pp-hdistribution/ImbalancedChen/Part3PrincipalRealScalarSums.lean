import ImbalancedChen.Part3PrincipalRealPositiveC
import ImbalancedChen.Part3ActualPrincipalSpatialContinuity
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Exact zero and nonzero Fourier sums of the actual positive-c rows.
The divisor amplitude is the original complex power normalization. -/

namespace ImbalancedChen.Part3.NormalizedEisensteinPrimeAmplitude20261026b

noncomputable section
open Part3ActualRamanujanDirichletSeries

def normalizedDivisorAmplitude (n : ℕ) (s : ℂ) : ℂ :=
  (n : ℂ) ^ (s - 1 / 2) * divisorFactor n (2 * s)

end
end ImbalancedChen.Part3.NormalizedEisensteinPrimeAmplitude20261026b

namespace ImbalancedChen.Part3.PrincipalRealScalarSums20261202

noncomputable section
open PrincipalRealPositiveC20261202 Part3ActualRamanujanDirichletSeries
open Part3ActualRamanujanBesselNormalConvergence
open NormalizedEisensteinPrimeAmplitude20261026b
open ComplexOrderKBridgeSourceOnly
open _root_.ImbalancedChen.Part3.RealOrderKExceptionalSourceOnly (realOrderK)

theorem pnat_rpow_tsum_eq_zeta (u : ℝ) (hu : 1 < u) :
    ((∑' c : ℕ+, (((c : ℕ) : ℝ) ^ (-u)) : ℝ) : ℂ) = riemannZeta (u : ℂ) := by
  let f (c : ℕ) : ℂ := 1 / (c : ℂ) ^ (u : ℂ)
  have hu' : 1 < (u : ℂ).re := by simpa only [Complex.ofReal_re] using hu
  have hU : (u : ℂ) ≠ 0 := Complex.ne_zero_of_one_lt_re hu'
  rw [zeta_eq_tsum_one_div_nat_cpow hu']
  change _ = ∑' c : ℕ, f c
  calc
    _ = ∑' c : ℕ+, f c := by
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro c
      dsimp only [f]
      rw [Complex.ofReal_cpow (Nat.cast_nonneg (c : ℕ)), Complex.ofReal_neg,
        Complex.ofReal_natCast, Complex.cpow_neg, one_div]
    _ = _ := by
      apply tsum_subtype_eq_of_support_subset (s := {c : ℕ | 0 < c})
      intro c hc
      change 0 < c
      apply Nat.pos_of_ne_zero
      intro hc0
      subst c
      exact hc (by simp [f, Complex.zero_cpow hU])

theorem positiveCScalarFourier_tsum_zero (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y) :
    (∑' c : ℕ+, positiveCScalarFourier (c : ℕ) s y hy 0) =
      riemannZeta (2 * (s : ℂ) - 1) *
        (((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((s : ℂ) - 1 / 2) / Complex.Gamma (s : ℂ)) *
          (y : ℂ) ^ (1 - (s : ℂ))) := by
  let A : ℝ := (Real.sqrt Real.pi * Real.Gamma (s - 1 / 2) / Real.Gamma s) * y ^ (1 - s)
  have hs' : 1 < 2 * s - 1 := by linarith
  have hζ : ((∑' c : ℕ+, ((c : ℕ) : ℝ) ^ (1 - 2 * s) : ℝ) : ℂ) =
      riemannZeta (2 * (s : ℂ) - 1) := by
    rw [show 1 - 2 * s = -(2 * s - 1) by ring]
    simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one] using pnat_rpow_tsum_eq_zeta (2 * s - 1) hs'
  have hA : (A : ℂ) =
      ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((s : ℂ) - 1 / 2) / Complex.Gamma (s : ℂ)) *
        (y : ℂ) ^ (1 - (s : ℂ)) := by
    simp only [A, Complex.ofReal_mul, Complex.ofReal_div, ← Complex.Gamma_ofReal,
      Complex.ofReal_cpow hy.le, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  calc
    _ = ∑' c : ℕ+, ((((c : ℕ) : ℝ) ^ (1 - 2 * s) * A : ℝ) : ℂ) := by
      apply tsum_congr
      intro c
      let : NeZero (c : ℕ) := ⟨c.pos.ne'⟩
      exact positiveCScalarFourier_zero (c : ℕ) s hs y hy
    _ = _ := by
      simp_rw [Complex.ofReal_mul]
      rw [tsum_mul_right, ← Complex.ofReal_tsum, hζ, hA]

/-- Both integer frequency signs have the same finite positive-divisor gate. -/
theorem pnat_signed_divisor_tsum (s : ℝ) (n : ℤ) (hn : n ≠ 0) :
    (∑' c : ℕ+, if ((c : ℕ) : ℤ) ∣ n then
      ((((c : ℕ) : ℝ) ^ (1 - 2 * s) : ℝ) : ℂ) else 0) =
      divisorFactor n.natAbs (2 * (s : ℂ)) := by
  let f (c : ℕ) : ℂ := if c ∣ n.natAbs then (c : ℂ) ^ (1 - 2 * (s : ℂ)) else 0
  have hnabs := (Int.natAbs_pos.mpr hn).ne'
  have hd (c : ℕ) : (c : ℤ) ∣ n ↔ c ∣ n.natAbs :=
    Int.dvd_natAbs.symm.trans Int.natCast_dvd_natCast
  calc
    _ = ∑' c : ℕ+, f c := by
      apply tsum_congr
      intro c
      dsimp only [f]
      simp only [hd, Complex.ofReal_cpow (Nat.cast_nonneg (c : ℕ)), Complex.ofReal_natCast,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    _ = ∑' c : ℕ, f c := by
      apply tsum_subtype_eq_of_support_subset (s := {c : ℕ | 0 < c})
      intro c hc
      change 0 < c
      apply Nat.pos_of_ne_zero
      intro hc0
      subst c
      exact hc (by simp [f, hnabs])
    _ = ∑ c ∈ n.natAbs.divisors, f c := by
      apply tsum_eq_sum
      intro c hc
      have hnot : ¬ c ∣ n.natAbs := fun h => hc (Nat.mem_divisors.mpr ⟨h, hnabs⟩)
      simp [f, hnot]
    _ = _ := by
      unfold divisorFactor
      exact Finset.sum_congr rfl (fun c hc => if_pos (Nat.dvd_of_mem_divisors hc))

theorem fourierBesselTerm_zero_eq_amplitude (k : ℕ) (s : ℂ) (y : ℝ) :
    fourierBesselTerm k s y 0 =
      normalizedDivisorAmplitude (k + 1) s *
        complexOrderK (s - 1 / 2) (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y) := by
  simp [fourierBesselTerm, normalizedDivisorAmplitude, phase]

theorem positiveCScalarFourier_tsum_nonzero (s : ℝ) (hs : 1 < s) (y : ℝ) (hy : 0 < y)
    (n : ℤ) (hn : n ≠ 0) :
    (∑' c : ℕ+, positiveCScalarFourier (c : ℕ) s y hy n) =
      (2 * (Real.pi : ℂ) ^ (s : ℂ) / Complex.Gamma (s : ℂ)) *
        (Real.sqrt y : ℂ) * fourierBesselTerm (n.natAbs - 1) (s : ℂ) y 0 := by
  let A : ℝ := 2 * Real.pi ^ s / Real.Gamma s * |(n : ℝ)| ^ (s - 1 / 2) * Real.sqrt y *
    realOrderK (s - 1 / 2) (2 * Real.pi * |(n : ℝ)| * y)
  have hindex : n.natAbs - 1 + 1 = n.natAbs := Nat.sub_add_cancel (Int.natAbs_pos.mpr hn)
  have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hK :
      (realOrderK (s - 1 / 2) (2 * Real.pi * (n.natAbs : ℝ) * y) : ℂ) =
        complexOrderK ((s : ℂ) - 1 / 2) (2 * Real.pi * (n.natAbs : ℝ) * y) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using
      (complexOrderK_real (s - 1 / 2) (2 * Real.pi * (n.natAbs : ℝ) * y)).symm
  have hA : (A : ℂ) =
      (2 * (Real.pi : ℂ) ^ (s : ℂ) / Complex.Gamma (s : ℂ)) *
        (n.natAbs : ℂ) ^ ((s : ℂ) - 1 / 2) * (Real.sqrt y : ℂ) *
        complexOrderK ((s : ℂ) - 1 / 2) (2 * Real.pi * (n.natAbs : ℝ) * y) := by
    simp only [A, habs, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow (Nat.cast_nonneg n.natAbs),
      Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one,
      ← Complex.Gamma_ofReal, hK]
  calc
    _ = ∑' c : ℕ+, (if ((c : ℕ) : ℤ) ∣ n
        then ((((c : ℕ) : ℝ) ^ (1 - 2 * s) : ℝ) : ℂ) else 0) * (A : ℂ) := by
      apply tsum_congr
      intro c
      let : NeZero (c : ℕ) := ⟨c.pos.ne'⟩
      exact positiveCScalarFourier_nonzero (c : ℕ) s hs y hy n hn
    _ = _ := by
      rw [tsum_mul_right, pnat_signed_divisor_tsum s n hn, hA,
        fourierBesselTerm_zero_eq_amplitude, hindex, normalizedDivisorAmplitude]
      ring

end
end ImbalancedChen.Part3.PrincipalRealScalarSums20261202
