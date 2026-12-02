import ImbalancedChen.P3BM001ActualSquareE2W4PoissonDyadic
import ImbalancedChen.Part3ActualPoissonNormalizedFScalar

/-! The normalized amplitude in the frozen F041 reciprocal kernel on the
actual signed Poisson blocks. The discrete modulus and its gate are kept. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier CommonSmoothCutoff OriginalSmoothPoissonTail
  ActualNormalizedSmoothF ActualPoissonNormalizedFSourceOnly
open scoped BigOperators FourierTransform SchwartzMap

/-- The literal signed Fourier factor at one W4 summand is the compact
normalized amplitude at the manuscript's spectral coordinate. The original
complete sum retains both its inverse-level argument and its signed input. -/
private theorem f041PoissonTerm_eq_normalized
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool) {q : F041BetaKey}
    (hq : q ∈ f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0)
    {c n : ℕ} (hc : c ∈ smoothMajorantCarrier ((2 : ℝ)^p.2.1))
    (hn : n ∈ commonBlock
      (f041CommonPoissonCutoff ((2 : ℝ)^p.1) ((2 : ℝ)^p.2.1) X) j) :
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let A : ℝ := a.residue.natAbs
    let u : ℝ := q.1.natAbs
    let z : ℝ := q.2
    let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
    let σ : ℝ := if negativeM then -1 else 1
    let t := spectralArgument A n u z c / spectralScale A P Y Z C
    (scaledDyadicCutoff C c : ℂ) * frequency D c a.residue q.1 (q.2 : ℤ) m =
      (((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
        normalizedF (P * D / C) σ (point t (n / P) (u / Y) (z / Z))) *
        kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1) := by
  intro D C P A u z m σ t
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : 0 < A := by
    dsimp only [A]
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hqInfo := (mem_filter.mp hq).2
  have hu : 0 < u := by
    dsimp only [u]
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hqInfo.1)
  have hYlo : Y ≤ u := hqInfo.2.2.1
  have hYhi : u < 2 * Y := hqInfo.2.2.2.1
  have hZlo : Z ≤ z := hqInfo.2.2.2.2.1
  have hZhi : z < 2 * Z := hqInfo.2.2.2.2.2.1
  have hY : 0 < Y := by linarith only [hu, hYhi]
  have hZ : 0 < Z := by linarith only [hZhi, Nat.cast_nonneg (α := ℝ) q.2]
  have hz : 0 < z := hZ.trans_le hZlo
  have hc1 : 1 ≤ C := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast smoothMajorantCarrier_pos hc1 hc
  have hnInfo := mem_Ico.mp (show n ∈ Ico (2 ^ j)
    (min (2 ^ (j + 1))
      (f041CommonPoissonCutoff ((2 : ℝ)^p.1) ((2 : ℝ)^p.2.1) X + 1)) from hn)
  have hnlo : P ≤ (n : ℝ) := by
    dsimp only [P]
    exact_mod_cast hnInfo.1
  have hnhi : (n : ℝ) < 2 * P := by
    have h := (lt_min_iff.mp hnInfo.2).1
    rw [pow_succ, mul_comm] at h
    dsimp only [P]
    exact_mod_cast h
  have hn0 : 0 < (n : ℝ) := hP.trans_le hnlo
  have in_ratio {v M : ℝ} (hM : 0 < M) (hlo : M ≤ v) (hhi : v < 2 * M) :
      v / M ∈ Set.Icc (1 : ℝ) 2 :=
    ⟨(le_div_iff₀ hM).mpr (by simpa using hlo), (div_le_iff₀ hM).mpr hhi.le⟩
  have hm : (m : ℝ) = σ * (n : ℝ) := by
    cases negativeM <;> simp [m, σ]
  have hArg : (D / (c : ℝ)) * (m : ℝ) = σ * (D / (c : ℝ)) * (n : ℝ) := by
    rw [hm]
    ring
  have hChart : chart (c / C) (n / P) (u / Y) (z / Z) =
      point t (n / P) (u / Y) (z / Z) :=
    chart_eq_spectral_point hA hP hY hZ hC hc0 hn0 hu hz
  have hScalar :=
    poisson_scalar_match hD hC hP hY hZ hc0 (in_ratio hP hnlo hnhi)
      (in_ratio hY hYlo hYhi) (in_ratio hZ hZlo hZhi) σ
  rw [hChart] at hScalar
  simp only [frequency, Complex.real_smul, scaledDyadicCutoff, hArg, ← mul_assoc, ← Complex.ofReal_mul]
  exact congrArg
    (fun v => v * kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)) hScalar

/-- Insert the normalized amplitude throughout the original W4 Poisson
block, on exactly the beta support and frequency interval used in F041. -/
theorem f041ActualBeta_signedPoissonBlock_eq_normalized
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let A : ℝ := a.residue.natAbs
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let σ : ℝ := if negativeM then -1 else 1
    (∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM) =
      ∑ q ∈ T, ∑ c ∈ smoothMajorantCarrier C, if q.2.Coprime c then
        ∑ n ∈ I,
          let u : ℝ := q.1.natAbs
          let z : ℝ := q.2
          let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
          let t := spectralArgument A n u z c / spectralScale A P Y Z C
          β q * ((((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
            normalizedF (P * D / C) σ (point t (n / P) (u / Y) (z / Z))) *
            kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1))
        else 0 := by
  intro T β D C P A I σ
  apply sum_congr rfl
  intro q hq
  unfold f041BetaKernelSignedPoissonBlock
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro c hc
  by_cases hcop : q.2.Coprime c
  · simp only [if_pos hcop, mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [f041PoissonTerm_eq_normalized a k S i y H p Y Z negativeU hq X j negativeM ha hc hn]
  · simp only [if_neg hcop, mul_zero]

end
end ImbalancedChen.Part3.M001
