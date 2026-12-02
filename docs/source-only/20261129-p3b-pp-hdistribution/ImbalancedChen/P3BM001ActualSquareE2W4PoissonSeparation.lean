import ImbalancedChen.P3BM001ActualSquareE2W4PoissonNormalized
import ImbalancedChen.Part3NativePeriod64Reconstruction
import ImbalancedChen.Part3ActualWeightedSpectralBudget

/-! F041, the exact Fourier separation of the original signed W4 Poisson
block and the summable coefficient cost at its occupied physical scale. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier CommonSmoothCutoff OriginalSmoothPoissonTail
  ActualPoissonNormalizedFSourceOnly P3Period64NativeReconstructionSourceOnly
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualWeightedSpectralBudgetSourceOnly (actualW budgetOrder actual_square_budget_absorbed)
open scoped BigOperators

private theorem f041SignedPoisson_ratios
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool) {q : F041BetaKey}
    (hq : q ∈ f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU)
    (X : ℝ) (j : ℕ) {n : ℕ}
    (hn : n ∈ commonBlock (f041CommonPoissonCutoff ((2 : ℝ)^p.1) ((2 : ℝ)^p.2.1) X) j) :
    (n : ℝ) / (2 : ℝ)^j ∈ Set.Icc (1 : ℝ) 2 ∧
      (q.1.natAbs : ℝ) / Y ∈ Set.Icc (1 : ℝ) 2 ∧
      (q.2 : ℝ) / Z ∈ Set.Icc (1 : ℝ) 2 := by
  have in_ratio {v M : ℝ} (hv : 0 ≤ v) (hlo : M ≤ v) (hhi : v < 2 * M) :
      v / M ∈ Set.Icc (1 : ℝ) 2 := by
    have hM : 0 < M := by linarith
    exact ⟨(le_div_iff₀ hM).mpr (by simpa using hlo), (div_le_iff₀ hM).mpr hhi.le⟩
  have hqInfo := (mem_filter.mp hq).2
  have hnInfo := mem_Ico.mp (show n ∈ Ico (2 ^ j)
    (min (2 ^ (j + 1))
      (f041CommonPoissonCutoff ((2 : ℝ)^p.1) ((2 : ℝ)^p.2.1) X + 1)) from hn)
  have hnlo : (2 : ℝ)^j ≤ (n : ℝ) := by exact_mod_cast hnInfo.1
  have hnhi : (n : ℝ) < 2 * (2 : ℝ)^j := by
    have h := (lt_min_iff.mp hnInfo.2).1
    rw [pow_succ, mul_comm] at h
    exact_mod_cast h
  exact ⟨in_ratio (Nat.cast_nonneg _) hnlo hnhi,
    in_ratio (Nat.cast_nonneg _) hqInfo.2.2.1 hqInfo.2.2.2.1,
    in_ratio (Nat.cast_nonneg _) hqInfo.2.2.2.2.1 hqInfo.2.2.2.2.2.1⟩

private theorem f041ActualBeta_normalizedBank_hasSum
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j J₀ : ℕ) (negativeM : Bool) (M : Finset ℕ) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let A : ℝ := a.residue.natAbs
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let σ : ℝ := if negativeM then -1 else 1
    HasSum (fun l : D4 → ℤ => actualCoeff (P * D / C) σ l *
      ∑ q ∈ T, ∑ c ∈ M, if q.2.Coprime c then
        ∑ n ∈ I,
          let u : ℝ := q.1.natAbs
          let z : ℝ := q.2
          let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
          let t := spectralArgument A n u z c / spectralScale A P Y Z C
          (β q * P3Period64NativeReconstructionSourceOnly.e ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z))) *
            ((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
            spectralMode l t * P3Period64NativeReconstructionSourceOnly.e ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
            kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)
        else 0)
      (∑ q ∈ T, ∑ c ∈ M, if q.2.Coprime c then
        ∑ n ∈ I,
          let u : ℝ := q.1.natAbs
          let z : ℝ := q.2
          let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
          let t := spectralArgument A n u z c / spectralScale A P Y Z C
          β q * ((((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
            ActualNormalizedSmoothF.normalizedF (P * D / C) σ (point t (n / P) (u / Y) (z / Z))) *
            kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1))
        else 0) := by
  intro T β D C P A I σ
  simp_rw [Finset.mul_sum]
  apply hasSum_sum
  intro q hq
  apply hasSum_sum
  intro c _
  by_cases hcop : q.2.Coprime c
  · simp only [if_pos hcop, mul_sum]
    apply hasSum_sum
    intro n hn
    let u : ℝ := q.1.natAbs
    let z : ℝ := q.2
    let t := spectralArgument A n u z c / spectralScale A P Y Z C
    obtain ⟨hnRatio, huRatio, hzRatio⟩ :=
      f041SignedPoisson_ratios a k S i y H p Y Z negativeU hq X j hn
    have to_cell {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 2) : r ∈ Set.Ioo (-32 : ℝ) 32 :=
      ⟨lt_of_lt_of_le (by norm_num) hr.1, lt_of_le_of_lt hr.2 (by norm_num)⟩
    have hP := to_cell hnRatio
    have hU := to_cell huRatio
    have hZ := to_cell hzRatio
    let L : ℂ := β q * (((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ))
    let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
    let K := kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)
    have hNative := actual_global_separation_hasSum (P * D / C) σ J₀ t (n / P) (u / Y) (z / Z)
      hP hU hZ
    have hSum := HasSum.mul_right K (HasSum.mul_left L hNative)
    have hVal : L * ActualNormalizedSmoothF.normalizedF (P * D / C) σ
        (point4 t (n / P) (u / Y) (z / Z)) * K =
        β q * ((((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
          ActualNormalizedSmoothF.normalizedF (P * D / C) σ
            (point t (n / P) (u / Y) (z / Z))) * K) := by
      change _ = β q * ((((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
        ActualNormalizedSmoothF.normalizedF (P * D / C) σ
          (point4 t (n / P) (u / Y) (z / Z))) * K)
      dsimp only [L]
      ring
    rw [hVal] at hSum
    apply hSum.congr_fun
    intro l
    dsimp only [L, m, K, u, z, t]
    ring
  · simp [hcop]

/-- The coefficient of each Fourier mode is common across the original
levels. The beta phase depends only on the two beta indices, while the
frequency phase is evaluated on the same clipped interval at each level. -/
theorem f041ActualBeta_signedPoissonBlock_hasSum
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (H : ℝ)
    (p : F041W4Block) (Y Z : ℝ) (negativeU : Bool)
    (X : ℝ) (j J₀ : ℕ) (negativeM : Bool) (ha : a.residue ≠ 0) :
    let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
    let β := f041ActualBeta a k S i y p₁ t₀ H p
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^j
    let A : ℝ := a.residue.natAbs
    let I := commonBlock (f041CommonPoissonCutoff D C X) j
    let σ : ℝ := if negativeM then -1 else 1
    HasSum (fun l : D4 → ℤ => actualCoeff (P * D / C) σ l *
      ∑ q ∈ T, ∑ c ∈ smoothMajorantCarrier C, if q.2.Coprime c then
        ∑ n ∈ I,
          let u : ℝ := q.1.natAbs
          let z : ℝ := q.2
          let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
          let t := spectralArgument A n u z c / spectralScale A P Y Z C
          (β q * P3Period64NativeReconstructionSourceOnly.e ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z))) *
            ((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
            spectralMode l t * P3Period64NativeReconstructionSourceOnly.e ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
            kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)
        else 0)
      (∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM) := by
  intro T β D C P A I σ
  rw [f041ActualBeta_signedPoissonBlock_eq_normalized a k S i y p₁ t₀ H p Y Z negativeU X j negativeM ha]
  exact f041ActualBeta_normalizedBank_hasSum a k S i y p₁ t₀ H p Y Z negativeU
    X j J₀ negativeM (smoothMajorantCarrier C)

/-- On the occupied common interval, the actual Fourier coefficient cost
used with a fixed order of spectral test derivatives is subpower. -/
theorem f041_occupied_signedPoisson_fourier_cost (J₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ (a : MediumAtom) (p : F041W4Block) (j : ℕ) (negativeM : Bool),
      x₀ ≤ a.scale →
      let X := a.scale ^ (ε / (budgetOrder J₀ : ℝ))
      let D : ℝ := 2^p.1
      let C : ℝ := 2^p.2.1
      let P : ℝ := 2^j
      let σ : ℝ := if negativeM then -1 else 1
      (commonBlock (f041CommonPoissonCutoff D C X) j).Nonempty →
        (actualW (P * D / C) σ J₀)^2 ≤ a.scale ^ ε := by
  obtain ⟨x₀, hx₀, hCost⟩ := actual_square_budget_absorbed J₀ ε hε
  refine ⟨x₀, hx₀, ?_⟩
  intro a p j negativeM hx X D C P σ hOccupied
  have hX : 0 ≤ X := Real.rpow_nonneg (zero_le_one.trans (hx₀.trans hx)) _
  have hBound := (f041_occupied_commonPoissonBlock_scale p hX j hOccupied).2
  have hRho : 0 ≤ P * D / C := by dsimp [P, D, C]; positivity
  have hSign : |σ| ≤ 1 := by cases negativeM <;> norm_num [σ]
  exact hCost a.scale hx (P * D / C) hRho hBound σ hSign

end
end ImbalancedChen.Part3.M001
