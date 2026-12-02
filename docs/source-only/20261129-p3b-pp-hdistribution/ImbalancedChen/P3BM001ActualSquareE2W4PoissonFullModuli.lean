import ImbalancedChen.P3BM001ActualSquareE2W4PoissonSeparation

/-! F041: extend the original amplitude before Fourier separation, then use
the compact support of each separated test to sum over all positive
moduli with the original coprimality gate. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier CommonSmoothCutoff OriginalSmoothPoissonTail
  ActualNormalizedSmoothF ActualPoissonNormalizedFSourceOnly
open P3Period64NativeReconstructionSourceOnly hiding e
open P3NativePeriod64SamplingSourceOnly (D4)
open scoped BigOperators FourierTransform SchwartzMap
open private f041DyadicCutoff_mem_majorant from ImbalancedChen.P3BM001ActualSquareE2W4BetaPoisson
open private f041SignedPoisson_ratios f041ActualBeta_normalizedBank_hasSum from
  ImbalancedChen.P3BM001ActualSquareE2W4PoissonSeparation

private theorem f041PosOfDyadicRatio {v M : ℝ} (hv : 0 ≤ v)
    (h : v / M ∈ Set.Icc (1 : ℝ) 2) : 0 < v ∧ 0 < M := by
  rcases div_pos_iff.mp (zero_lt_one.trans_le h.1) with hp | hn
  · exact hp
  · exact (not_lt_of_ge hv hn.1).elim

private theorem f041SpectralMode_modulus_lt {A P Y Z C c n u z : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hC : 0 < C) (hc : 0 < c)
    (hn : 0 ≤ n) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hV : n / P ∈ Set.Icc (1 : ℝ) 2)
    (hU : u / Y ∈ Set.Icc (1 : ℝ) 2)
    (hZ : z / Z ∈ Set.Icc (1 : ℝ) 2)
    (l : D4 → ℤ)
    (hMode : spectralMode l (spectralArgument A n u z c / spectralScale A P Y Z C) ≠ 0) :
    c < 32 * C := by
  obtain ⟨hnPos, _⟩ := f041PosOfDyadicRatio hn hV
  obtain ⟨huPos, hY⟩ := f041PosOfDyadicRatio hu hU
  obtain ⟨hzPos, hZpos⟩ := f041PosOfDyadicRatio hz hZ
  have ht := spectralMode_support_subset l
    (show spectralArgument A n u z c / spectralScale A P Y Z C ∈ Function.support (spectralMode l)
      from hMode)
  rw [spectral_argument_normalized hA hP hY hZpos hC hc hnPos huPos hzPos] at ht
  have hprod : (n / P) * (u / Y) ≤ 4 := by
    calc
      _ ≤ (2 : ℝ) * 2 := mul_le_mul hV.2 hU.2 (zero_le_one.trans hU.1) (by norm_num)
      _ = _ := by norm_num
  have hfrac : (n / P) * (u / Y) / (z / Z) ≤ 4 :=
    (div_le_iff₀ (zero_lt_one.trans_le hZ.1)).mpr (by linarith only [hprod, hZ.1])
  have hsqrt : Real.sqrt ((n / P) * (u / Y) / (z / Z)) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hfrac⟩
  have hmove := (lt_div_iff₀ (div_pos hc hC)).mp ht.1
  exact (div_lt_iff₀ hC).mp (show c / C < 32 by linarith only [hmove, hsqrt])

private theorem f041NormalizedPoint_eq_zero_of_not_mem_bank
    {A D C P Y Z c n u z σ : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hC : 0 < C) (hP : 0 < P) (hc : 0 < c)
    (hn : 0 ≤ n) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (hV : n / P ∈ Set.Icc (1 : ℝ) 2)
    (hU : u / Y ∈ Set.Icc (1 : ℝ) 2)
    (hZ : z / Z ∈ Set.Icc (1 : ℝ) 2)
    (hcut : scaledDyadicCutoff C c = 0) :
    normalizedF (P * D / C) σ
      (point (spectralArgument A n u z c / spectralScale A P Y Z C) (n / P) (u / Y) (z / Z)) = 0 := by
  obtain ⟨hnPos, _⟩ := f041PosOfDyadicRatio hn hV
  obtain ⟨huPos, hY⟩ := f041PosOfDyadicRatio hu hU
  obtain ⟨hzPos, hZpos⟩ := f041PosOfDyadicRatio hz hZ
  rw [← chart_eq_spectral_point hA hP hY hZpos hC hc hnPos huPos hzPos,
    normalizedF_physical hD hC hP hY hZpos hc hV hU hZ]
  change dyadicCutoff (c / C) = 0 at hcut
  simp [hcut]

/-- The actual original block, now with a full-modulus test for each
Fourier mode and each clipped frequency. The two phases are independent of
the modulus, whose normalization is exactly 1/(c sqrt z). -/
theorem f041ActualBeta_signedPoissonBlock_hasSum_fullModuli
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
    HasSum (fun l : D4 → ℤ => actualCoeff (P * D / C) σ l * ((D * Real.sqrt Z : ℝ) : ℂ) *
      ∑ q ∈ T, ∑ n ∈ I,
        let u : ℝ := q.1.natAbs
        let z : ℝ := q.2
        let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
        (β q * P3Period64NativeReconstructionSourceOnly.e ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z))) *
          P3Period64NativeReconstructionSourceOnly.e ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
          ∑' c : ℕ, if 0 < c ∧ q.2.Coprime c then
            let t := spectralArgument A n u z c / spectralScale A P Y Z C
            ((1 / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) * spectralMode l t *
              kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)
          else 0)
      (∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM) := by
  intro T β D C P A I σ
  let M := Icc 1 ⌊32 * C⌋₊
  have hD : 0 < D := by dsimp [D]; positivity
  have hC₁ : 1 ≤ C := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : 0 < A := by
    dsimp only [A]
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ha)
  have hM : smoothMajorantCarrier C ⊆ M := by
    intro c hc
    exact mem_Icc.mpr ⟨smoothMajorantCarrier_pos hC₁ hc,
      Nat.le_floor ((smoothMajorantCarrier_bounds hC₁ hc).2.trans (by linarith))⟩
  have h := f041ActualBeta_normalizedBank_hasSum a k S i y p₁ t₀ H p Y Z negativeU
    X j J₀ negativeM M
  rw [f041ActualBeta_signedPoissonBlock_eq_normalized a k S i y p₁ t₀ H p Y Z negativeU X j negativeM ha]
  let normalizedRow (q : F041BetaKey) (c : ℕ) : ℂ :=
    if q.2.Coprime c then
      ∑ n ∈ I,
        let u : ℝ := q.1.natAbs
        let z : ℝ := q.2
        let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
        let t := spectralArgument A n u z c / spectralScale A P Y Z C
        β q * ((((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
          normalizedF (P * D / C) σ (point t (n / P) (u / Y) (z / Z))) *
          kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1))
    else 0
  have hPad : (∑ q ∈ T, ∑ c ∈ smoothMajorantCarrier C, normalizedRow q c) =
      ∑ q ∈ T, ∑ c ∈ M, normalizedRow q c := by
    apply sum_congr rfl
    intro q hq
    apply sum_subset hM
    intro c hcM hcNot
    unfold normalizedRow
    by_cases hcop : q.2.Coprime c
    · simp only [if_pos hcop]
      apply sum_eq_zero
      intro n hn
      obtain ⟨hV, hU, hZ⟩ := f041SignedPoisson_ratios a k S i y H p Y Z negativeU hq X j hn
      have hc0 : 0 < (c : ℝ) := by exact_mod_cast (mem_Icc.mp hcM).1
      have hcut : scaledDyadicCutoff C c = 0 := by
        by_contra hNonzero
        exact hcNot (f041DyadicCutoff_mem_majorant hC c hNonzero)
      rw [f041NormalizedPoint_eq_zero_of_not_mem_bank hA hD hC hP hc0
        (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hV hU hZ hcut]
      simp
    · simp [hcop]
  change HasSum _ (∑ q ∈ T, ∑ c ∈ smoothMajorantCarrier C, normalizedRow q c)
  rw [hPad]
  apply h.congr_fun
  intro l
  dsimp only
  rw [mul_assoc (actualCoeff (P * D / C) σ l), Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro q hq
  let term (c n : ℕ) : ℂ :=
    let u : ℝ := q.1.natAbs
    let z : ℝ := q.2
    let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
    let t := spectralArgument A n u z c / spectralScale A P Y Z C
    (β q * P3Period64NativeReconstructionSourceOnly.e ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z))) *
      ((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
      spectralMode l t * P3Period64NativeReconstructionSourceOnly.e ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
      kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)
  have hSwap : (∑ c ∈ M, if q.2.Coprime c then ∑ n ∈ I, term c n else 0) =
      ∑ n ∈ I, ∑ c ∈ M, if q.2.Coprime c then term c n else 0 := by
    calc
      _ = ∑ c ∈ M, ∑ n ∈ I, if q.2.Coprime c then term c n else 0 := by
        apply sum_congr rfl
        intro c _
        by_cases hc : q.2.Coprime c <;> simp [hc]
      _ = _ := sum_comm
  rw [hSwap, Finset.mul_sum]
  apply sum_congr rfl
  intro n hn
  let u : ℝ := q.1.natAbs
  let z : ℝ := q.2
  let m : ℤ := if negativeM then -(n : ℤ) else (n : ℤ)
  let row (c : ℕ) : ℂ := if 0 < c ∧ q.2.Coprime c then
    let t := spectralArgument A n u z c / spectralScale A P Y Z C
    ((1 / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) * spectralMode l t *
      kloosterman c (m * inverseResidue c (q.2 : ℤ)) (a.residue * q.1)
    else 0
  have hRow : (∑' c : ℕ, row c) = ∑ c ∈ M, row c := by
    apply tsum_eq_sum
    intro c hc
    by_cases hgate : 0 < c ∧ q.2.Coprime c
    · have hmode : spectralMode l
          (spectralArgument A n u z c / spectralScale A P Y Z C) = 0 := by
        by_contra hm
        obtain ⟨hV, hU, hZ⟩ := f041SignedPoisson_ratios a k S i y H p Y Z negativeU hq X j hn
        have hBound := f041SpectralMode_modulus_lt hA hP hC
          (show 0 < (c : ℝ) by exact_mod_cast hgate.1)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          hV hU hZ l hm
        exact hc (mem_Icc.mpr ⟨hgate.1, Nat.le_floor hBound.le⟩)
      simp [row, hgate, hmode]
    · simp [row, hgate]
  change (((D * Real.sqrt Z : ℝ) : ℂ) *
    ((β q * P3Period64NativeReconstructionSourceOnly.e
      ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z))) *
      P3Period64NativeReconstructionSourceOnly.e ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
      ∑' c : ℕ, row c)) = _
  rw [hRow, mul_sum, mul_sum]
  apply sum_congr rfl
  intro c hc
  have hc0 : 0 < c := (mem_Icc.mp hc).1
  by_cases hcop : q.2.Coprime c
  · have hgate : 0 < c ∧ q.2.Coprime c := ⟨hc0, hcop⟩
    simp only [row, term, if_pos hgate, if_pos hcop]
    have hScalar : ((D * Real.sqrt Z : ℝ) : ℂ) *
        ((1 / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) =
        ((D * Real.sqrt Z / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      simp only [div_eq_mul_inv, one_mul]
    rw [← hScalar]
    dsimp only [u, z, m]
    ring
  · simp [row, hcop]

end
end ImbalancedChen.Part3.M001
