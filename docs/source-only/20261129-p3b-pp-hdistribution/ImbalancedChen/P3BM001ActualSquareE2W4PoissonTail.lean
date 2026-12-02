import ImbalancedChen.P3BM001ActualSquareE2W4BetaPoisson
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoisson

/-! F041, the common signed Poisson cutoff in the actual W4 kernel.
Here `D` is the smoothing length in `b`, `C` the length in `c`, and
`X` the positive power allowance. The first omitted integer certifies
decay on every actual `c` in the smooth support, including cutoff zero.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset CommonSmoothCutoff OriginalSmoothPoissonTail
open scoped BigOperators FourierTransform SchwartzMap
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry (poissonNonzeroDecay
  poissonNonzeroDecay_summable_tsum_le)

/-- The cutoff depends on the two physical block lengths, not on the
integer modulus or on the beta level, label, or sign. -/
def f041CommonPoissonCutoff (D C X : ℝ) : ℕ := ⌊(C / D) * X⌋₊

def f041RetainedPoissonFrequency (J : ℕ) : Finset ℤ :=
  Icc (-(J : ℤ)) (J : ℤ)

theorem f041_mem_retainedPoissonFrequency (m : ℤ) (J : ℕ) :
    m ∈ f041RetainedPoissonFrequency J ↔ m.natAbs ≤ J := by
  rw [f041RetainedPoissonFrequency, mem_Icc, ← abs_le, ← Int.natCast_natAbs]
  exact_mod_cast (Iff.rfl : m.natAbs ≤ J ↔ m.natAbs ≤ J)

private def f041FrequencyTail (D : ℝ) (c : ℕ) (a y z : ℤ) (J : ℕ) (m : ℤ) : ℂ :=
  if m.natAbs ≤ J then 0 else frequency D c a y z m

private theorem f041_frequency_sum_eq_retained_add_tail {D : ℝ} (hD : 0 < D)
    (c : ℕ) [NeZero c] (a y z : ℤ) (hz : IsUnit (z : ZMod c)) (J : ℕ) :
    (∑' m : ℤ, frequency D c a y z m) =
      (∑ m ∈ f041RetainedPoissonFrequency J, frequency D c a y z m) +
        ∑' m : ℤ, f041FrequencyTail D c a y z J m := by
  let f : ℤ → ℂ := frequency D c a y z
  let g (m : ℤ) := if m ∈ f041RetainedPoissonFrequency J then f m else 0
  have hg : Summable g := summable_of_ne_finset_zero
    (s := f041RetainedPoissonFrequency J) (fun m hm ↦ by simp only [g, if_neg hm])
  have hnorm := Physical.completed_summable_norm (c := c) hD a y z hz
  have ht : Summable (f041FrequencyTail D c a y z J) := by
    apply Summable.of_norm
    apply hnorm.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro m
    by_cases hm : m.natAbs ≤ J <;> simp [f041FrequencyTail, hm]
  have hsplit : f = fun m ↦ g m + f041FrequencyTail D c a y z J m := by
    funext m
    by_cases hm : m.natAbs ≤ J <;>
      simp [g, f, f041FrequencyTail, f041_mem_retainedPoissonFrequency, hm]
  calc
    _ = ∑' m : ℤ, (g m + f041FrequencyTail D c a y z J m) := congrArg tsum hsplit
    _ = (∑' m : ℤ, g m) + ∑' m : ℤ, f041FrequencyTail D c a y z J m := hg.tsum_add ht
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s := f041RetainedPoissonFrequency J)
        (fun m hm ↦ by simp only [g, if_neg hm])]
      apply sum_congr rfl
      intro m hm
      simp only [g, f, if_pos hm]

/-- Original Poisson summands on the common signed finite interval. -/
def f041BetaKernelCommonPoisson (a : MediumAtom) (p : F041W4Block)
    (z : F041BetaKey) (X : ℝ) : ℂ :=
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  ∑ c ∈ smoothMajorantCarrier C, if z.2.Coprime c then
    (scaledDyadicCutoff C c : ℂ) *
      ∑ m ∈ f041RetainedPoissonFrequency (f041CommonPoissonCutoff D C X),
        frequency D c a.residue z.1 (z.2 : ℤ) m
  else 0

/-- The exact omitted frequencies, with the same original modulus gate. -/
def f041BetaKernelPoissonTail (a : MediumAtom) (p : F041W4Block)
    (z : F041BetaKey) (X : ℝ) : ℂ :=
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  ∑ c ∈ smoothMajorantCarrier C, if z.2.Coprime c then
    (scaledDyadicCutoff C c : ℂ) *
      ∑' m : ℤ, f041FrequencyTail D c a.residue z.1 (z.2 : ℤ)
        (f041CommonPoissonCutoff D C X) m
  else 0

theorem f041BetaKernel_eq_commonPoisson_add_tail
    (a : MediumAtom) (p : F041W4Block) (z : F041BetaKey) (X : ℝ) :
    f041BetaKernel a dyadicCutoff p z =
      f041BetaKernelCommonPoisson a p z X + f041BetaKernelPoissonTail a p z X := by
  rw [f041BetaKernel_eq_poisson]
  unfold f041BetaKernelCommonPoisson f041BetaKernelPoissonTail
  dsimp only
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  by_cases hz : z.2.Coprime c
  · have hcpos := smoothMajorantCarrier_pos
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hc
    let : NeZero c := ⟨hcpos.ne'⟩
    have hzunit : IsUnit ((z.2 : ℤ) : ZMod c) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime z.2 c).mpr hz
    simp only [if_pos hz]
    rw [f041_frequency_sum_eq_retained_add_tail (by positivity) c a.residue z.1
      (z.2 : ℤ) hzunit (f041CommonPoissonCutoff ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2.1) X),
      mul_add]
  · simp only [if_neg hz, add_zero]

/-- The unchanged signed beta on the nonzero-determinant carrier sees
the same finite frequency interval on every level. -/
theorem f041W4SmoothBlock_eq_diagonal_add_commonPoisson_add_tail
    (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t : ZMod (f041FourierPeriod a)) (H : ℝ) (p : F041W4Block) (X : ℝ) :
    (f041W4SmoothBlock a k S i y p₁ t H dyadicCutoff p : ℂ) =
      (∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 = 0),
        f041ActualBeta a k S i y p₁ t H p z * f041BetaKernel a dyadicCutoff p z) +
      ((∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 ≠ 0),
        f041ActualBeta a k S i y p₁ t H p z * f041BetaKernelCommonPoisson a p z X) +
      (∑ z ∈ (f041BetaImage a k S i y H p).filter (fun z => z.1 ≠ 0),
        f041ActualBeta a k S i y p₁ t H p z * f041BetaKernelPoissonTail a p z X)) := by
  rw [f041W4SmoothBlock_eq_diagonal_add_offDiagonal]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  rw [f041BetaKernel_eq_commonPoisson_add_tail a p z X, mul_add]

private theorem f041_omitted_poisson_scale {D C X : ℝ} (hD : 0 < D)
    (hX : 0 ≤ X) (c : ℕ) (hc : 0 < c) (hcmax : (c : ℝ) ≤ 5 * C / 2)
    (m : ℤ) (hm : ¬ m.natAbs ≤ f041CommonPoissonCutoff D C X) :
    (2 / 5 : ℝ) * X ≤ |(D / (c : ℝ)) * (m : ℝ)| := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hratio : (2 / 5 : ℝ) ≤ C / (c : ℝ) :=
    (le_div_iff₀ hcR).mpr (by linarith only [hcmax])
  have hi : (f041CommonPoissonCutoff D C X : ℤ) + 1 ≤ |m| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_of_not_ge hm))
  have hmR : (f041CommonPoissonCutoff D C X : ℝ) + 1 ≤ |(m : ℝ)| := by
    exact_mod_cast hi
  have hfloor : (C / D) * X < (f041CommonPoissonCutoff D C X : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have ht : 0 < D / (c : ℝ) := div_pos hD hcR
  calc
    _ ≤ (C / (c : ℝ)) * X := mul_le_mul_of_nonneg_right hratio hX
    _ = (D / (c : ℝ)) * ((C / D) * X) := by field_simp [hD.ne', hcR.ne']
    _ ≤ (D / (c : ℝ)) * |(m : ℝ)| :=
      mul_le_mul_of_nonneg_left (hfloor.le.trans hmR) ht.le
    _ = _ := by rw [abs_mul, abs_of_pos ht]

/-- Rapid tail on the actual Kloosterman row. The trivial complete
Kloosterman bound suffices beyond the common window. -/
private theorem f041_frequency_tail_norm_le (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ D C X : ℝ, 0 < D → 0 ≤ X → ∀ c : ℕ, 0 < c →
      (c : ℝ) ≤ 5 * C / 2 → ∀ a y z : ℤ,
      ‖∑' m : ℤ, f041FrequencyTail D c a y z (f041CommonPoissonCutoff D C X) m‖ ≤
        K * (c : ℝ) / (1 + (2 / 5 : ℝ) * X) ^ k := by
  obtain ⟨K, hK, hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * K, by positivity, fun D C X hD hX c hc hcmax a y z ↦ ?_⟩
  let t : ℝ := D / (c : ℝ)
  let J := f041CommonPoissonCutoff D C X
  let A := 1 + (2 / 5 : ℝ) * X
  have ht : 0 < t := div_pos hD (by exact_mod_cast hc)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨hs, hmass⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (m : ℤ) : ‖f041FrequencyTail D c a y z J m‖ ≤
      (K * (c : ℝ) / A ^ k) * poissonNonzeroDecay t m := by
    by_cases hm : m.natAbs ≤ J
    · simp only [f041FrequencyTail, if_pos hm, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hm0 : m ≠ 0 := by intro he; subst m; simp at hm
      have hscale := f041_omitted_poisson_scale hD hX c hc hcmax m hm
      let S := 1 + |t * (m : ℝ)|
      have hS : 0 < S := by dsimp [S]; positivity
      have hpower : A ^ k ≤ S ^ k :=
        pow_le_pow_left₀ hA.le (add_le_add_right hscale 1) k
      simp only [f041FrequencyTail, if_neg hm, frequency, norm_mul, norm_smul,
        Real.norm_eq_abs, show D / (c : ℝ) = t from rfl, abs_of_pos ht,
        poissonNonzeroDecay, if_neg hm0]
      calc
        _ ≤ (t * (K / S ^ (k + 2))) * (c : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hdecay _) ht.le)
            (kloosterman_norm_le _ _ _) (norm_nonneg _) (by positivity)
        _ = (K * (c : ℝ) / S ^ k) * (t / S ^ 2) := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (pow_pos hA k) hpower) (by positivity)
  have hn : Summable (fun m : ℤ ↦ ‖f041FrequencyTail D c a y z J m‖) :=
    (hs.mul_left (K * (c : ℝ) / A ^ k)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  calc
    _ ≤ ∑' m : ℤ, ‖f041FrequencyTail D c a y z J m‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' m : ℤ, (K * (c : ℝ) / A ^ k) * poissonNonzeroDecay t m :=
      hn.tsum_le_tsum hpoint (hs.mul_left _)
    _ = (K * (c : ℝ) / A ^ k) * ∑' m : ℤ, poissonNonzeroDecay t m := tsum_mul_left
    _ ≤ (K * (c : ℝ) / A ^ k) * 2 := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

/-- Uniform tail on the actual modulus bank, preserving its mask and
positive smooth coefficient in the complex sum being bounded. -/
theorem f041BetaKernelPoissonTail_norm_le (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : MediumAtom) (p : F041W4Block) (z : F041BetaKey)
      (X : ℝ), 0 ≤ X →
      ‖f041BetaKernelPoissonTail a p z X‖ ≤
        K * (∑ c ∈ smoothMajorantCarrier ((2 : ℝ) ^ p.2.1), (c : ℝ)) /
          (1 + (2 / 5 : ℝ) * X) ^ k := by
  obtain ⟨K, hK, htail⟩ := f041_frequency_tail_norm_le k
  refine ⟨K, hK, fun a p z X hX ↦ ?_⟩
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  let A := 1 + (2 / 5 : ℝ) * X
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hA : 0 < A := by dsimp [A]; positivity
  unfold f041BetaKernelPoissonTail
  dsimp only
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ smoothMajorantCarrier C, (K * (c : ℝ) / A ^ k) := by
      apply sum_le_sum
      intro c hc
      by_cases hz : z.2.Coprime c
      · have hcFloor : c ≤ ⌊5 * C / 2⌋₊ := (mem_Icc.mp hc).2
        have hcmax : (c : ℝ) ≤ 5 * C / 2 :=
          (show (c : ℝ) ≤ (⌊5 * C / 2⌋₊ : ℝ) by exact_mod_cast hcFloor).trans
            (Nat.floor_le (by positivity))
        have hrow := htail D C X hD hX c (smoothMajorantCarrier_pos hC hc) hcmax
          a.residue z.1 (z.2 : ℤ)
        simp only [if_pos hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        change |scaledDyadicCutoff C c| *
          ‖∑' m : ℤ, f041FrequencyTail D c a.residue z.1 (z.2 : ℤ)
            (f041CommonPoissonCutoff D C X) m‖ ≤ _
        rw [abs_of_nonneg (scaledDyadicCutoff_nonneg C c)]
        calc
          _ ≤ 1 * ‖∑' m : ℤ, f041FrequencyTail D c a.residue z.1 (z.2 : ℤ)
            (f041CommonPoissonCutoff D C X) m‖ :=
            mul_le_mul_of_nonneg_right (scaledDyadicCutoff_le_one C c) (norm_nonneg _)
          _ ≤ _ := by simpa only [one_mul] using hrow
      · rw [if_neg hz, norm_zero]
        positivity
    _ = _ := by rw [← sum_div, ← mul_sum]

end
end ImbalancedChen.Part3.M001
