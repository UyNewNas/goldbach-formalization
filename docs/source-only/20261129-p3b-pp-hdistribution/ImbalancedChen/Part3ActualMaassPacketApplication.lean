import ImbalancedChen.Part3ActualExceptionalPacketApplication

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Set Finset MeasureTheory
open scoped BigOperators ENNReal NNReal
open RegularPositiveMeasureExhaustion20261102
open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
open private regularPacket_memLp_of_sieve
  from ImbalancedChen.P3BM001ActualContinuousPacket
attribute [local instance] cuspMeasurable cuspSingleton sumSingleton
  holomorphicMeasurable holomorphicSingleton

def classicalMaassPacketEnergy {M : Type} (t : M → ℝ)
    (RM : Bool → M → ℤ → ℂ) (z : ℕ+) (s : ℤ) (V : ℝ)
    (A : ℕ) (J : Finset ℕ) (b : ℕ → ℂ) : ℝ≥0∞ :=
  ∑' v : M, if |t v| ≤ V then
    ENNReal.ofReal (1 / Real.cosh (Real.pi * t v)) *
      ‖∑ n ∈ J, b n * dephase s A z n * RM true v (s * (A : ℤ) * (n : ℤ))‖ₑ ^ (2 : ℕ)
    else 0

private theorem maass_packet_lintegral_eq
    {M : Type} [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (z : ℕ+) (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
    (s : ℤ) (V : ℝ) (A : ℕ) (J : Finset ℕ) (b : ℕ → ℂ) :
    (∫⁻ v in spectralCut (regularHeight t (holomorphicWeight z.val)) V,
      ‖∑ n ∈ J, b n * dephase s A z n *
        signedRow z RM (holomorphicRow z.val) true v (s * (A : ℤ) * (n : ℤ))‖ₑ ^ (2 : ℕ)
      ∂(Measure.sum fun u : M =>
        ENNReal.ofReal (1 / Real.cosh (Real.pi * t u)) • Measure.dirac (.inl u))) =
      classicalMaassPacketEnergy t RM z s V A J b := by
  have hHeight : Measurable (regularHeight (z := z.val) t (holomorphicWeight z.val)) :=
    (measurable_of_countable t).sumElim
      ((measurable_of_countable (fun v : HolomorphicIndex z.val =>
        (holomorphicWeight z.val v : ℝ) - 1)).sumElim measurable_snd)
  rw [← lintegral_indicator (measurableSet_spectralCut hHeight V)]
  simp only [lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    classicalMaassPacketEnergy]
  apply tsum_congr
  intro v
  by_cases hv : |t v| ≤ V <;> simp [Set.indicator, spectralCut, regularHeight, hv, signedRow, row]

/-- Original raw single-level ABL Maass comparison with divisor loss.
S05 gives finite reduced energy, so conversion from the nonnegative
spectral sum to the actual real integral cannot use a totalized infinity. -/
theorem maassPacket_of_classical
    {M : ℕ+ → Type} [∀ z, Countable (M z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    (t : ∀ z, M z → ℝ) (RM : ∀ z, Bool → M z → ℤ → ℂ)
    (K : ℝ≥0) {δ : ℝ} (hδ : 0 < δ)
    (hSieve : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L → ∀ (J : Finset ℕ) (b : ℕ → ℂ),
      (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      MemLp (fun v : Index z (M z) (HolomorphicIndex z.val) =>
        ∑ n ∈ J, b n * signedRow z (RM z) (holomorphicRow z.val) true v (s * (n : ℤ))) 2
        ((regularMeasure (t z)).restrict (spectralCut (regularHeight (t z) (holomorphicWeight z.val)) V)))
    (hABL : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V : ℝ), 1 ≤ V → ∀ (A : ℕ), 0 < A → A.Coprime z.val →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      classicalMaassPacketEnergy (t z) (RM z) z s V A J b ≤
      ENNReal.ofReal (((K : ℝ) * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7 / 32 : ℝ)) *
        classicalMaassPacketEnergy (t z) (RM z) z s V 1 J b) :
    ∃ CM : ℝ≥0, ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
    ∀ (V : ℝ), 1 ≤ V → ∀ (A : ℕ), 0 < A → A.Coprime z.val →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
    let C := spectralCut (regularHeight (z := z.val) (t z) (holomorphicWeight z.val)) V
    (∫ v in C, ‖∑ n ∈ J, b n * dephase s A z n *
        signedRow z (RM z) (holomorphicRow z.val) true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
        ∂(Measure.sum fun v : M z =>
          ENNReal.ofReal (1 / Real.cosh (Real.pi * t z v)) • Measure.dirac (.inl v))) ≤
      (CM * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
      (∫ v in C, ‖∑ n ∈ J, b n * dephase s 1 z n *
        signedRow z (RM z) (holomorphicRow z.val) true v (s * (n : ℤ))‖ ^ 2
        ∂(Measure.sum fun v : M z =>
          ENNReal.ofReal (1 / Real.cosh (Real.pi * t z v)) • Measure.dirac (.inl v))) := by
  obtain ⟨D3, hD3, h3⟩ := divisor_pow_subpower 3 hδ
  obtain ⟨D2, hD2, h2⟩ := divisor_pow_subpower 2 hδ
  refine ⟨⟨(K : ℝ)*D3*D2, by positivity⟩, ?_⟩
  intro z s hs V hV A hA hAz J b hJ
  let C := spectralCut (regularHeight (z := z.val) (t z) (holomorphicWeight z.val)) V
  let μ : Measure (Index z (M z) (HolomorphicIndex z.val)) :=
    Measure.sum fun v : M z => ENNReal.ofReal (1 / Real.cosh (Real.pi * t z v)) • Measure.dirac (.inl v)
  let F (d : ℕ) (v : Index z (M z) (HolomorphicIndex z.val)) :=
    ∑ n ∈ J, b n * dephase s d z n * signedRow z (RM z) (holomorphicRow z.val) true v (s * (d : ℤ) * (n : ℤ))
  have hμ : μ ≤ regularMeasure (t z) := by
    unfold μ regularMeasure
    exact (Measure.le_add_right (le_refl _)).trans (Measure.le_add_right (le_refl _))
  have hLp (d : ℕ) (hd : 0 < d) : MemLp (F d) 2 (μ.restrict C) :=
    (regularPacket_memLp_of_sieve z (t z) (holomorphicWeight z.val) (RM z)
      (holomorphicRow z.val) (hSieve z) s hs V hV d hd J b
      (fun n hn => (hJ n hn).1)).mono_measure (Measure.restrict_mono subset_rfl hμ)
  have hInt (d : ℕ) (hd : 0 < d) : Integrable (fun v => ‖F d v‖ ^ 2) (μ.restrict C) :=
    (hLp d hd).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hEq (d : ℕ) (hd : 0 < d) :
      (∫ v in C, ‖F d v‖ ^ 2 ∂μ) = (classicalMaassPacketEnergy (t z) (RM z) z s V d J b).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun v => sq_nonneg ‖F d v‖))
      (hInt d hd).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [maass_packet_lintegral_eq z (t z) (RM z) s V d J b]
  have hFinite : classicalMaassPacketEnergy (t z) (RM z) z s V 1 J b ≠ ∞ := by
    have h := (hInt 1 (by decide)).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at h
    simp_rw [enorm_pow, enorm_norm] at h
    rw [← maass_packet_lintegral_eq z (t z) (RM z) s V 1 J b]
    exact h.ne
  have hscale : (K : ℝ) * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2 ≤
      ((K : ℝ)*D3*D2) * ((z.val : ℝ)*A)^δ := by
    calc
      _ ≤ ((K : ℝ)*(D3*(z.val : ℝ)^δ))*(D2*(A : ℝ)^δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h3 z.val z.property) K.coe_nonneg)
          (h2 A hA) (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
  let B := ((K : ℝ)*D3*D2) * ((z.val : ℝ)*A)^δ * (A : ℝ)^(7/32:ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound := (hABL z s hs V hV A hA hAz J b hJ).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (bot_le : 0 ≤ classicalMaassPacketEnergy (t z) (RM z) z s V 1 J b))
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFinite) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at hreal
  have hh : (∫ v in C, ‖F A v‖ ^ 2 ∂μ) ≤ B * (∫ v in C, ‖F 1 v‖ ^ 2 ∂μ) := by
    rw [hEq A hA, hEq 1 (by decide)]
    exact hreal
  dsimp only
  convert hh using 1
  simp [F, C, μ, B]
  left; left; left; rfl

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
