import ImbalancedChen.Part3ActualHolomorphicPacketMeasure

/-! The original regular packet on the canonical H family. The accepted H
and continuous components remove the combined M+H energy premise. The
original Maass component and raw H classical applicability stay explicit. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Complex Set Finset MeasureTheory
open scoped BigOperators ENNReal NNReal MatrixGroups
open OriginalHolomorphicPeterssonSpace20261112 (Forms)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicCuspFrames20261110 (sieveCoeff)
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open RegularPositiveMeasureExhaustion20261102
open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
open private regularPacket_memLp_of_sieve
  from ImbalancedChen.P3BM001ActualContinuousPacket
attribute [local instance] cuspMeasurable cuspSingleton sumSingleton
  holomorphicMeasurable holomorphicSingleton

private theorem holomorphic_packet_subpower (Xi0 : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ CH : ℝ≥0, ∀ (N A : ℕ), 0 < N → 0 < A →
      ((Xi0 : ℝ) * (N : ℝ) ^ (δ / 4)) ^ 2 *
        (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 ≤
      (CH : ℝ) * ((N : ℝ) * A) ^ δ := by
  obtain ⟨D3, hD3, h3⟩ := divisor_pow_subpower 3
    (epsilon := δ / 2) (by positivity)
  obtain ⟨D2, hD2, h2⟩ := divisor_pow_subpower 2 (epsilon := δ) hδ
  refine ⟨⟨(Xi0 : ℝ) ^ 2 * D3 * D2, by positivity⟩, ?_⟩
  intro N A hN hA
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hNpow : (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4) *
      (N : ℝ) ^ (δ / 2) = (N : ℝ) ^ δ := by
    rw [← Real.rpow_add hNR, ← Real.rpow_add hNR]
    congr 1
    ring
  calc
    _ ≤ (((Xi0 : ℝ) * (N : ℝ) ^ (δ / 4)) ^ 2 *
        (D3 * (N : ℝ) ^ (δ / 2))) * (D2 * (A : ℝ) ^ δ) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (h3 N hN) (sq_nonneg _)
      · exact h2 A hA
      · positivity
      · positivity
    _ = ((Xi0 : ℝ) ^ 2 * D3 * D2) *
        ((N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 2)) *
        (A : ℝ) ^ δ := by ring
    _ = ((Xi0 : ℝ) ^ 2 * D3 * D2) * ((N : ℝ) * A) ^ δ := by
      rw [hNpow, Real.mul_rpow hNR.le hAR.le]
      ring

private theorem discrete_packet_integral_combine
    (N : ℕ) [NeZero N]
    {M : Type} [MeasurableSpace M]
    (t : M → ℝ) (V L : ℝ)
    (F G : Index N M (HolomorphicIndex N) → ℂ)
    (hF : Integrable (fun v => ‖F v‖ ^ 2)
      ((regularMeasure t).restrict (spectralCut (regularHeight t (holomorphicWeight N)) V)))
    (hG : Integrable (fun v => ‖G v‖ ^ 2)
      ((regularMeasure t).restrict (spectralCut (regularHeight t (holomorphicWeight N)) V)))
    (hM :
      (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V, ‖F v‖ ^ 2
        ∂(Measure.sum fun u : M =>
          ENNReal.ofReal (1 / Real.cosh (Real.pi * t u)) • Measure.dirac (.inl u))) ≤
      L * (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V, ‖G v‖ ^ 2
        ∂(Measure.sum fun u : M =>
          ENNReal.ofReal (1 / Real.cosh (Real.pi * t u)) • Measure.dirac (.inl u))))
    (hH :
      (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
        ‖F v‖ ^ 2 ∂holomorphicMeasure N) ≤
      L * (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
        ‖G v‖ ^ 2 ∂holomorphicMeasure N)) :
    (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
      ‖F v‖ ^ 2 ∂regularDiscreteMeasure t) ≤
    L * (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
      ‖G v‖ ^ 2 ∂regularDiscreteMeasure t) := by
  simp only [regularMeasure, Measure.restrict_add] at hF hG
  rw [regularDiscreteMeasure, Measure.restrict_add,
    integral_add_measure hF.left_of_add_measure.left_of_add_measure
      hF.left_of_add_measure.right_of_add_measure,
    integral_add_measure hG.left_of_add_measure.left_of_add_measure
      hG.left_of_add_measure.right_of_add_measure, mul_add]
  exact add_le_add hM hH

/-- One constant, selected before every level and packet, supplies the original
regularPacket field from its Maass component and the raw classical H data.
The H expansion coefficients retain the manuscript's level-subpower loss.
No H or combined-discrete energy estimate is a hypothesis. -/
theorem regularPacket_of_maass (Xi0 CM : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, CM ≤ C ∧
    ∀ (N : ℕ) [NeZero N]
      {ν : ℕ → Type*} [∀ j, Fintype (ν j)]
      {ι τ : ∀ j, ν j → Type*}
      [∀ j a, Fintype (ι j a)] [∀ j a, Fintype (τ j a)]
      (S : ∀ j, ν j → Submodule ℂ (Forms N (j + 1)))
      (e : ∀ j a, OrthonormalBasis (ι j a) ℂ (S j a))
      (_hOrth : ∀ j, Orthonormal ℂ
        (fun p : Σ a, ι j a => (e j p.1 p.2 : Forms N (j + 1))))
      (_hSpan : ∀ j, Submodule.span ℂ
        (Set.range (fun p : Σ a, ι j a => (e j p.1 p.2 : Forms N (j + 1)))) = ⊤)
      (f : ∀ j a, τ j a → S j a) (_hf : ∀ j a d, ‖f j a d‖ = 1)
      (ξ : ∀ j a, ι j a → τ j a → ℂ)
      (_hExpand : ∀ j a i, e j a i = ∑ d, ξ j a i d • f j a d)
      (_hCoeff : ∀ j a i d, ‖ξ j a i d‖ ≤ (Xi0 : ℝ) * (N : ℝ) ^ (δ / 4))
      (_hCardBasis : ∀ j a, Fintype.card (ι j a) ≤ N.divisors.card)
      (_hCardDilations : ∀ j a, Fintype.card (τ j a) ≤ N.divisors.card)
      (A : ℕ) (_hA : 0 < A) (_hAN : A.Coprime N)
      (lam : ∀ j a, τ j a → ℂ)
      (_hLam : ∀ j a d, ‖lam j a d‖ ≤ (A.divisors.card : ℝ))
      (_hABL : ∀ j a d (n : ℕ), 0 < n → n.Coprime A →
        sieveCoeff N (NeZero.pos N) (j + 1) (f j a d : Forms N (j + 1))
            cuspOneMatrix (A * n) =
          lam j a d * P3Period64NativeReconstructionSourceOnly.e
            (((A : ℝ) - 1) * n / N) *
            sieveCoeff N (NeZero.pos N) (j + 1) (f j a d : Forms N (j + 1))
              cuspOneMatrix n)
      (J : Finset ℕ) (b : ℕ → ℂ)
      (_hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A)
      {M : Type} [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]
      (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
      (_hSieve : ∀ (s : ℤ), s = 1 ∨ s = -1 →
        ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L →
        ∀ (J : Finset ℕ) (b : ℕ → ℂ),
        (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
        MemLp (fun v : Index N M (HolomorphicIndex N) =>
          ∑ n ∈ J, b n * signedRow ⟨N, NeZero.pos N⟩ RM (holomorphicRow N)
            true v (s * (n : ℤ))) 2
          ((regularMeasure t).restrict
            (spectralCut (regularHeight t (holomorphicWeight N)) V)))
      (V : ℝ) (_hV : 1 ≤ V) (s : ℤ) (_hs : s = 1 ∨ s = -1),
      (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
        ‖∑ n ∈ J, b n * dephase s A N n *
          signedRow ⟨N, NeZero.pos N⟩ RM (holomorphicRow N) true v
            (s * (A : ℤ) * (n : ℤ))‖ ^ 2
        ∂(Measure.sum fun u : M =>
          ENNReal.ofReal (1 / Real.cosh (Real.pi * t u)) • Measure.dirac (.inl u))) ≤
      ((CM : ℝ) * ((N : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
        (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
          ‖∑ n ∈ J, b n * dephase s 1 N n *
            signedRow ⟨N, NeZero.pos N⟩ RM (holomorphicRow N) true v
              (s * (n : ℤ))‖ ^ 2
          ∂(Measure.sum fun u : M =>
            ENNReal.ofReal (1 / Real.cosh (Real.pi * t u)) • Measure.dirac (.inl u))) →
      (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
        ‖∑ n ∈ J, b n * dephase s A N n *
          signedRow ⟨N, NeZero.pos N⟩ RM (holomorphicRow N) true v
            (s * (A : ℤ) * (n : ℤ))‖ ^ 2 ∂regularMeasure t) ≤
      ((C : ℝ) * ((N : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
        (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
          ‖∑ n ∈ J, b n * dephase s 1 N n *
            signedRow ⟨N, NeZero.pos N⟩ RM (holomorphicRow N) true v
              (s * (n : ℤ))‖ ^ 2 ∂regularMeasure t) := by
  obtain ⟨CH, hCH⟩ := holomorphic_packet_subpower Xi0 hδ
  let CD : ℝ≥0 := max CM CH
  have hCM : CM ≤ CD := le_max_left _ _
  have hCHD : CH ≤ CD := le_max_right _ _
  obtain ⟨C, hCD, hFull⟩ := regularPacket_of_discrete CD hδ.le
  refine ⟨C, hCM.trans hCD, ?_⟩
  intro N instN ν instν ι τ instι instτ S e hOrth hSpan f hf ξ hExpand
    hCoeff hCardBasis hCardDilations A hA hAN lam hLam hABL J b hJ
    M instM instMM instSM t RM hSieve V hV s hs hMaass
  let z : ℕ+ := ⟨N, NeZero.pos N⟩
  let L : ℝ := ((CD : ℝ) * ((N : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ)
  have hScale : 0 ≤ ((N : ℝ) * A) ^ δ := by positivity
  have hApow : 1 ≤ (A : ℝ) ^ (7 / 32 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast Nat.succ_le_iff.mpr hA) (by norm_num)
  have hHloss : ((Xi0 : ℝ) * (N : ℝ) ^ (δ / 4)) ^ 2 *
      (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2 ≤ L := by
    have hCHD' : (CH : ℝ) ≤ (CD : ℝ) := by exact_mod_cast hCHD
    exact (hCH N A (NeZero.pos N) hA).trans
      ((mul_le_mul_of_nonneg_right hCHD' hScale).trans
        (le_mul_of_one_le_right (mul_nonneg CD.coe_nonneg hScale) hApow))
  have hMloss : ((CM : ℝ) * ((N : ℝ) * A) ^ δ) *
      (A : ℝ) ^ (7 / 32 : ℝ) ≤ L := by
    have hCM' : (CM : ℝ) ≤ (CD : ℝ) := by exact_mod_cast hCM
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCM' hScale) (zero_le_one.trans hApow)
  apply hFull z t (holomorphicWeight N) RM (holomorphicRow N) hSieve
    s hs V hV A hA hAN J b hJ
  have hFA := regularPacket_memLp_of_sieve z t (holomorphicWeight N) RM
    (holomorphicRow N) hSieve s hs V hV A hA J b (fun n hn => (hJ n hn).1)
  have hF1 := regularPacket_memLp_of_sieve z t (holomorphicWeight N) RM
    (holomorphicRow N) hSieve s hs V hV 1 (by decide) J b (fun n hn => (hJ n hn).1)
  simp only [Nat.cast_one, mul_one] at hF1
  apply discrete_packet_integral_combine N t V L _ _
    (hFA.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (hF1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  · exact hMaass.trans (mul_le_mul_of_nonneg_right hMloss
      (integral_nonneg fun _ => sq_nonneg _))
  · have hH := holomorphic_packet_integral_le
      ((Xi0 : ℝ) * (N : ℝ) ^ (δ / 4)) (by positivity) N S e hOrth hSpan
      f hf ξ hExpand hCoeff hCardBasis hCardDilations A hA hAN lam hLam hABL
      J b hJ t RM V s hs
    have hH' := hH.trans (mul_le_mul_of_nonneg_right hHloss
      (integral_nonneg fun _ => sq_nonneg _))
    simpa only [signedRow, z, PNat.val, Nat.cast_one, mul_one] using hH'

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
