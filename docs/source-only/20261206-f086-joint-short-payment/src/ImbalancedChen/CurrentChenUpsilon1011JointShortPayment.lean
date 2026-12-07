import ImbalancedChen.CurrentChenUpsilon1011JointSignedAPPushforwardCore
import ImbalancedChen.P2EnhancedSingletonSignedShort
import ImbalancedChen.Part3PrimeAPDistribution
import ImbalancedChen.P5zElevenErrorTransport

namespace ImbalancedChen.P5U1011JointSignedAP

noncomputable section
open Classical Filter
open scoped BigOperators
open Finset P5U10OriginalMean P5U1011JointOverlap
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

/-- Bounded multiplicity for the literal overlapping joint carrier, not
the lowered-cutoff near-cap native sigma. Reuse the existing large-prime
divisor bound at q itself. -/
theorem abs_fibreCoefficient_le_2401 {N q : ℕ}
    (E : ℕ × ℕ → Prop) (L : Label → ℝ)
    (hN : 1 < N) (hq : q ∈ modulusSupport N E L)
    (hcap : (q : ℝ) ≤ (N : ℝ) ^ (153 / 256 : ℝ)) :
    |fibreCoefficient N E L q| ≤ 2401 := by
  let T := q.primeFactors.filter (fun p : ℕ => (q : ℝ) ^ (2 / 15 : ℝ) ≤ p)
  have hd₁ (x : Mark) : x.1.1.1 ∣ physicalModulus x := by
    unfold physicalModulus multiplier
    exact (((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans
      (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hd₂ (x : Mark) : x.1.1.2 ∣ physicalModulus x := by
    unfold physicalModulus multiplier
    exact (((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans
      (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hd₃ (x : Mark) : x.1.2.1 ∣ physicalModulus x := by
    unfold physicalModulus multiplier
    exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hd₄ (x : Mark) : x.1.2.2 ∣ physicalModulus x := by
    unfold physicalModulus multiplier
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hqpos : 0 < q := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact marked_modulus_pos hx
  have hq1 : 1 < q := by
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq
    have ht := (Finset.mem_sigma.mp hx).1
    have hp := (mem_chenAdditivePrimeCarrier.mp (joint_carrier_order ht).1).2.1
    have hdiv : x.1.1.1 ∣ q := by rw [← hxq]; exact hd₁ x
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hqpos hdiv)
  have hqfloor : (q : ℝ) ^ (2 / 15 : ℝ) ≤ (N : ℝ) ^ (417 / 5000 : ℝ) := by
    calc
      _ ≤ ((N : ℝ) ^ (153 / 256 : ℝ)) ^ (2 / 15 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg q) hcap (by norm_num)
      _ = (N : ℝ) ^ ((153 / 256 : ℝ) * (2 / 15 : ℝ)) :=
        (Real.rpow_mul (Nat.cast_nonneg N) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.le_of_lt hN) (by norm_num)
  have hT : T.card ≤ 7 := by
    have hh := P2EnhancedSingletonSignedAP.largePrimeDivisors_card_le
      (N := q) (m := q) (eta := (2 / 15 : ℝ)) hq1 hqpos le_rfl (by norm_num)
    have hfloor : ⌊1 / (2 / 15 : ℝ)⌋₊ = 7 := by norm_num
    simpa only [T, hfloor] using hh
  have hmem (x : Mark) (hx : x ∈ modulusFibre N E L q) :
      x.1 ∈ (T ×ˢ T) ×ˢ (T ×ˢ T) := by
    obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hx
    have ht := (Finset.mem_sigma.mp hm).1
    obtain ⟨h₁,h₂,h₃,h₄,h₁₂,h₂₃,h₃₄⟩ := joint_carrier_order ht
    have hf := (joint_band_and_mask ht).1
    have hf₂ : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (x.1.1.2 : ℝ) :=
      hf.trans (by exact_mod_cast h₁₂.le)
    have hf₃ : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (x.1.2.1 : ℝ) :=
      hf₂.trans (by exact_mod_cast h₂₃.le)
    have hf₄ : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (x.1.2.2 : ℝ) :=
      hf₃.trans (by exact_mod_cast h₃₄.le)
    have hp (p : ℕ) (hpc : p ∈ chenAdditivePrimeCarrier N)
        (hd : p ∣ physicalModulus x)
        (hf' : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (p : ℝ)) : p ∈ T := by
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨(mem_chenAdditivePrimeCarrier.mp hpc).2.1, heq ▸ hd, hqpos.ne'⟩,
        hqfloor.trans hf'⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hp _ h₁ (hd₁ x) hf, hp _ h₂ (hd₂ x) hf₂⟩,
       Finset.mem_product.mpr ⟨hp _ h₃ (hd₃ x) hf₃, hp _ h₄ (hd₄ x) hf₄⟩⟩
  have hc := Finset.card_le_card_of_injOn
    (s := modulusFibre N E L q) (t := (T ×ˢ T) ×ˢ (T ×ˢ T))
    (fun x : Mark => x.1) (fun x hx => hmem x hx) (by
      intro x hx y hy hxy
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hpos := joint_multiplier_pos (Finset.mem_sigma.mp hy'.1).1
      have hmul : multiplier x.1 * x.2 = multiplier y.1 * y.2 :=
        hx'.2.trans hy'.2.symm
      have hd : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hpos (by
        simpa only [hxy] using hmul)
      exact Sigma.ext hxy (heq_of_eq hd))
  simp only [Finset.card_product] at hc
  have hc' : (modulusFibre N E L q).card ≤ 2401 :=
    hc.trans (Nat.mul_le_mul (Nat.mul_le_mul hT hT) (Nat.mul_le_mul hT hT))
  exact (abs_fibreCoefficient_le_card N E L q).trans (by exact_mod_cast hc')


/-- Ordinary BV pays only the literal short side. The signed long side
of the same joint physical coefficient is retained without replacement. -/
theorem exists_eventually_joint_shortAP_paid :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ N : ℕ in atTop, ∀ (E : ℕ × ℕ → Prop) (L : Label → ℝ),
        |∑ q ∈ (modulusSupport N E L).filter (fun q => q ≤ panModulusCutoff N B),
          fibreCoefficient N E L q *
            chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q| ≤
            epsilon * singularNormalization N ∧
        jointSignedAPError N E L (trueLogarithmicIntegral N) ≤
          (∑ q ∈ (modulusSupport N E L).filter (fun q => panModulusCutoff N B < q),
            fibreCoefficient N E L q *
              chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q) +
          epsilon * singularNormalization N := by
  obtain ⟨B,hB,C,_hC,hBV⟩ := part3_sum_abs_primeAPError_log_saving 3 (by norm_num)
  refine ⟨B,hB,?_⟩
  intro epsilon hepsilon
  filter_upwards [hBV, p5z_eventually_logCube_le_singularNormalization
    (2401 * C) epsilon hepsilon, eventually_ge_atTop (3 : ℕ)] with N hBV hnorm hN3
  intro E L
  let S := (modulusSupport N E L).filter (fun q => q ≤ panModulusCutoff N B)
  let f := fun q => fibreCoefficient N E L q *
    chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q
  have hN : 1 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le hNr).mpr
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hN3))
  have hden : 1 ≤ Real.log (N : ℝ) ^ B := Real.one_le_rpow hlog hB
  have hcut : (panModulusCutoff N B : ℝ) ≤ (N : ℝ) ^ (153 / 256 : ℝ) := by
    unfold panModulusCutoff
    calc
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) / Real.log (N : ℝ) ^ B :=
        Nat.floor_le (div_nonneg (Real.rpow_nonneg hNr.le _) (zero_le_one.trans hden))
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := div_le_self (Real.rpow_nonneg hNr.le _) hden
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast Nat.le_of_lt hN) (by norm_num)
  have hS : S ⊆ Finset.Icc 1 (panModulusCutoff N B) := by
    intro q hq
    obtain ⟨hm,hsmall⟩ := Finset.mem_filter.mp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨marked_modulus_pos hx,hsmall⟩
  have hpool := hBV (panModulusCutoff N B) le_rfl S hS N le_rfl (fun _ => N)
    (fun q hq => modulusSupport_primitive (Finset.mem_filter.mp hq).1)
  have hpool' : (∑ q ∈ S, |chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q|) ≤
      C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := by
    simpa only [part3PrimeAPError_target_eq_chenQuotientPrimeAPError,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hpool
  have hshort : |∑ q ∈ S, f q| ≤ epsilon * singularNormalization N := by
    calc
      _ ≤ ∑ q ∈ S, |f q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ S, (2401 : ℝ) * |chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q| := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hm,hsmall⟩ := Finset.mem_filter.mp hq
        have hqcap : (q : ℝ) ≤ (N : ℝ) ^ (153 / 256 : ℝ) :=
          (Nat.cast_le.mpr hsmall).trans hcut
        dsimp only [f]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (abs_fibreCoefficient_le_2401 E L hN hm hqcap) (abs_nonneg _)
      _ = 2401 * ∑ q ∈ S, |chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q| :=
        (Finset.mul_sum ..).symm
      _ ≤ 2401 * (C * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hpool' (by norm_num)
      _ = (2401 * C) * (N : ℝ) / Real.log (N : ℝ) ^ (3 : ℕ) := by ring
      _ ≤ epsilon * singularNormalization N := hnorm
  refine ⟨hshort,?_⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := modulusSupport N E L) (p := fun q => q ≤ panModulusCutoff N B) f
  simp only [not_le] at hsplit
  rw [jointSignedAPError_eq_modulus_sum]
  change _ ≤ (∑ q ∈ (modulusSupport N E L).filter
    (fun q => panModulusCutoff N B < q), f q) + _
  change (∑ q ∈ S, f q) + _ = _ at hsplit
  linarith only [hsplit,(abs_le.mp hshort).2]


end
end ImbalancedChen.P5U1011JointSignedAP
