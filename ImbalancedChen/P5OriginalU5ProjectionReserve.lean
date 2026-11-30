import ImbalancedChen.CurrentChenP5OriginalU5CausalFinite
import ImbalancedChen.NormalizedSmallRosserError

/-! The original U5 density projection holds for every sufficiently small
attachment parameter, with the eventual threshold uniform over the whole
triangle and all retention policies. -/

namespace ImbalancedChen.P5OriginalU5CausalFinite

noncomputable section

open Filter Topology
open scoped BigOperators

/-- A common precision ceiling for the actual U5 projection reserve. -/
theorem projection_for_every_small_beta {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, 0 < β → β < 1/8 → β < b →
      ∀ᶠ N : ℕ in atTop, Even N → ∀ P : (ℕ × ℕ) → List ℕ → Bool,
        fullProjectedMainSum N P - projectionReserve N η ≤ mainSum N β P := by
  have hnu : 0 < attachmentNu := by norm_num [attachmentNu]
  obtain ⟨B, _, hEuler⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  obtain ⟨C, K, hC, hK, hSieve⟩ := exists_actualLowerSmallRoughRho_density_error
  obtain ⟨Kr, hKr, hRough⟩ := exists_fixedEvenRoughAbsoluteDensity_le_powerParameters
  have hdecay : Tendsto (fun t : ℝ => (B*C*attachmentR) * (t^4 * Real.exp (-t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (B*C*attachmentR)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.1 hdecay).2 (η*attachmentNu) (mul_pos hη hnu))
  let U := max T 1
  have hU : 0 < U := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨1/U, one_div_pos.mpr hU, ?_⟩
  intro β hβ hβ8 hβb
  have hbr : β^2 ≤ attachmentR := by
    have hs := mul_self_le_mul_self hβ.le hβ8.le
    calc
      _ ≤ (1/8:ℝ)*(1/8) := by simpa only [pow_two] using hs
      _ ≤ _ := by norm_num [attachmentR,attachmentNu]
  have hfloor : (B/β^2) * (C*Real.exp (-(1/β))) * (attachmentR/β^2) < η*attachmentNu := by
    have hu : U < 1/β := by
      simpa only [one_div_one_div] using one_div_lt_one_div_of_lt hβ hβb
    calc
      _ = (B * C * attachmentR) * ((1 / β) ^ 4 * Real.exp (-(1 / β))) := by
        field_simp [hβ.ne']
      _ < _ := hT _ ((le_max_left T 1).trans hu.le)
  have hlim := tendsto_normalizedSmallRosserDensityError_mul_roughMassEnvelope B C K Kr attachmentR β hβ
  have htail := (tendsto_order.1 hlim).2 (η*attachmentNu) hfloor
  obtain ⟨Ds, hDs⟩ := eventually_atTop.mp (htail.and (eventually_four_le_smallRosserPower β hβ))
  obtain ⟨Df, _, hDf⟩ := hSieve β hβ hβ8
  have hpow : Tendsto (fun N : ℕ => (N : ℝ)^attachmentNu) atTop atTop :=
    (tendsto_rpow_atTop hnu).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (eventually_ge_atTop (max Ds Df)), eventually_ge_atTop (2 : ℕ)]
    with N hlarge hN
  intro hev P
  let D := (N : ℝ)^attachmentNu
  let cap := Nat.ceil (cutoff N)
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp := zero_lt_one.trans hNr
  have hD1 : 1 < D := Real.one_lt_rpow hNr hnu
  have hDp := zero_lt_one.trans hD1
  have hlog := Real.log_pos hD1
  have hscale := hDs D ((le_max_left _ _).trans hlarge)
  have hraw := hDf D ((le_max_right _ _).trans hlarge) N cap hev
  have hw : D ^ (β^2) = smallCutoff N β := (Real.rpow_mul hNp.le _ _).symm
  have hz : D ^ attachmentR = cutoff N := by
    dsimp only [D]
    rw [← Real.rpow_mul hNp.le, attachmentNu_mul_attachmentR]
  have hL : D ^ β = smallLevel N β := (Real.rpow_mul hNp.le _ _).symm
  have hgate := attachment_gates hN hβ hβ8
  have hcap : D^(β^2) ≤ (cap : ℝ) := by
    rw [hw]
    exact hgate.2.2.trans (Nat.le_ceil _)
  have hV := actualSmallEulerProduct_pos N cap (D^(β^2)) hev
  have hVmax := hEuler N cap (by omega) hev (D^(β^2)) hscale.2 hcap
  rw [Real.log_rpow hDp] at hVmax
  let E := actualSmallRosserDensityError C K D β
  let A := (attachmentR/β^2)*(1+Kr/(β^2*Real.log D))
  have hE : 0 ≤ E := by dsimp [E,actualSmallRosserDensityError]; positivity
  have hA : 0 ≤ A := by
    have hr : 0 < attachmentR := by norm_num [attachmentR,attachmentNu]
    have hr' : 0 < Kr := by linarith only [hKr]
    dsimp [A]; positivity
  have hscalar : (actualSmallEulerProduct N cap (D^(β^2))*E)*A ≤
      η*singularSeries N/Real.log (N : ℝ) := by
    calc
      _ ≤ (B*singularSeries N/(β^2*Real.log D))*E*A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVmax hE) hA
      _ = (singularSeries N/Real.log D) *
        ((B / β ^ 2) * E * (attachmentR / β ^ 2) * (1 + Kr / (β ^ 2 * Real.log D))) := by
        dsimp [A]
        field_simp [hβ.ne', hlog.ne']
      _ ≤ (singularSeries N/Real.log D)*(η*attachmentNu) :=
        mul_le_mul_of_nonneg_left hscale.1.le (div_nonneg (singularSeries_pos N).le hlog.le)
      _ = _ := by
        dsimp [D]
        rw [Real.log_rpow hNp]
        field_simp [hnu.ne']
  rw [fullProjectedMainSum, projectionReserve, mainSum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  let f := P t
  have hm := hRough f N cap hev D β attachmentR hD1 hβ hbr
    (show 2 ≤ D^(β^2) by linarith only [hscale.2])
  have herr := (hraw f (D^attachmentR)).2.trans
    ((mul_le_mul_of_nonneg_left hm (mul_nonneg hV.le hE)).trans hscalar)
  have hbase := fixedEvenRoughDensity_presieveProjection f N cap (smallCutoff N β) (cutoff N) hgate.2.2
  simp only [hw,hz,hL] at herr
  change fullDensity N f ≤ _ at hbase
  change _ - density N β f ≤ _ at herr
  have hrow : fullDensity N f - η * singularSeries N / Real.log (N : ℝ) ≤ density N β f := by
    linarith only [hbase,herr]
  have hscaled := mul_le_mul_of_nonneg_left hrow
    (div_nonneg (Nat.cast_nonneg (chenPrimePrefix N).card) (Nat.cast_nonneg (Nat.totient (t.1*t.2))))
  simpa only [rowMain,f,mul_sub] using hscaled

end

end ImbalancedChen.P5OriginalU5CausalFinite
