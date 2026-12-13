import ImbalancedChen.P5ZU1011V4RoughErrorMass

/-! F086 V4: simultaneous payment of both literal Buchstab remainders.
SOURCE_ONLY: pending dependency compilation and kernel replay. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical Filter Topology LiLiuPrereqBuchstab
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

def roughErrorFactor (N : ℕ) : ℝ :=
  buchstabBandConstant 12 / (417 / 5000) *
    (buchstabRemainder ((N : ℝ)^(417/5000 : ℝ)) +
      1 / (N : ℝ)^(39/250 : ℝ))

theorem tendsto_roughErrorFactor :
    Tendsto roughErrorFactor atTop (𝓝 0) := by
  have hg : Tendsto (fun N : ℕ => (N : ℝ)^(417/5000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun N : ℕ => 1 / (N : ℝ)^(39/250 : ℝ)) atTop (𝓝 0) := by
    simpa only [pow_zero] using
      (tendsto_nat_log_pow_div_rpow 0 (show (0:ℝ)<39/250 by norm_num))
  unfold roughErrorFactor
  simpa only [Function.comp_def, add_zero, mul_zero] using
    ((tendsto_buchstabRemainder.comp hg).add hi).const_mul
      (buchstabBandConstant 12 / (417/5000))

theorem joint_product_times_cutoff_le {N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : Label} (ht : t ∈ jointSelector N E) :
    (multiplier t : ℝ) * (t.1.2 : ℝ) ≤ (N : ℝ)^(211/250 : ℝ) := by
  obtain ⟨_,_,_,_,h12,h23,_⟩ := joint_carrier_order ht
  obtain ⟨_,h3,h4,_⟩ := joint_band_and_mask ht
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have h2 : (t.1.2 : ℝ) < (N : ℝ)^(19/125 : ℝ) :=
    (show (t.1.2 : ℝ) < (t.2.1 : ℝ) by exact_mod_cast h23).trans h3
  have h1 : (t.1.1 : ℝ) < (N : ℝ)^(19/125 : ℝ) :=
    (show (t.1.1 : ℝ) < (t.1.2 : ℝ) by exact_mod_cast h12).trans h2
  calc
    _ = (t.1.1 : ℝ)*t.1.2*t.2.1*t.2.2*t.1.2 := by
      push_cast [multiplier]
      rfl
    _ ≤ (N : ℝ)^(19/125 : ℝ)*(N : ℝ)^(19/125 : ℝ)*
        (N : ℝ)^(19/125 : ℝ)*(N : ℝ)^(59/250 : ℝ)*
        (N : ℝ)^(19/125 : ℝ) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hn,← Real.rpow_add hn,← Real.rpow_add hn,← Real.rpow_add hn]
      norm_num

theorem roughRowError_le_factor {N : ℕ} (hN : 1<N)
    (hstart : primeErrorStart ≤ (N : ℝ)^(417/5000 : ℝ))
    {E : ℕ × ℕ → Prop} {t : Label} (ht : t ∈ jointSelector N E) :
    roughRowError N t ≤
      roughErrorFactor N * ((N : ℝ)/Real.log N) * (1/(multiplier t : ℝ)) := by
  let a : ℝ := 417/5000
  let B : ℝ := multiplier t
  let Y : ℝ := t.1.2
  let L : ℝ := Real.log N
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hL : 0 < L := Real.log_pos hn
  have ha : 0 < a := by norm_num [a]
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast joint_multiplier_pos ht
  obtain ⟨_,_,_,_,h12,_,_⟩ := joint_carrier_order ht
  have hy : (N : ℝ)^a ≤ Y :=
    (joint_band_and_mask ht).1.trans (by dsimp [Y]; exact_mod_cast h12.le)
  have hY : 0 < Y := (Real.rpow_pos_of_pos hn0 a).trans_le hy
  have hlogY : a*L ≤ Real.log Y := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hn0 a) hy
    rw [Real.log_rpow hn0] at hh
    simpa only [mul_comm] using hh
  have hlY : 0 < Real.log Y := (mul_pos ha hL).trans_le hlogY
  have hr0 := buchstabRemainder_nonneg (hstart.trans hy)
  have hr := antitoneOn_buchstabRemainder hstart (hstart.trans hy) hy
  have hprod : B*Y ≤ (N : ℝ)^(211/250 : ℝ) :=
    joint_product_times_cutoff_le hN ht
  have hYbound : Y ≤ (N : ℝ)^(211/250 : ℝ)/B :=
    (le_div_iff₀ hB).mpr (by simpa only [mul_comm] using hprod)
  have hC : 0 ≤ buchstabBandConstant 12 := by
    linarith [buchstabBandConstant_ge 12]
  have hfirst : buchstabRemainder Y * ((N : ℝ)/B/Real.log Y) ≤
      buchstabRemainder ((N : ℝ)^a) * ((N : ℝ)/B/(a*L)) := by
    apply mul_le_mul hr
    · exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha hL) hlogY
    · positivity
    · exact hr0.trans hr
  have hsecond : Y/Real.log Y ≤ ((N : ℝ)^(211/250 : ℝ)/B)/(a*L) :=
    (div_le_div_of_nonneg_left hY.le (mul_pos ha hL) hlogY).trans
      (div_le_div_of_nonneg_right hYbound (mul_nonneg ha.le hL.le))
  have he : (N : ℝ)^(211/250 : ℝ) =
      (N : ℝ) / (N : ℝ)^(39/250 : ℝ) := by
    calc
      _ = (N : ℝ)^(1 - 39/250 : ℝ) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_sub hn0, Real.rpow_one]
  calc
    roughRowError N t ≤ buchstabBandConstant 12 *
      (buchstabRemainder ((N : ℝ)^a) * ((N : ℝ)/B/(a*L)) +
        ((N : ℝ)^(211/250 : ℝ)/B)/(a*L)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC
    _ = _ := by
      rw [he]
      unfold roughErrorFactor
      dsimp [a,B,L]
      have hpow := (Real.rpow_pos_of_pos hn0 (39/250 : ℝ)).ne'
      field_simp [hB.ne',hL.ne',hpow]

theorem eventually_roughError_uniform (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ S : Finset Label,
      S ⊆ jointSelector N E →
      (∑ t ∈ S, roughRowError N t) ≤ ε * ((N : ℝ)/Real.log N) := by
  obtain ⟨C,hC,hmass⟩ := eventually_jointReciprocalMass_uniform
  have hg : Tendsto (fun N : ℕ => (N : ℝ)^(417/5000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hsmall := tendsto_roughErrorFactor.eventually (gt_mem_nhds (div_pos hε hC))
  filter_upwards [hmass,hsmall,hg.eventually (eventually_ge_atTop primeErrorStart),
    eventually_gt_atTop (1:ℕ)] with N hm hs hstart hN E S hS
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  have hscale : 0 ≤ (N:ℝ)/Real.log N := div_nonneg (Nat.cast_nonneg N) (Real.log_pos hn).le
  have hf : 0 ≤ roughErrorFactor N := by
    unfold roughErrorFactor
    have hr := buchstabRemainder_nonneg hstart
    have hc : 0 ≤ buchstabBandConstant 12 := by linarith [buchstabBandConstant_ge 12]
    positivity
  calc
    _ ≤ ∑ t ∈ S, roughErrorFactor N * ((N:ℝ)/Real.log N) *
        (1/(multiplier t:ℝ)) := Finset.sum_le_sum
          (fun t ht => roughRowError_le_factor hN hstart (hS ht))
    _ = roughErrorFactor N * ((N:ℝ)/Real.log N) * jointReciprocalMass N S := by
      rw [jointReciprocalMass, Finset.mul_sum]
    _ ≤ roughErrorFactor N * ((N:ℝ)/Real.log N) * C :=
      mul_le_mul_of_nonneg_left (hm E S hS) (mul_nonneg hf hscale)
    _ ≤ ε * ((N:ℝ)/Real.log N) := by
      have hh := (lt_div_iff₀ hC).mp hs
      calc
        _ = (roughErrorFactor N*C)*((N:ℝ)/Real.log N) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh.le hscale

theorem eventually_unsifted_nonunit_buchstab_paid (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ S : Finset Label,
      S ⊆ jointSelector N E →
      ((unsiftedNonunitLabels N S).card : ℝ) ≤
        (∑ t ∈ S, roughRowMain N t) + ε*((N:ℝ)/Real.log N) := by
  filter_upwards [eventually_unsifted_nonunit_buchstab_upper,
    eventually_roughError_uniform ε hε] with N hu he E S hS
  have h := hu E S hS
  rw [Finset.sum_add_distrib] at h
  linarith [he E S hS]

end
end ImbalancedChen.P5U1011JointOverlap
