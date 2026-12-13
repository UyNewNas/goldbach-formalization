import ImbalancedChen.P5ZU1011V4UnsiftedNonunit
import MathlibNt.SieveTheory.LiLiuPrereqBuchstabBands

/-! F086 V4: actual unsifted four-prefix rough-count upper with the
pinned finite-band error. No prime-complement distribution is asserted.
SOURCE_ONLY: compile queue rejected the task. -/
namespace ImbalancedChen.P5U1011JointOverlap
open Classical Filter Topology LiLiuPrereqBuchstab
open scoped BigOperators
open ImbalancedChen.P5U10OriginalMean
noncomputable section

theorem unsiftedNonunitFibre_le_roughCount {N b : ℕ} (hb : 0 < b) (z : ℝ) :
    ((unsiftedNonunitFibre N b z).card : ℝ) ≤
      (roughCount ((N : ℝ) / (b : ℝ)) z : ℝ) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hsub : unsiftedNonunitFibre N b z ⊆ roughNumbers ((N : ℝ) / (b : ℝ)) z := by
    intro q hq
    obtain ⟨_,hq1,hprod,hr⟩ := Finset.mem_filter.mp hq
    have hprodR : (b : ℝ) * (q : ℝ) < N := by exact_mod_cast hprod
    exact mem_roughNumbers.mpr ⟨by omega,
      ((lt_div_iff₀ hbR).mpr (by simpa only [mul_comm] using hprodR)).le,hr⟩
  change _ ≤ ((roughNumbers ((N : ℝ) / (b : ℝ)) z).card : ℝ)
  exact_mod_cast Finset.card_le_card hsub

theorem joint_rough_band_twelve {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {t : Label} (ht : t ∈ jointSelector N E) :
    (t.1.2 : ℝ) ≤ (N : ℝ) / (multiplier t : ℝ) ∧
      (N : ℝ) / (multiplier t : ℝ) ≤ (t.1.2 : ℝ)^12 := by
  obtain ⟨_,_,_,_,h12,h23,_⟩ := joint_carrier_order ht
  obtain ⟨hmin,h3,h4,_⟩ := joint_band_and_mask ht
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hb := joint_multiplier_pos ht
  have hbR : (0 : ℝ) < multiplier t := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ multiplier t := by exact_mod_cast (show 1 ≤ multiplier t by omega)
  have h2 : (t.1.2 : ℝ) < (N : ℝ)^(19/125 : ℝ) :=
    (show (t.1.2 : ℝ) < (t.2.1 : ℝ) by exact_mod_cast h23).trans h3
  have h1 : (t.1.1 : ℝ) < (N : ℝ)^(19/125 : ℝ) :=
    (show (t.1.1 : ℝ) < (t.1.2 : ℝ) by exact_mod_cast h12).trans h2
  have h2lo : (N : ℝ)^(417/5000 : ℝ) ≤ (t.1.2 : ℝ) :=
    hmin.trans (by exact_mod_cast h12.le)
  constructor
  · apply (le_div_iff₀ hbR).mpr
    calc
      (t.1.2 : ℝ) * (multiplier t : ℝ) =
          (t.1.1 : ℝ) * t.1.2 * t.2.1 * t.2.2 * t.1.2 := by
        push_cast [multiplier]
        ring
      _ ≤ (N : ℝ)^(19/125 : ℝ) * (N : ℝ)^(19/125 : ℝ) *
          (N : ℝ)^(19/125 : ℝ) * (N : ℝ)^(59/250 : ℝ) *
          (N : ℝ)^(19/125 : ℝ) := by gcongr
      _ = (N : ℝ)^(211/250 : ℝ) := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0,
          ← Real.rpow_add hn0]
        norm_num
      _ ≤ N := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hn.le (show (211/250 : ℝ) ≤ 1 by norm_num))
  · calc
      _ ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg N) hb1
      _ ≤ ((N : ℝ)^(417/5000 : ℝ))^12 := by
        rw [← Real.rpow_natCast (x := (N : ℝ)^(417/5000 : ℝ))]
        rw [← Real.rpow_mul (Nat.cast_nonneg N)]
        simpa only [Real.rpow_one, Nat.cast_ofNat] using
          (Real.rpow_le_rpow_of_exponent_le hn.le
            (show (1 : ℝ) ≤ (417/5000 : ℝ) * (12 : ℝ) by norm_num))
      _ ≤ (t.1.2 : ℝ)^12 := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) h2lo _

def roughRowMain (N : ℕ) (t : Label) : ℝ :=
  let x := (N : ℝ) / (multiplier t : ℝ)
  x * buchstab (Real.log x / Real.log (t.1.2 : ℝ)) / Real.log (t.1.2 : ℝ)

def roughRowError (N : ℕ) (t : Label) : ℝ :=
  let x := (N : ℝ) / (multiplier t : ℝ)
  let y := (t.1.2 : ℝ)
  buchstabBandConstant 12 * (buchstabRemainder y * (x / Real.log y) + y / Real.log y)

theorem eventually_unsifted_nonunit_buchstab_upper :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ S : Finset Label,
      S ⊆ jointSelector N E →
      ((unsiftedNonunitLabels N S).card : ℝ) ≤
        ∑ t ∈ S, (roughRowMain N t + roughRowError N t) := by
  have hgrowth : Tendsto (fun N : ℕ => (N : ℝ)^(417/5000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hgrowth.eventually (eventually_ge_atTop primeErrorStart),
    eventually_gt_atTop (1 : ℕ)] with N hstart hN E S hS
  simp only [unsiftedNonunitLabels, Finset.card_sigma, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro t ht
  have hj := hS ht
  have hb := joint_multiplier_pos hj
  obtain ⟨_,_,_,_,h12,_,_⟩ := joint_carrier_order hj
  have hy : primeErrorStart ≤ (t.1.2 : ℝ) :=
    hstart.trans ((joint_band_and_mask hj).1.trans (by exact_mod_cast h12.le))
  have hg := joint_rough_band_twelve hN hj
  have herr := roughCount_buchstab_band_error 12 (by norm_num) hy hg.1 hg.2
  have hu := (le_abs_self _).trans herr
  exact (unsiftedNonunitFibre_le_roughCount hb _).trans (by
    unfold roughRowMain roughRowError
    linarith only [hu])

end
end ImbalancedChen.P5U1011JointOverlap
