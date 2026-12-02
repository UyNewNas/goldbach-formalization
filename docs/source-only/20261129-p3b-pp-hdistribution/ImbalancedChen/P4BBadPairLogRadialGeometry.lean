import ImbalancedChen.HalfProductGeometry
import ImbalancedChen.P4BLabelledLogGeometry
import ImbalancedChen.RealHalfProductSource

/-!
# Logarithmic and radial coordinates of the ordered bad source

The coordinates are the manuscript's `t = log r / log N` and `y = r*q/N`.
The strict cap is imposed on the original finite pair carrier. On each
fixed positive radial strip, both moving walls approach the stated limiting
walls uniformly.
-/

namespace ImbalancedChen

noncomputable section

open Filter Topology P4BLabelledLogGeometry

/-- Exact source correspondence in the original logarithmic–radial
coordinates, with the same lower cutoff and the strict product cap. -/
theorem strict_realHalfProductPairs_iff_logRadial
    {b T : ℝ} {N r q : ℕ} (hb : 0 < b) (hN : 1 < N)
    (hr : r.Prime) (hq : q.Prime) :
    let t := Real.log (r : ℝ) / Real.log (N : ℝ)
    let y := ((r * q : ℕ) : ℝ) / (N : ℝ)
    let β := b / (1 + b)
    ((r, q) ∈ realHalfProductPairs b N T ∧ r * q < N) ↔
      T ≤ (r * q : ℕ) ∧ 0 < y ∧ y < 1 ∧
        t ≤ 1 / 2 + Real.log y / (2 * Real.log (N : ℝ)) ∧
        β + b * Real.log y / ((1 + b) * Real.log (N : ℝ)) < t := by
  intro t y β
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) := zero_lt_one.trans hNR
  have hrp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  let L := Real.log (N : ℝ)
  let s := Real.log (q : ℝ) / L
  have hL : 0 < L := Real.log_pos hNR
  have hden : 0 < 1 + b := by linarith only [hb]
  have hyp : 0 < y := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hr.pos hq.pos)) hNp
  have hy1 : y < 1 ↔ r * q < N := by
    change ((r * q : ℕ) : ℝ) / (N : ℝ) < 1 ↔ _
    rw [div_lt_one hNp, Nat.cast_lt]
  have hshift : Real.log y / L = t + s - 1 := by
    change Real.log (((r * q : ℕ) : ℝ) / (N : ℝ)) / L = _
    simp only [Nat.cast_mul, Real.log_div (mul_pos hrp hqp).ne' hNp.ne',
      Real.log_mul hrp.ne' hqp.ne', sub_div, add_div, div_self hL.ne', t, s, L]
  have horderEnd : 1 / 2 + Real.log y / (2 * L) = (t + s) / 2 := by
    calc
      _ = (1 + Real.log y / L) / 2 := by field_simp [hL.ne']
      _ = _ := by rw [hshift]; ring
  have hbadEnd : β + b * Real.log y / ((1 + b) * L) = b * (t + s) / (1 + b) := by
    calc
      _ = b * (1 + Real.log y / L) / (1 + b) := by
        dsimp only [β]
        field_simp [hL.ne', hden.ne']
      _ = _ := by rw [hshift]; ring
  have horder : r ≤ q ↔ t ≤ 1 / 2 + Real.log y / (2 * L) := by
    rw [horderEnd]
    refine (order_iff_normalized_logs hNR hrp hqp).trans ?_
    change t ≤ s ↔ t ≤ (t + s) / 2
    constructor <;> intro h <;> linarith only [h]
  have hbad : (q : ℝ) ^ b < (r : ℝ) ↔
      β + b * Real.log y / ((1 + b) * L) < t := by
    rw [hbadEnd, div_lt_iff₀ hden]
    refine (power_iff_normalized_logs b hNR hrp hqp).trans ?_
    change b * s < t ↔ b * (t + s) < t * (1 + b)
    constructor <;> intro h <;> nlinarith only [h]
  change (_ ∧ r * q < N) ↔ _ ∧ 0 < y ∧ y < 1 ∧
    t ≤ 1 / 2 + Real.log y / (2 * L) ∧ β + b * Real.log y / ((1 + b) * L) < t
  constructor
  · rintro ⟨hpair, hcap⟩
    obtain ⟨_, _, hord, hpow, hcut, _⟩ := mem_realHalfProductPairs.mp hpair
    exact ⟨hcut, hyp, hy1.mpr hcap, horder.mp hord, hbad.mp hpow⟩
  · rintro ⟨hcut, _, hcap, hord, hpow⟩
    have hcap' := hy1.mp hcap
    exact ⟨mem_realHalfProductPairs.mpr
      ⟨hr, hq, horder.mpr hord, hbad.mpr hpow, hcut, hcap'.le⟩, hcap'⟩

/-- On a fixed positive strip of the strict radial domain, every point in
the inner strip lies in the original source, and the source lies in the
outer strip. The bounds are uniform in the ordered prime variables. -/
theorem eventually_strict_realHalfProductPairs_logRadial_sandwich
    {b η ε : ℝ} (hb : 0 < b) (hb1 : b < 1) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r q : ℕ) (T : ℝ), r.Prime → q.Prime →
      let t := Real.log (r : ℝ) / Real.log (N : ℝ)
      let y := ((r * q : ℕ) : ℝ) / (N : ℝ)
      let β := b / (1 + b)
      T ≤ (r * q : ℕ) → η ≤ y → y < 1 →
        ((β < t ∧ t < 1 / 2 - ε) →
          (r, q) ∈ realHalfProductPairs b N T ∧ r * q < N) ∧
        (((r, q) ∈ realHalfProductPairs b N T ∧ r * q < N) →
          β - ε < t ∧ t < 1 / 2) := by
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (-Real.log η / ε),
    eventually_gt_atTop (1 : ℕ)] with N hNlog hN
  intro r q T hr hq t y β hT hradial hy
  let L := Real.log (N : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hypos : 0 < y := hη.trans_le hradial
  have hlogy : Real.log y < 0 := Real.log_neg hypos hy
  have hsmall : -ε ≤ Real.log y / L := by
    apply (le_div_iff₀ hL).2
    have hηbound := (div_le_iff₀ hε).1 hNlog
    have hηy := Real.log_le_log hη hradial
    change -Real.log η ≤ L * ε at hηbound
    linarith only [hηbound, hηy]
  have hshiftNeg := div_neg_of_neg_of_pos hlogy hL
  have hβ := halfProduct_exponent_pos_lt_half hb hb1
  have hβp : 0 < β := hβ.1
  have hβ1 : β ≤ 1 := hβ.2.le.trans (by norm_num)
  have hden : 0 < 1 + b := by linarith only [hb]
  have horderEnd : 1 / 2 + Real.log y / (2 * L) =
      1 / 2 + (Real.log y / L) / 2 := by field_simp [hL.ne']
  have hbadEnd : β + b * Real.log y / ((1 + b) * L) =
      β + β * (Real.log y / L) := by
    dsimp only [β]
    field_simp [hL.ne', hden.ne']
  have hbadNeg : β * (Real.log y / L) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβp.le hshiftNeg.le
  have hbadLow : Real.log y / L ≤ β * (Real.log y / L) := by
    simpa only [one_mul] using mul_le_mul_of_nonpos_right hβ1 hshiftNeg.le
  have hsource := strict_realHalfProductPairs_iff_logRadial (T := T) hb hN hr hq
  change (_ ∧ _) ↔ _ ∧ _ ∧ _ ∧
    t ≤ 1 / 2 + Real.log y / (2 * L) ∧ β + b * Real.log y / ((1 + b) * L) < t at hsource
  rw [horderEnd, hbadEnd] at hsource
  constructor
  · rintro ⟨hbadt, ht⟩
    exact hsource.mpr ⟨hT, hypos, hy, by linarith only [ht, hsmall, hε],
      by linarith only [hbadt, hbadNeg]⟩
  · intro hpair
    obtain ⟨_, _, _, horder, hbad⟩ := hsource.mp hpair
    exact ⟨by linarith only [hsmall, hbadLow, hbad], by linarith only [horder, hshiftNeg]⟩

end
end ImbalancedChen
