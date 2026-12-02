import ImbalancedChen.P5U6ManuscriptCellChord
import ImbalancedChen.P5OriginalU5HistoricalCorrection

/-! Directed rational credits for rectangles of the actual F084 adopted
integral. The query and moment floors use the existing logarithm certificate,
and the correction uses the existing verified bank lookup. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

open Set MeasureTheory
open OriginalU2CoupledRecurrenceSourceOnly (lower lower_monotone lower_nonneg)
open P2ContinuousSieveRational (logLower log_bounds lower_rational_node_bounds)
open Part5OriginalUpsilon5CausalDictionary (adoptedH248Floor)
open P5OriginalU5HistoricalCorrection (bankDefectLookup_decodeLo_nonneg
  bankDefectLookup_le_adoptedFloor_on_domain)
open Certificates.P2HistoricQ80DefectLookup (I80 bankDefectLookup Q)

private abbrev aQ : ℚ := 417 / 5000
private abbrev hQ : ℚ := 19 / 125
private abbrev dQ : ℚ := 59 / 250
private abbrev muQ : ℚ := 25 / 128

private theorem cast_aQ : (aQ : ℝ) = a := by norm_num [a]
private theorem cast_hQ : (hQ : ℝ) = h := by norm_num [h]
private theorem cast_dQ : (dQ : ℝ) = d := by norm_num [d]
private theorem cast_muQ : (muQ : ℝ) = VariableEnvelope.mu := by norm_num [VariableEnvelope.mu]

structure SixthCell where
  ul : ℚ
  ur : ℚ
  tl : ℚ
  tr : ℚ
  enhanced : Bool

namespace SixthCell

def c (B : SixthCell) : ℚ := if B.enhanced then 1 / 2 else 57 / 64
def k (B : SixthCell) : ℚ := if B.enhanced then 1 / 2 else 5 / 2
def rlo (B : SixthCell) : ℚ := B.c - B.k * B.tr - B.ur
def rhi (B : SixthCell) : ℚ := B.c - B.k * B.tl - B.ul

def Valid (B : SixthCell) : Prop :=
  aQ ≤ B.ul ∧ B.ul < B.ur ∧ B.ur ≤ hQ ∧ hQ ≤ B.tl ∧ B.tl < B.tr ∧ B.tr ≤ dQ ∧
    (if B.enhanced then B.tr ≤ muQ else muQ ≤ B.tl) ∧ 2 * aQ ≤ B.rlo

instance (B : SixthCell) : Decidable B.Valid := by
  unfold Valid
  cases B.enhanced <;> infer_instance

def region (B : SixthCell) : Set Point :=
  logPrimeBox ![(B.ul : ℝ), (B.tl : ℝ)] ![(B.ur : ℝ), (B.tr : ℝ)]

private def node (q : ℚ) : ℚ :=
  let s := min q 4
  max 0 (logLower 8 s / s)

private def logFloor (l r : ℚ) : ℚ := max 0 (logLower 4 (r / l + 1))

def credit (B : SixthCell) : ℚ :=
  let lo := B.rlo
  let hi := B.rhi
  let fl := node (lo / aQ)
  let fh := max fl (node (hi / aQ))
  let mU := logFloor B.ul B.ur
  let mT := logFloor B.tl B.tr
  let jU := max 0 (B.ur * mU - (B.ur - B.ul))
  let jT := max 0 (B.tr * mT - (B.tr - B.tl))
  let v := (bankDefectLookup (I80.ofEnclosure ⟨lo / aQ, hi / aQ⟩)).decodeLo
  let slope := (4 / aQ) * (fh - fl) / (hi - lo)
  ((4 / aQ) * fl + 4 * v / hi) * (mU * mT) + slope * (jU * mT) +
    (slope * B.k) * (mU * jT)

private theorem node_le {q : ℚ} (hq : 2 ≤ q) : (node q : ℝ) ≤ lower (q : ℝ) := by
  have hs : 2 ≤ min q 4 := le_min hq (by norm_num)
  have hsR : (2 : ℝ) ≤ (min q 4 : ℚ) := by exact_mod_cast hs
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq : ((min q 4 : ℚ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (min_le_left q (4 : ℚ))
  unfold node
  rw [Rat.cast_max, Rat.cast_zero]
  exact max_le (lower_nonneg hqR)
    ((lower_rational_node_bounds 8 (min q 4) hs (min_le_right _ _)).1.trans
      (lower_monotone hsR hqR hsq))

private theorem logFloor_le {l r : ℚ} (hl : 0 < l) (hlr : l ≤ r) :
    (logFloor l r : ℝ) ≤ Real.log ((r : ℝ) / (l : ℝ)) := by
  have hq : 1 ≤ r / l := (le_div_iff₀ hl).mpr (by simpa using hlr)
  have hlog := (log_bounds 4 (r / l + 1) (by linarith only [hq])).1
  have hqR : (1 : ℝ) ≤ (r : ℝ) / (l : ℝ) := by exact_mod_cast hq
  unfold logFloor
  rw [Rat.cast_max, Rat.cast_zero]
  apply max_le (Real.log_nonneg hqR)
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, add_sub_cancel_right] using hlog

private theorem integrable_cell_argument (B : SixthCell) (hB : B.Valid) {x : Point}
    (hx : x ∈ B.region) :
    x ∈ manuscriptAdoptedDomain ∧ residual x = (B.c : ℝ) - (B.k : ℝ) * x 1 - x 0 ∧
      (argument x) ∈ Icc (((B.rlo / aQ : ℚ) : ℝ)) (((B.rhi / aQ : ℚ) : ℝ)) := by
  obtain ⟨hu, _, hur, ht, _, htr, hband, hlo⟩ := hB
  have hU : (B.ul : ℝ) ≤ x 0 ∧ x 0 < (B.ur : ℝ) := (mem_logPrimeBox.mp hx) 0
  have hT : (B.tl : ℝ) ≤ x 1 ∧ x 1 < (B.tr : ℝ) := (mem_logPrimeBox.mp hx) 1
  have hua : a ≤ x 0 := (show a ≤ (B.ul : ℝ) by rw [← cast_aQ]; exact_mod_cast hu).trans hU.1
  have hth : h ≤ x 1 := (show h ≤ (B.tl : ℝ) by rw [← cast_hQ]; exact_mod_cast ht).trans hT.1
  have hrect : x ∈ currentChenUpsilon6LogRectangle :=
    mem_currentChenUpsilon6LogRectangle.mpr ⟨hua,
      hU.2.trans_le (by change (B.ur : ℝ) ≤ h; rw [← cast_hQ]; exact_mod_cast hur), hth,
      hT.2.trans_le (by change (B.tr : ℝ) ≤ d; rw [← cast_dQ]; exact_mod_cast htr)⟩
  have hlevel : residual x = (B.c : ℝ) - (B.k : ℝ) * x 1 - x 0 := by
    unfold residual
    rw [physicalLevel_eq_v_of_sixth hua hth]
    cases hc : B.enhanced
    · have hm : VariableEnvelope.mu ≤ (B.tl : ℝ) := by
        rw [← cast_muQ]
        simp [hc] at hband
        exact_mod_cast hband
      rw [VariableEnvelope.v_eq_C (hm.trans hT.1)]
      norm_num [c, k, hc, VariableEnvelope.C]
      ring
    · have hm : (B.tr : ℝ) ≤ VariableEnvelope.mu := by
        rw [← cast_muQ]
        simp [hc] at hband
        exact_mod_cast hband
      rw [VariableEnvelope.v_eq_A (hT.2.le.trans hm)]
      norm_num [c, k, hc, VariableEnvelope.A]
      ring
  have hk : 0 ≤ (B.k : ℝ) := by cases hc : B.enhanced <;> norm_num [k, hc]
  have hrlo : (B.rlo : ℝ) ≤ residual x := by
    rw [hlevel]
    simp only [rlo, Rat.cast_sub, Rat.cast_mul]
    linarith only [hU.2, mul_le_mul_of_nonneg_left hT.2.le hk]
  have hrhi : residual x ≤ (B.rhi : ℝ) := by
    rw [hlevel]
    simp only [rhi, Rat.cast_sub, Rat.cast_mul]
    linarith only [hU.1, mul_le_mul_of_nonneg_left hT.1 hk]
  have ha : (0 : ℝ) < a := by norm_num [a]
  have hguard : 2 ≤ argument x := (le_div_iff₀ ha).mpr
    (hrlo.trans' (by rw [← cast_aQ]; exact_mod_cast hlo))
  refine ⟨⟨hrect, hguard⟩, hlevel, ?_⟩
  simpa only [argument, a, Rat.cast_div, Rat.cast_ofNat] using
    (show residual x / a ∈ Icc ((B.rlo : ℝ) / a) ((B.rhi : ℝ) / a) from
      ⟨div_le_div_of_nonneg_right hrlo ha.le, div_le_div_of_nonneg_right hrhi ha.le⟩)

theorem subset_domain (B : SixthCell) (hB : B.Valid) : B.region ⊆ manuscriptAdoptedDomain :=
  fun _ hx => (integrable_cell_argument B hB hx).1

/-- Every rational cell credit lies below the actual integral of that
rectangle, using the literal chosen branch and closed-cell correction. -/
theorem credit_le_integral (B : SixthCell) (hB : B.Valid) :
    (B.credit : ℝ) ≤ ∫ x in B.region, manuscriptAdoptedKernel x := by
  have hp := hB
  obtain ⟨hu, hu', _, ht, ht', _, _, hlo⟩ := hp
  have hul : 0 < B.ul := (by norm_num : 0 < aQ).trans_le hu
  have htl : 0 < B.tl := (by norm_num : 0 < hQ).trans_le ht
  have hk : 0 ≤ B.k := by cases hc : B.enhanced <;> norm_num [k, hc]
  have hr : B.rlo < B.rhi := by
    have hk' := mul_le_mul_of_nonneg_left ht'.le hk
    dsimp [rlo, rhi]
    linarith only [hu', hk']
  have hlo' : (0 : ℚ) < B.rlo := (by norm_num : 0 < 2 * aQ).trans_le hlo
  have hhi' : (0 : ℚ) < B.rhi := hlo'.trans hr
  have ha : 0 < aQ := by norm_num
  have hqlo : 2 ≤ B.rlo / aQ := (le_div_iff₀ ha).2 hlo
  have hqhi : 2 ≤ B.rhi / aQ := hqlo.trans (div_le_div_of_nonneg_right hr.le ha.le)
  let v := (bankDefectLookup (I80.ofEnclosure ⟨B.rlo / aQ, B.rhi / aQ⟩)).decodeLo
  let fl := node (B.rlo / aQ)
  let fh := max fl (node (B.rhi / aQ))
  have hv : 0 ≤ (v : ℝ) := bankDefectLookup_decodeLo_nonneg _
  have hfl := node_le hqlo
  have hh : (fh : ℝ) ≤ lower ((B.rhi / aQ : ℚ) : ℝ) := by
    rw [show fh = max fl (node (B.rhi / aQ)) from rfl, Rat.cast_max]
    refine max_le (hfl.trans (lower_monotone ?_ ?_ ?_)) (node_le hqhi)
    · change (2 : ℝ) ≤ ((B.rlo / aQ : ℚ) : ℝ)
      exact_mod_cast hqlo
    · change (2 : ℝ) ≤ ((B.rhi / aQ : ℚ) : ℝ)
      exact_mod_cast hqhi
    · exact_mod_cast div_le_div_of_nonneg_right hr.le ha.le
  have heqlo : (B.rlo : ℝ) = (B.c : ℝ) - (B.k : ℝ) * B.tr - B.ur := by
    simp only [rlo, Rat.cast_sub, Rat.cast_mul]
  have heqhi : (B.rhi : ℝ) = (B.c : ℝ) - (B.k : ℝ) * B.tl - B.ul := by
    simp only [rhi, Rat.cast_sub, Rat.cast_mul]
  have hflo : (fl : ℝ) ≤ lower (((B.c : ℝ) - (B.k : ℝ) * B.tr - B.ur) / a) := by
    rw [← heqlo]
    simpa only [a, Rat.cast_div, Rat.cast_ofNat] using hfl
  have hfhi : (fh : ℝ) ≤ lower (((B.c : ℝ) - (B.k : ℝ) * B.tl - B.ul) / a) := by
    rw [← heqhi]
    simpa only [a, Rat.cast_div, Rat.cast_ofNat] using hh
  have hw : (2 : ℝ) * a ≤ (B.c : ℝ) - (B.k : ℝ) * B.tr - B.ur := by
    rw [← heqlo]
    rw [← cast_aQ]
    exact_mod_cast hlo
  have hlow := manuscript_cell_chord_le
    (c := (B.c : ℝ)) (k := (B.k : ℝ)) (fl := fl) (fh := fh) (v := v)
    (by exact_mod_cast hul) (by exact_mod_cast htl)
    (by exact_mod_cast hu') (by exact_mod_cast ht') (by exact_mod_cast hk)
    (B.subset_domain hB) (fun x hx => (integrable_cell_argument B hB hx).2.1)
    hflo hfhi hv (fun x hx =>
      bankDefectLookup_le_adoptedFloor_on_domain _
        (manuscriptAdoptedDomain_argument_mem (B.subset_domain hB hx))
        (I80.ofEnclosure_contains (integrable_cell_argument B hB hx).2.2)) hw
  dsimp only at hlow
  rw [← heqlo, ← heqhi] at hlow
  refine le_trans ?_ hlow
  let mU := logFloor B.ul B.ur
  let mT := logFloor B.tl B.tr
  have hmU : (mU : ℝ) ≤ Real.log ((B.ur : ℝ) / B.ul) := logFloor_le hul hu'.le
  have hmT : (mT : ℝ) ≤ Real.log ((B.tr : ℝ) / B.tl) := logFloor_le htl ht'.le
  have hmU0 : 0 ≤ (mU : ℝ) := by exact_mod_cast le_max_left 0 (logLower 4 (B.ur / B.ul + 1))
  have hmT0 : 0 ≤ (mT : ℝ) := by exact_mod_cast le_max_left 0 (logLower 4 (B.tr / B.tl + 1))
  have hpos (l r : ℝ) (hl : 0 < l) (hlr : l ≤ r) : 0 ≤ r * Real.log (r / l) - (r - l) := by
    have hg : 0 ≤ᵐ[volume.restrict (Ico l r)] fun s : ℝ => (r-s) * (1/s) := by
      change ∀ᵐ s : ℝ ∂volume.restrict (Ico l r), 0 ≤ (r-s) * (1/s)
      rw [ae_restrict_iff' measurableSet_Ico]
      filter_upwards with s hs
      exact mul_nonneg (sub_nonneg.mpr hs.2.le) (div_nonneg (by norm_num) (hl.trans_le hs.1).le)
    rw [← integral_shift_reciprocal hl hlr]
    exact integral_nonneg_of_ae hg
  have huReal : (0 : ℝ) < (B.ul : ℝ) := by exact_mod_cast hul
  have htReal : (0 : ℝ) < (B.tl : ℝ) := by exact_mod_cast htl
  have hurReal : (B.ul : ℝ) ≤ (B.ur : ℝ) := by exact_mod_cast hu'.le
  have htrReal : (B.tl : ℝ) ≤ (B.tr : ℝ) := by exact_mod_cast ht'.le
  have hjU : max 0 ((B.ur : ℝ) * mU - ((B.ur : ℝ) - B.ul)) ≤
      (B.ur : ℝ) * Real.log ((B.ur : ℝ) / B.ul) - ((B.ur : ℝ) - B.ul) :=
    max_le (hpos _ _ huReal hurReal) (sub_le_sub_right
      (mul_le_mul_of_nonneg_left hmU (huReal.trans_le hurReal).le) _)
  have hjT : max 0 ((B.tr : ℝ) * mT - ((B.tr : ℝ) - B.tl)) ≤
      (B.tr : ℝ) * Real.log ((B.tr : ℝ) / B.tl) - ((B.tr : ℝ) - B.tl) :=
    max_le (hpos _ _ htReal htrReal) (sub_le_sub_right
      (mul_le_mul_of_nonneg_left hmT (htReal.trans_le htrReal).le) _)
  have hfl0 : 0 ≤ (fl : ℝ) := by
    exact_mod_cast (le_max_left (0 : ℚ) (logLower 8 (min (B.rlo / aQ) 4) / min (B.rlo / aQ) 4))
  have hfhfl : (fl : ℝ) ≤ (fh : ℝ) := by exact_mod_cast le_max_left fl (node (B.rhi / aQ))
  have hspan : (0 : ℝ) < (B.rhi : ℝ) - (B.rlo : ℝ) := by exact_mod_cast sub_pos.mpr hr
  have hvden : (0 : ℝ) < (B.rhi : ℝ) := by exact_mod_cast hhi'
  have hkreal : (0 : ℝ) ≤ (B.k : ℝ) := by exact_mod_cast hk
  have haReal : (0 : ℝ) < a := by norm_num [a]
  have bpos : 0 ≤ (4/a) * (fl : ℝ) + 4 * (v : ℝ) / (B.rhi : ℝ) := by positivity
  have slopepos : 0 ≤ (4/a) * ((fh : ℝ) - (fl : ℝ)) / ((B.rhi : ℝ) - (B.rlo : ℝ)) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hfhfl)) hspan.le
  unfold credit
  dsimp only
  push_cast
  rw [show (417 / 5000 : ℝ) = a from rfl]
  rw [show max ((node (B.rlo / aQ) : ℚ) : ℝ) ((node (B.rhi / aQ) : ℚ) : ℝ) = (fh : ℝ) by
    simp only [fh, Rat.cast_max, fl]]
  change (4/a * (fl : ℝ) + 4 * (v : ℝ) / (B.rhi : ℝ)) * ((mU : ℝ) * (mT : ℝ)) +
      (4/a * ((fh : ℝ) - (fl : ℝ)) / ((B.rhi : ℝ) - (B.rlo : ℝ))) *
        (max 0 ((B.ur : ℝ) * mU - ((B.ur : ℝ) - B.ul)) * mT) +
      ((4/a * ((fh : ℝ) - (fl : ℝ)) / ((B.rhi : ℝ) - (B.rlo : ℝ))) * (B.k : ℝ)) *
        (mU * max 0 ((B.tr : ℝ) * mT - ((B.tr : ℝ) - B.tl))) ≤ _
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul hmU hmT hmT0 (hmU0.trans hmU)) bpos)
    (mul_le_mul_of_nonneg_left (mul_le_mul hjU hmT hmT0 ((le_max_left _ _).trans hjU)) slopepos))
    (mul_le_mul_of_nonneg_left (mul_le_mul hmU hjT (le_max_left _ _) (hmU0.trans hmU))
      (mul_nonneg slopepos hkreal))

end SixthCell
end ImbalancedChen.P5U6CausalLevelGeometry
