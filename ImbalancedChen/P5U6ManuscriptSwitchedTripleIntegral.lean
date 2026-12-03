import ImbalancedChen.P5U6ManuscriptSwitchedTripleMean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact closed forms of the original switched triple masses. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

noncomputable section

open Set MeasureTheory Filter Wu2008DoubleSieve
open P2EnhancedTwentyOneSameQWeighted (Theta)
open scoped Classical BigOperators Interval
open P2SeedOmegaLiteralFibre (a0 a1 a2 a3 b phi1 phi2 phi3 s s0 omegaCap)
open P2SeedOmegaSwitchedGlobalCap
open P2SeedOmegaLiteralFunctional (switchedMass l01 l12 l23 l3b)

private theorem insert_middle_triple (v u w : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1).symm
      (v, (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm (u, w)) = ![u, v, w] := by
  ext i
  fin_cases i <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth, Fin.succAboveCases, MeasurableEquiv.piFinTwo, Matrix.cons_val_two]

private theorem integral_inv_Icc_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Icc a b, 1 / x) = Real.log (b / a) := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]
  exact integral_one_div_of_pos ha (ha.trans_le hab)

/-- Integrating the two unselected coordinates leaves the logarithms
of their clipped intervals at the actual middle coordinate. -/
theorem manuscriptWSeedSwitchTripleIntegral_eq_fibre (j : Fin 7) :
    manuscriptWSeedSwitchTripleIntegral j =
      ∫ v in (lowerV j)..(upperV j),
        Real.log (min (upperU j) v / lowerU j) *
          Real.log (upperW j / max (lowerW j) v) / v ^ 2 := by
  let D := {x : Fin 3 → ℝ | OriginalTriple j (x 0) (x 1) (x 2)}
  let V := Icc (lowerV j) (upperV j)
  let A (v : ℝ) := Icc (lowerU j) (min (upperU j) v)
  let C (v : ℝ) := Icc (max (lowerW j) v) (upperW j)
  let K (x : Fin 3 → ℝ) := 1 / (x 0 * x 1 ^ 2 * x 2)
  let F := D.indicator K
  have hD : IsCompact D := isCompact_manuscriptWSeedSwitchTripleDomain j
  have hpos : 0 < lowerU j ∧ 0 < lowerV j ∧ 0 < lowerW j := by
    fin_cases j <;> norm_num [lowerU, lowerV, lowerW, a0, a1, a2, a3]
  have horder : lowerU j ≤ upperU j ∧ lowerU j ≤ lowerV j ∧ lowerW j ≤ upperW j ∧
      upperV j ≤ upperW j ∧ lowerV j ≤ upperV j := by
    fin_cases j <;> norm_num [lowerU, upperU, lowerV, upperV, lowerW, upperW, a0, a1, a2, a3, b]
  have hK : ContinuousOn K D := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    change OriginalTriple j (x 0) (x 1) (x 2) at hx
    exact (mul_pos (mul_pos (hpos.1.trans_le hx.1.1)
      (pow_pos (hpos.2.1.trans_le hx.2.1.1) _)) (hpos.2.2.trans_le hx.2.2.1.1)).ne'
  have hF : Integrable F :=
    (integrable_indicator_iff hD.measurableSet).mpr (hK.integrableOn_compact hD)
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  let E₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hE : MeasurePreserving E := volume_preserving_piFinSuccAbove _ 1
  have hE₂ : MeasurePreserving E₂ := volume_preserving_piFinTwo _
  have hslice (v : ℝ) :
      (∫ y : Fin 2 → ℝ, F (E.symm (v, y))) =
        V.indicator (fun v => Real.log (min (upperU j) v / lowerU j) *
          Real.log (upperW j / max (lowerW j) v) / v ^ 2) v := by
    let f (u : ℝ) := (A v).indicator (fun u => (1 / u) / v ^ 2) u
    let g (w : ℝ) := (C v).indicator (fun w => 1 / w) w
    have hmem (u w : ℝ) : ![u, v, w] ∈ D ↔ v ∈ V ∧ u ∈ A v ∧ w ∈ C v := by
      simp only [D, Set.mem_ofPred_eq, V, A, C, OriginalTriple, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Set.mem_Icc, le_min_iff, max_le_iff]
      tauto
    rw [← hE₂.symm.integral_comp' (fun y => F (E.symm (v, y)))]
    change (∫ p : ℝ × ℝ, F (E.symm (v, E₂.symm p))) = _
    by_cases hv : v ∈ V
    · rw [Set.indicator_of_mem hv]
      have hp (p : ℝ × ℝ) : F (E.symm (v, E₂.symm p)) = f p.1 * g p.2 := by
        rw [show E.symm (v, E₂.symm p) = ![p.1, v, p.2] from insert_middle_triple _ _ _]
        by_cases hu : p.1 ∈ A v <;> by_cases hw : p.2 ∈ C v
        all_goals simp [F, f, g, hmem, hv, hu, hw, K, Matrix.cons_val_two]
        ring
      simp_rw [hp]
      have hpInt : (∫ p : ℝ × ℝ, f p.1 * g p.2) = (∫ u, f u) * (∫ w, g w) :=
        integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) f g
      rw [hpInt]
      unfold f g
      rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
        integral_div, integral_inv_Icc_eq_log hpos.1 (le_min horder.1 (horder.2.1.trans hv.1)),
        integral_inv_Icc_eq_log (hpos.2.2.trans_le (le_max_left _ _))
          (max_le horder.2.2.1 (hv.2.trans horder.2.2.2.1))]
      ring
    · rw [Set.indicator_of_notMem hv]
      have hp (p : ℝ × ℝ) : F (E.symm (v, E₂.symm p)) = 0 := by
        rw [show E.symm (v, E₂.symm p) = ![p.1, v, p.2] from insert_middle_triple _ _ _]
        simp [F, hmem, hv]
      simp_rw [hp, integral_zero]
  calc
    _ = ∫ x, F x := (integral_indicator hD.measurableSet).symm
    _ = ∫ p : ℝ × (Fin 2 → ℝ), F (E.symm p) := (hE.symm.integral_comp' F).symm
    _ = ∫ v : ℝ, ∫ y : Fin 2 → ℝ, F (E.symm (v, y)) :=
      integral_prod _ (hE.symm.integrable_comp_of_integrable hF)
    _ = _ := by
      simp_rw [hslice]
      rw [integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        intervalIntegral.integral_of_le horder.2.2.2.2]

private theorem integral_log_square_poly_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (A B C : ℝ) :
    (∫ v in a..b, (A + B * Real.log (v / a) + C * Real.log (v / a) ^ 2) / v ^ 2) =
      (A + B + 2 * C) / a -
        (A + B * (Real.log (b / a) + 1) +
          C * (Real.log (b / a) ^ 2 + 2 * Real.log (b / a) + 2)) / b := by
  let L (v : ℝ) := Real.log (v / a)
  let H (v : ℝ) := A + B * (L v + 1) + C * (L v ^ 2 + 2 * L v + 2)
  let P (v : ℝ) := -(H v) / v
  have hderiv (v : ℝ) (hv : v ∈ uIcc a b) :
      HasDerivAt P ((A + B * L v + C * L v ^ 2) / v ^ 2) v := by
    have hv0 : 0 < v := ha.trans_le ((uIcc_of_le hab ▸ hv).1)
    have hL : HasDerivAt L (1 / v) v := by
      have heq : (1 / a) / (v / a) = 1 / v := by field_simp
      have hh : HasDerivAt L ((1 / a) / (v / a)) v :=
        ((hasDerivAt_id v).div_const a).log (div_pos hv0 ha).ne'
      rwa [heq] at hh
    have hH := ((hasDerivAt_const v A).add ((hL.add_const 1).const_mul B)).add
      ((((hL.pow 2).add (hL.const_mul 2)).add_const 2).const_mul C)
    convert hH.neg.div (hasDerivAt_id v) hv0.ne' using 1 <;>
      first
        | rfl
        | simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, id_eq]
          field_simp
          ring
  have hcontL : ContinuousOn L (Icc a b) :=
    (continuousOn_id.div_const a).log (fun _ hv => (div_pos (ha.trans_le hv.1) ha).ne')
  have hcont : ContinuousOn (fun v => (A + B * L v + C * L v ^ 2) / v ^ 2) (Icc a b) :=
    ((continuousOn_const.add (continuousOn_const.mul hcontL)).add
      (continuousOn_const.mul (hcontL.pow 2))).div (continuousOn_id.pow 2)
        (fun _ hv => (pow_pos (ha.trans_le hv.1) 2).ne')
  change (∫ v in a..b, (A + B * L v + C * L v ^ 2) / v ^ 2) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc hab)]
  dsimp only [P, H, L]
  rw [div_self ha.ne', Real.log_one]
  ring

private theorem integral_const_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ v in a..b, 1 / v ^ 2) = 1 / a - 1 / b := by
  simpa only [zero_mul, add_zero, mul_zero] using integral_log_square_poly_div_sq ha hab 1 0 0

private theorem integral_left_log_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ v in a..b, Real.log (v / a) / v ^ 2) = 1 / a - (Real.log (b / a) + 1) / b := by
  simpa only [one_mul, zero_mul, add_zero, zero_add, mul_zero] using
    integral_log_square_poly_div_sq ha hab 0 1 0

private theorem log_fibre_reflect {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    Real.log (b / v) = Real.log (b / a) - Real.log (v / a) := by
  rw [Real.log_div hb.ne' hv.ne', Real.log_div hb.ne' ha.ne', Real.log_div hv.ne' ha.ne']
  ring

private theorem integral_right_log_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ v in a..b, Real.log (b / v) / v ^ 2) =
      (Real.log (b / a) - 1) / a + 1 / b := by
  calc
    _ = ∫ v in a..b, (Real.log (b / a) + (-1) * Real.log (v / a) + 0 * Real.log (v / a) ^ 2) / v ^ 2 := by
      apply intervalIntegral.integral_congr
      intro v hv
      have hv0 : 0 < v := ha.trans_le ((uIcc_of_le hab ▸ hv).1)
      dsimp only
      rw [log_fibre_reflect ha (ha.trans_le hab) hv0]
      ring
    _ = _ := by rw [integral_log_square_poly_div_sq ha hab]; ring

private theorem integral_both_logs_div_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ v in a..b, Real.log (v / a) * Real.log (b / v) / v ^ 2) =
      (1 / a + 1 / b) * Real.log (b / a) - 2 * (1 / a - 1 / b) := by
  calc
    _ = ∫ v in a..b, (0 + Real.log (b / a) * Real.log (v / a) + (-1) * Real.log (v / a) ^ 2) / v ^ 2 := by
      apply intervalIntegral.integral_congr
      intro v hv
      have hv0 : 0 < v := ha.trans_le ((uIcc_of_le hab ▸ hv).1)
      dsimp only
      rw [log_fibre_reflect ha (ha.trans_le hab) hv0]
      ring
    _ = _ := by rw [integral_log_square_poly_div_sq ha hab]; ring

/-- These are the first seven mass coefficients used in the frozen
seed functional, with their index and middle-slot kernel fixed. -/
theorem manuscriptWSeedSwitchTripleIntegral_eq_frozen (j : Fin 7) :
    omegaCap * manuscriptWSeedSwitchTripleIntegral j =
      switchedMass (Fin.castLE (by decide : 7 ≤ 13) j) := by
  rw [manuscriptWSeedSwitchTripleIntegral_eq_fibre]
  fin_cases j
  · change omegaCap * (∫ v in a1..a3,
      Real.log (min a3 v / a1) * Real.log (a3 / max a1 v) / v ^ 2) = _
    have h : (∫ v in a1..a3,
      Real.log (min a3 v / a1) * Real.log (a3 / max a1 v) / v ^ 2) =
        (∫ v in a1..a3, Real.log (v / a1) * Real.log (a3 / v) / v ^ 2) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num [a0, a1, a2, a3, b] : a1 ≤ a3)] at hv
      dsimp only
      rw [min_eq_right hv.2, max_eq_right hv.1]
    rw [h, integral_both_logs_div_sq (by norm_num [a0, a1, a2, a3, b])
      (by norm_num [a0, a1, a2, a3, b])]
    norm_num [switchedMass, Fin.castLE, Matrix.cons_val_two, a0, a1, a2, a3, b, s, s0, phi1, phi2, phi3, l01, l12, l23, l3b]
  · change omegaCap * (∫ v in a1..a2,
      Real.log (min a2 v / a1) * Real.log (b / max a2 v) / v ^ 2) = _
    have h : (∫ v in a1..a2,
      Real.log (min a2 v / a1) * Real.log (b / max a2 v) / v ^ 2) =
        Real.log (b / a2) * (∫ v in a1..a2, Real.log (v / a1) / v ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num [a0, a1, a2, a3, b] : a1 ≤ a2)] at hv
      dsimp only
      rw [min_eq_right hv.2, max_eq_left hv.2]
      ring
    rw [h, integral_left_log_div_sq (by norm_num [a0, a1, a2, a3, b])
      (by norm_num [a0, a1, a2, a3, b])]
    norm_num [switchedMass, Fin.castLE, Matrix.cons_val_two, a0, a1, a2, a3, b, s, s0, phi1, phi2, phi3, l01, l12, l23, l3b]
    ring
  · change omegaCap * (∫ v in a2..a3,
      Real.log (min a2 v / a1) * Real.log (a3 / max a2 v) / v ^ 2) = _
    have h : (∫ v in a2..a3,
      Real.log (min a2 v / a1) * Real.log (a3 / max a2 v) / v ^ 2) =
        Real.log (a2 / a1) * (∫ v in a2..a3, Real.log (a3 / v) / v ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num [a0, a1, a2, a3, b] : a2 ≤ a3)] at hv
      dsimp only
      rw [min_eq_left hv.1, max_eq_right hv.1]
      ring
    rw [h, integral_right_log_div_sq (by norm_num [a0, a1, a2, a3, b])
      (by norm_num [a0, a1, a2, a3, b])]
    norm_num [switchedMass, Fin.castLE, Matrix.cons_val_two, a0, a1, a2, a3, b, s, s0, phi1, phi2, phi3, l01, l12, l23, l3b]
    ring
  · change omegaCap * (∫ v in a0..a1,
      Real.log (min a1 v / a0) * Real.log (b / max a3 v) / v ^ 2) = _
    have h : (∫ v in a0..a1,
      Real.log (min a1 v / a0) * Real.log (b / max a3 v) / v ^ 2) =
        Real.log (b / a3) * (∫ v in a0..a1, Real.log (v / a0) / v ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num [a0, a1, a2, a3, b] : a0 ≤ a1)] at hv
      dsimp only
      rw [min_eq_right hv.2, max_eq_left (hv.2.trans (by norm_num [a0, a1, a2, a3]))]
      ring
    rw [h, integral_left_log_div_sq (by norm_num [a0, a1, a2, a3, b])
      (by norm_num [a0, a1, a2, a3, b])]
    norm_num [switchedMass, Fin.castLE, Matrix.cons_val_two, a0, a1, a2, a3, b, s, s0, phi1, phi2, phi3, l01, l12, l23, l3b]
    ring
  · change omegaCap * (∫ v in a1..a2,
      Real.log (min a1 v / a0) * Real.log (b / max a2 v) / v ^ 2) = _
    have h : (∫ v in a1..a2,
      Real.log (min a1 v / a0) * Real.log (b / max a2 v) / v ^ 2) =
        (Real.log (a1 / a0) * Real.log (b / a2)) * (∫ v in a1..a2, 1 / v ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num [a0, a1, a2, a3, b] : a1 ≤ a2)] at hv
      dsimp only
      rw [min_eq_left hv.1, max_eq_left hv.2]
      ring
    rw [h, integral_const_div_sq (by norm_num [a0, a1, a2, a3, b])
      (by norm_num [a0, a1, a2, a3, b])]
    norm_num [switchedMass, Fin.castLE, Matrix.cons_val_two, a0, a1, a2, a3, b, s, s0, phi1, phi2, phi3, l01, l12, l23, l3b]
    ring
  · change omegaCap * (∫ v in a2..b,
      Real.log (min a1 v / a0) * Real.log (b / max a2 v) / v ^ 2) = _
    have h : (∫ v in a2..b,
      Real.log (min a1 v / a0) * Real.log (b / max a2 v) / v ^ 2) =
        Real.log (a1 / a0) * (∫ v in a2..b, Real.log (b / v) / v ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num [a0, a1, a2, a3, b] : a2 ≤ b)] at hv
      dsimp only
      rw [min_eq_left ((by norm_num [a1, a2] : a1 ≤ a2).trans hv.1), max_eq_right hv.1]
      ring
    rw [h, integral_right_log_div_sq (by norm_num [a0, a1, a2, a3, b])
      (by norm_num [a0, a1, a2, a3, b])]
    norm_num [switchedMass, Fin.castLE, Matrix.cons_val_two, a0, a1, a2, a3, b, s, s0, phi1, phi2, phi3, l01, l12, l23, l3b]
    ring
  · change omegaCap * (∫ v in a2..a3,
      Real.log (min a2 v / a1) * Real.log (b / max a3 v) / v ^ 2) = _
    have h : (∫ v in a2..a3,
      Real.log (min a2 v / a1) * Real.log (b / max a3 v) / v ^ 2) =
        (Real.log (a2 / a1) * Real.log (b / a3)) * (∫ v in a2..a3, 1 / v ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (by norm_num [a0, a1, a2, a3, b] : a2 ≤ a3)] at hv
      dsimp only
      rw [min_eq_left hv.1, max_eq_left hv.2]
      ring
    rw [h, integral_const_div_sq (by norm_num [a0, a1, a2, a3, b])
      (by norm_num [a0, a1, a2, a3, b])]
    norm_num [switchedMass, Fin.castLE, Matrix.cons_val_two, a0, a1, a2, a3, b, s, s0, phi1, phi2, phi3, l01, l12, l23, l3b]
    ring

/-- The Gamma9--Gamma15 actual nonunit counts now use exactly the
closed mass coefficients of the frozen seed functional. -/
theorem eventually_manuscriptWSeed_switch_triple_bulk_le_frozen
    (epsilon : ℝ) (heps : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ E : ℕ × ℕ → Prop, ∀ t ∈ manuscriptRows N E,
      ∀ q ∈ manuscriptWSeedPrimes N t, ∀ j : Fin 7,
      let B := t.1 * t.2 * q
      (wuSingularSeries N / Real.log N) *
        (∑ l ∈ manuscriptWSeedSwitchTuples N t q (9 + j.val),
          (((manuscriptWSeedSwitchCofactors N t q l).erase 1).card : ℝ)) ≤
      (switchedMass (Fin.castLE (by decide : 7 ≤ 13) j) / 4 + epsilon) *
        Theta N (manuscriptPrimeLevel N t) {B} (fun _ => 1) := by
  filter_upwards [eventually_manuscriptWSeed_switch_triple_bulk_le_theta epsilon heps] with N h
  intro E t ht q hq j
  simpa only [manuscriptWSeedSwitchTripleIntegral_eq_frozen j] using h E t ht q hq j

end

end ImbalancedChen.P5U6CausalLevelGeometry
