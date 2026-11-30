import ImbalancedChen.Part5OriginalU34H430BranchAlgebra
import ImbalancedChen.P2ContinuousSieveRational

/-! The actual H248 correction in the common U3/U4 main interval.
The overlap is checked once. The original table's zero region above
five and its open-cell values are preserved. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a floorGrid floorValue)
open P2ContinuousSieveRational (logLower log_bounds)

def mainCorrection (t : ℝ) : ℝ :=
  upperRoot H248Numerators (mainResidual t/a) * branchWeight mainResidual t

private theorem mainCorrection_integrableOn :
    IntegrableOn mainCorrection coordinateInterval :=
  integrableOn_upperRoot_mul H248Numerators (continuous_mainResidual.div_const a).measurable
    measurableSet_Icc (integrableOn_branchWeight continuous_mainResidual
      (fun _ ht => mainResidual_bounds ht))

private theorem mainCorrection_integrable (l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ 1/3) (hlu : l ≤ u) :
    IntervalIntegrable mainCorrection volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  exact mainCorrection_integrableOn.mono_set
    (fun _ ht => ⟨hl.trans ht.1,ht.2.le.trans hu⟩)

private def cellRatio (α β l u : ℚ) : ℚ := u*(α+β*l)/(l*(α+β*u))
private def cellLower (α β l u : ℚ) (n : ℤ) : ℚ :=
  ((n:ℚ)/2^80)*(4/α)*logLower 5 (cellRatio α β l u+1)

/-- One original affine cell, with the real H248 correction and a
directed rational log bound. No approximate interpolation of the table. -/
private theorem main_cell_lower (α β l u B : ℚ) (i : Fin 200) (n : ℤ)
    (hα : 0 < α) (hβ : β < 0) (hl : 0 < l) (hlu : l < u)
    (hRl : 0 < α+β*l) (hRu : 0 < α+β*u)
    (hAffine : ∀ t ∈ Ioo (l:ℝ) (u:ℝ), mainResidual t = (α:ℝ)+(β:ℝ)*t)
    (hlo : floorGrid i.val ≤ ((α:ℝ)+(β:ℝ)*(u:ℝ))/a)
    (hhi : ((α:ℝ)+(β:ℝ)*(l:ℝ))/a ≤ floorGrid (i.val+1))
    (hg2 : 2 ≤ floorGrid i.val) (hg5 : floorGrid (i.val+1) ≤ 5)
    (hn : H248Numerators i = n) (hn0 : 0 ≤ n)
    (hcert : B ≤ cellLower α β l u n) :
    (B:ℝ) ≤ ∫ t in (l:ℝ)..(u:ℝ), mainCorrection t := by
  have hαR : 0 < (α:ℝ) := by exact_mod_cast hα
  have hβR : (β:ℝ) < 0 := by exact_mod_cast hβ
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have hluR : (l:ℝ)<u := by exact_mod_cast hlu
  have hRlR : 0 < (α:ℝ)+(β:ℝ)*(l:ℝ) := by exact_mod_cast hRl
  have hRuR : 0 < (α:ℝ)+(β:ℝ)*(u:ℝ) := by exact_mod_cast hRu
  have ha : 0 < a := by norm_num [a]
  have hpoint (t : ℝ) (ht : t ∈ Ioo (l:ℝ) (u:ℝ)) :
      mainCorrection t = ((n:ℝ)/2^80)*(4/(((α:ℝ)+(β:ℝ)*t)*t)) := by
    have h1 : floorGrid i.val < mainResidual t/a := hlo.trans_lt
      ((div_lt_div_iff_of_pos_right ha).mpr (by
        rw [hAffine t ht]
        linarith only [mul_neg_of_neg_of_pos hβR (sub_pos.mpr ht.2)]))
    have h2 : mainResidual t/a < floorGrid (i.val+1) :=
      ((div_lt_div_iff_of_pos_right ha).mpr (by
        rw [hAffine t ht]
        linarith only [mul_neg_of_neg_of_pos hβR (sub_pos.mpr ht.1)])).trans_le hhi
    have hroot : 2 ≤ mainResidual t/a := hg2.trans h1.le
    have htop : mainResidual t/a ≤ 5 := h2.le.trans hg5
    have htab : upperRoot H248Numerators (mainResidual t/a) = floorValue H248Numerators i := by
      unfold upperRoot
      rw [max_eq_right hroot]
      exact upperFloor_eq_floorValue_on_open_cell H248Numerators i
        ⟨by linarith only [hroot],htop⟩ ⟨h1,h2⟩
    rw [mainCorrection,htab,floorValue,hn,branchWeight,hAffine t ht]
  have hR : 1 ≤ cellRatio α β l u := by
    unfold cellRatio
    apply (le_div_iff₀ (mul_pos hl hRu)).mpr
    nlinarith only [mul_nonneg hα.le (sub_nonneg.mpr hlu.le)]
  have hcast : (cellRatio α β l u:ℝ) =
      (u:ℝ)*((α:ℝ)+(β:ℝ)*(l:ℝ))/((l:ℝ)*((α:ℝ)+(β:ℝ)*(u:ℝ))) := by
    unfold cellRatio
    push_cast
    rfl
  have hlog := (log_bounds 5 (cellRatio α β l u+1) (by linarith)).1
  push_cast at hlog
  have hlog' : (logLower 5 (cellRatio α β l u+1):ℝ) ≤ Real.log (cellRatio α β l u:ℝ) := by
    simpa only [show (cellRatio α β l u:ℝ)+1-1 = (cellRatio α β l u:ℝ) by ring] using hlog
  have hfac : 0 ≤ ((n:ℝ)/2^80)*(4/(α:ℝ)) := by
    have hnR : (0:ℝ) ≤ n := by exact_mod_cast hn0
    positivity
  have heq : (∫ t in (l:ℝ)..(u:ℝ), mainCorrection t) =
      ((n:ℝ)/2^80)*(4/(α:ℝ))*Real.log (cellRatio α β l u:ℝ) := by
    calc
      _ = ∫ t in Ioo (l:ℝ) (u:ℝ), mainCorrection t := by
        rw [intervalIntegral.integral_of_le hluR.le, integral_Ioc_eq_integral_Ioo]
      _ = ∫ t in Ioo (l:ℝ) (u:ℝ), ((n:ℝ)/2^80)*(4/(((α:ℝ)+(β:ℝ)*t)*t)) :=
        setIntegral_congr_fun measurableSet_Ioo hpoint
      _ = ((n:ℝ)/2^80)*(∫ t in (l:ℝ)..(u:ℝ), 4/(((α:ℝ)+(β:ℝ)*t)*t)) := by
        rw [integral_const_mul,intervalIntegral.integral_of_le hluR.le,integral_Ioc_eq_integral_Ioo]
      _ = _ := by
        rw [affine_weight_interval_integral_log_ratio hαR hlR hluR.le hRlR hRuR,hcast]
        ring
  rw [heq]
  have hc : (B:ℝ) ≤ (cellLower α β l u n:ℝ) := by exact_mod_cast hcert
  apply hc.trans
  simp only [cellLower,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hlog' hfac

private theorem above_five_zero :
    (∫ t in a..(83/500:ℝ), mainCorrection t) = 0 := by
  have hle : a ≤ (83/500:ℝ) := by norm_num [a]
  rw [intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo]
  have hzero : ∀ t ∈ Ioo a (83/500:ℝ), mainCorrection t = 0 := by
    intro t ht
    have hμ : t ≤ VariableEnvelope.mu := ht.2.le.trans (by norm_num [VariableEnvelope.mu])
    have hq : 5 < mainResidual t/a := by
      rw [mainResidual_eq_A_branch t hμ]
      apply (lt_div_iff₀ (by norm_num [a] : 0 < a)).2
      norm_num [a]
      linarith only [ht.2]
    unfold mainCorrection upperRoot
    rw [max_eq_right (by linarith only [hq] : 2 ≤ mainResidual t/a)]
    rw [upperFloor_outside H248Numerators (fun h => (not_le_of_gt hq) h.2),zero_mul]
  calc
    _ = ∫ t in Ioo a (83/500:ℝ), (0:ℝ) := setIntegral_congr_fun measurableSet_Ioo hzero
    _ = 0 := by simp


set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem cell00 :
    (256392898:ℝ)/10^13 ≤ ∫ t in (83/500:ℝ)..(21167/125000:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (83/500:ℚ) (21167/125000:ℚ) (256392898/10^13:ℚ) (199:Fin 200) 162078112156005595464
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell01 :
    (266486360:ℝ)/10^13 ≤ ∫ t in (21167/125000:ℝ)..(2698/15625:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (21167/125000:ℚ) (2698/15625:ℚ) (266486360/10^13:ℚ) (198:Fin 200) 171121979252360131763
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell02 :
    (276988110:ℝ)/10^13 ≤ ∫ t in (2698/15625:ℝ)..(22001/125000:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (2698/15625:ℚ) (22001/125000:ℚ) (276988110/10^13:ℚ) (197:Fin 200) 180605924963032151314
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell03 :
    (287895406:ℝ)/10^13 ≤ ∫ t in (22001/125000:ℝ)..(11209/62500:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (22001/125000:ℚ) (11209/62500:ℚ) (287895406/10^13:ℚ) (196:Fin 200) 190537075954701943561
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell04 :
    (299206250:ℝ)/10^13 ≤ ∫ t in (11209/62500:ℝ)..(4567/25000:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (11209/62500:ℚ) (4567/25000:ℚ) (299206250/10^13:ℚ) (195:Fin 200) 200922704088901594249
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell05 :
    (310919333:ℝ)/10^13 ≤ ∫ t in (4567/25000:ℝ)..(5813/31250:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (4567/25000:ℚ) (5813/31250:ℚ) (310919333/10^13:ℚ) (194:Fin 200) 211770230141788731500
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell06 :
    (323033993:ℝ)/10^13 ≤ ∫ t in (5813/31250:ℝ)..(23669/125000:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (5813/31250:ℚ) (23669/125000:ℚ) (323033993/10^13:ℚ) (193:Fin 200) 223087227640242794711
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell07 :
    (335572260:ℝ)/10^13 ≤ ∫ t in (23669/125000:ℝ)..(12043/62500:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (23669/125000:ℚ) (12043/62500:ℚ) (335572260/10^13:ℚ) (192:Fin 200) 234896883944322260074
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell08 :
    (274578496:ℝ)/10^13 ≤ ∫ t in (12043/62500:ℝ)..(25/128:ℝ), mainCorrection t := by
  have h := main_cell_lower (1/2:ℚ) (-1/2:ℚ) (12043/62500:ℚ) (25/128:ℚ) (274578496/10^13:ℚ) (191:Fin 200) 247207358947582050773
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_A_branch t (ht.2.le.trans (by norm_num [VariableEnvelope.mu])))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell09 :
    (14812665:ℝ)/10^13 ≤ ∫ t in (25/128:ℝ)..(488637/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (25/128:ℚ) (488637/2500000:ℚ) (14812665/10^13:ℚ) (191:Fin 200) 247207358947582050773
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((25/128:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell10 :
    (73086513:ℝ)/10^13 ≤ ∫ t in (488637/2500000:ℝ)..(98061/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (488637/2500000:ℚ) (98061/500000:ℚ) (73086513/10^13:ℚ) (190:Fin 200) 260026983284435066307
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((488637/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell11 :
    (76894038:ℝ)/10^13 ≤ ∫ t in (98061/500000:ℝ)..(491973/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (98061/500000:ℚ) (491973/2500000:ℚ) (76894038/10^13:ℚ) (189:Fin 200) 273364262829807592368
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((98061/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell12 :
    (80857856:ℝ)/10^13 ≤ ∫ t in (491973/2500000:ℝ)..(493641/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (491973/2500000:ℚ) (493641/2500000:ℚ) (80857856/10^13:ℚ) (188:Fin 200) 287227883343694229624
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((491973/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell13 :
    (85012813:ℝ)/10^13 ≤ ∫ t in (493641/2500000:ℝ)..(495309/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (493641/2500000:ℚ) (495309/2500000:ℚ) (85012813/10^13:ℚ) (187:Fin 200) 301739012164092760431
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((493641/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell14 :
    (89362859:ℝ)/10^13 ≤ ∫ t in (495309/2500000:ℝ)..(496977/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (495309/2500000:ℚ) (496977/2500000:ℚ) (89362859/10^13:ℚ) (186:Fin 200) 316908722340977763335
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((495309/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell15 :
    (93912058:ℝ)/10^13 ≤ ∫ t in (496977/2500000:ℝ)..(99729/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (496977/2500000:ℚ) (99729/500000:ℚ) (93912058/10^13:ℚ) (185:Fin 200) 332748325970118161912
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((496977/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell16 :
    (98664590:ℝ)/10^13 ≤ ∫ t in (99729/500000:ℝ)..(500313/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (99729/500000:ℚ) (500313/2500000:ℚ) (98664590/10^13:ℚ) (184:Fin 200) 349269380694016737217
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((99729/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell17 :
    (103624757:ℝ)/10^13 ≤ ∫ t in (500313/2500000:ℝ)..(501981/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (500313/2500000:ℚ) (501981/2500000:ℚ) (103624757/10^13:ℚ) (183:Fin 200) 366483696418987155200
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((500313/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell18 :
    (108844567:ℝ)/10^13 ≤ ∫ t in (501981/2500000:ℝ)..(503649/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (501981/2500000:ℚ) (503649/2500000:ℚ) (108844567/10^13:ℚ) (182:Fin 200) 384571458770522020632
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((501981/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell19 :
    (114329599:ℝ)/10^13 ≤ ∫ t in (503649/2500000:ℝ)..(505317/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (503649/2500000:ℚ) (505317/2500000:ℚ) (114329599/10^13:ℚ) (181:Fin 200) 403548111835315239727
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((503649/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell20 :
    (120085596:ℝ)/10^13 ≤ ∫ t in (505317/2500000:ℝ)..(101397/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (505317/2500000:ℚ) (101397/500000:ℚ) (120085596/10^13:ℚ) (180:Fin 200) 423429444099794508516
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((505317/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell21 :
    (126123023:ℝ)/10^13 ≤ ∫ t in (101397/500000:ℝ)..(508653/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (101397/500000:ℚ) (508653/2500000:ℚ) (126123023/10^13:ℚ) (179:Fin 200) 444247621082435863155
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((101397/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell22 :
    (132448069:ℝ)/10^13 ≤ ∫ t in (508653/2500000:ℝ)..(510321/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (508653/2500000:ℚ) (510321/2500000:ℚ) (132448069/10^13:ℚ) (178:Fin 200) 466019451428082902927
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((508653/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell23 :
    (139113522:ℝ)/10^13 ≤ ∫ t in (510321/2500000:ℝ)..(511989/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (510321/2500000:ℚ) (511989/2500000:ℚ) (139113522/10^13:ℚ) (177:Fin 200) 488925240495735830158
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((510321/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell24 :
    (146126994:ℝ)/10^13 ≤ ∫ t in (511989/2500000:ℝ)..(513657/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (511989/2500000:ℚ) (513657/2500000:ℚ) (146126994/10^13:ℚ) (176:Fin 200) 512985685189891818316
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((511989/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell25 :
    (153507794:ℝ)/10^13 ≤ ∫ t in (513657/2500000:ℝ)..(20613/100000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (513657/2500000:ℚ) (20613/100000:ℚ) (153507794/10^13:ℚ) (175:Fin 200) 538262159524913822230
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((513657/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell26 :
    (161264266:ℝ)/10^13 ≤ ∫ t in (20613/100000:ℝ)..(516993/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (20613/100000:ℚ) (516993/2500000:ℚ) (161264266/10^13:ℚ) (174:Fin 200) 564777105440507600557
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((20613/100000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell27 :
    (169425701:ℝ)/10^13 ≤ ∫ t in (516993/2500000:ℝ)..(518661/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (516993/2500000:ℚ) (518661/2500000:ℚ) (169425701/10^13:ℚ) (173:Fin 200) 592625854898264828812
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((516993/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell28 :
    (178019042:ℝ)/10^13 ≤ ∫ t in (518661/2500000:ℝ)..(520329/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (518661/2500000:ℚ) (520329/2500000:ℚ) (178019042/10^13:ℚ) (172:Fin 200) 621894802813532547326
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((518661/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell29 :
    (187059987:ℝ)/10^13 ≤ ∫ t in (520329/2500000:ℝ)..(521997/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (520329/2500000:ℚ) (521997/2500000:ℚ) (187059987/10^13:ℚ) (171:Fin 200) 652630376501296564103
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((520329/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell30 :
    (196559035:ℝ)/10^13 ≤ ∫ t in (521997/2500000:ℝ)..(104733/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (521997/2500000:ℚ) (104733/500000:ℚ) (196559035/10^13:ℚ) (170:Fin 200) 684860328768239557611
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((521997/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell31 :
    (206549679:ℝ)/10^13 ≤ ∫ t in (104733/500000:ℝ)..(525333/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (104733/500000:ℚ) (525333/2500000:ℚ) (206549679/10^13:ℚ) (169:Fin 200) 718691954885055978317
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((104733/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell32 :
    (217043631:ℝ)/10^13 ≤ ∫ t in (525333/2500000:ℝ)..(527001/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (525333/2500000:ℚ) (527001/2500000:ℚ) (217043631/10^13:ℚ) (168:Fin 200) 754155946232420066350
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((525333/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell33 :
    (228073717:ℝ)/10^13 ≤ ∫ t in (527001/2500000:ℝ)..(528669/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (527001/2500000:ℚ) (528669/2500000:ℚ) (228073717/10^13:ℚ) (167:Fin 200) 791355724451861221437
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((527001/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell34 :
    (239652913:ℝ)/10^13 ≤ ∫ t in (528669/2500000:ℝ)..(530337/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (528669/2500000:ℚ) (530337/2500000:ℚ) (239652913/10^13:ℚ) (166:Fin 200) 830324964359552116357
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((528669/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell35 :
    (251813649:ℝ)/10^13 ≤ ∫ t in (530337/2500000:ℝ)..(106401/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (530337/2500000:ℚ) (106401/500000:ℚ) (251813649/10^13:ℚ) (165:Fin 200) 871164062546647544237
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((530337/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell36 :
    (264570219:ℝ)/10^13 ≤ ∫ t in (106401/500000:ℝ)..(533673/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (106401/500000:ℚ) (533673/2500000:ℚ) (264570219/10^13:ℚ) (164:Fin 200) 913909741913268578842
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((106401/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell37 :
    (277954570:ℝ)/10^13 ≤ ∫ t in (533673/2500000:ℝ)..(535341/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (533673/2500000:ℚ) (535341/2500000:ℚ) (277954570/10^13:ℚ) (163:Fin 200) 958658970204575572727
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((533673/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell38 :
    (291990238:ℝ)/10^13 ≤ ∫ t in (535341/2500000:ℝ)..(537009/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (535341/2500000:ℚ) (537009/2500000:ℚ) (291990238/10^13:ℚ) (162:Fin 200) 1005478682872719742522
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((535341/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell39 :
    (306701439:ℝ)/10^13 ≤ ∫ t in (537009/2500000:ℝ)..(538677/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (537009/2500000:ℚ) (538677/2500000:ℚ) (306701439/10^13:ℚ) (161:Fin 200) 1054437254030701062031
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((537009/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell40 :
    (322105280:ℝ)/10^13 ≤ ∫ t in (538677/2500000:ℝ)..(108069/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (538677/2500000:ℚ) (108069/500000:ℚ) (322105280/10^13:ℚ) (160:Fin 200) 1105577724332537543192
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((538677/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell41 :
    (338234953:ℝ)/10^13 ≤ ∫ t in (108069/500000:ℝ)..(542013/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (108069/500000:ℚ) (542013/2500000:ℚ) (338234953/10^13:ℚ) (159:Fin 200) 1158997436013436936784
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((108069/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell42 :
    (355109114:ℝ)/10^13 ≤ ∫ t in (542013/2500000:ℝ)..(543681/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (542013/2500000:ℚ) (543681/2500000:ℚ) (355109114/10^13:ℚ) (158:Fin 200) 1214742823637995567811
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((542013/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell43 :
    (372759763:ℝ)/10^13 ≤ ∫ t in (543681/2500000:ℝ)..(545349/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (543681/2500000:ℚ) (545349/2500000:ℚ) (372759763/10^13:ℚ) (157:Fin 200) 1272904999221914817203
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((543681/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell44 :
    (391207150:ℝ)/10^13 ≤ ∫ t in (545349/2500000:ℝ)..(547017/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (545349/2500000:ℚ) (547017/2500000:ℚ) (391207150/10^13:ℚ) (156:Fin 200) 1333533806464404984520
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((545349/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell45 :
    (410482125:ℝ)/10^13 ≤ ∫ t in (547017/2500000:ℝ)..(109737/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (547017/2500000:ℚ) (109737/500000:ℚ) (410482125/10^13:ℚ) (155:Fin 200) 1396714173927215945235
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((547017/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell46 :
    (430611396:ℝ)/10^13 ≤ ∫ t in (109737/500000:ℝ)..(550353/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (109737/500000:ℚ) (550353/2500000:ℚ) (430611396/10^13:ℚ) (154:Fin 200) 1462515726086083621121
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((109737/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell47 :
    (451619308:ℝ)/10^13 ≤ ∫ t in (550353/2500000:ℝ)..(552021/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (550353/2500000:ℚ) (552021/2500000:ℚ) (451619308/10^13:ℚ) (153:Fin 200) 1530998887544764511274
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((550353/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell48 :
    (473533476:ℝ)/10^13 ≤ ∫ t in (552021/2500000:ℝ)..(553689/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (552021/2500000:ℚ) (553689/2500000:ℚ) (473533476/10^13:ℚ) (152:Fin 200) 1602234004899363204998
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((552021/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell49 :
    (496378383:ℝ)/10^13 ≤ ∫ t in (553689/2500000:ℝ)..(555357/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (553689/2500000:ℚ) (555357/2500000:ℚ) (496378383/10^13:ℚ) (151:Fin 200) 1676279594430804169129
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((553689/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell50 :
    (520180579:ℝ)/10^13 ≤ ∫ t in (555357/2500000:ℝ)..(22281/100000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (555357/2500000:ℚ) (22281/100000:ℚ) (520180579/10^13:ℚ) (150:Fin 200) 1753199933214189318709
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((555357/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell51 :
    (544966276:ℝ)/10^13 ≤ ∫ t in (22281/100000:ℝ)..(558693/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (22281/100000:ℚ) (558693/2500000:ℚ) (544966276/10^13:ℚ) (149:Fin 200) 1833056888127515429097
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((22281/100000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell52 :
    (570762584:ℝ)/10^13 ≤ ∫ t in (558693/2500000:ℝ)..(560361/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (558693/2500000:ℚ) (560361/2500000:ℚ) (570762584/10^13:ℚ) (148:Fin 200) 1915914041622659583802
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((558693/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell53 :
    (597597547:ℝ)/10^13 ≤ ∫ t in (560361/2500000:ℝ)..(562029/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (560361/2500000:ℚ) (562029/2500000:ℚ) (597597547/10^13:ℚ) (147:Fin 200) 2001836752327456348714
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((560361/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell54 :
    (625500178:ℝ)/10^13 ≤ ∫ t in (562029/2500000:ℝ)..(563697/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (562029/2500000:ℚ) (563697/2500000:ℚ) (625500178/10^13:ℚ) (146:Fin 200) 2090892218290495151885
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((562029/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell55 :
    (654500499:ℝ)/10^13 ≤ ∫ t in (563697/2500000:ℝ)..(113073/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (563697/2500000:ℚ) (113073/500000:ℚ) (654500499/10^13:ℚ) (145:Fin 200) 2183149543007254889029
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((563697/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell56 :
    (684629581:ℝ)/10^13 ≤ ∫ t in (113073/500000:ℝ)..(567033/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (113073/500000:ℚ) (567033/2500000:ℚ) (684629581/10^13:ℚ) (144:Fin 200) 2278679804374763824534
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((113073/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell57 :
    (715919587:ℝ)/10^13 ≤ ∫ t in (567033/2500000:ℝ)..(568701/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (567033/2500000:ℚ) (568701/2500000:ℚ) (715919587/10^13:ℚ) (143:Fin 200) 2377556126731158831696
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((567033/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell58 :
    (748403814:ℝ)/10^13 ≤ ∫ t in (568701/2500000:ℝ)..(570369/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (568701/2500000:ℚ) (570369/2500000:ℚ) (748403814/10^13:ℚ) (142:Fin 200) 2479853756146369450561
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((568701/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell59 :
    (782116745:ℝ)/10^13 ≤ ∫ t in (570369/2500000:ℝ)..(572037/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (570369/2500000:ℚ) (572037/2500000:ℚ) (782116745/10^13:ℚ) (141:Fin 200) 2585650139140724380353
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((570369/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell60 :
    (817094091:ℝ)/10^13 ≤ ∫ t in (572037/2500000:ℝ)..(114741/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (572037/2500000:ℚ) (114741/500000:ℚ) (817094091/10^13:ℚ) (140:Fin 200) 2695025005019631308143
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((572037/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell61 :
    (853372849:ℝ)/10^13 ≤ ∫ t in (114741/500000:ℝ)..(575373/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (114741/500000:ℚ) (575373/2500000:ℚ) (853372849/10^13:ℚ) (139:Fin 200) 2808060452024681597011
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((114741/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell62 :
    (890991348:ℝ)/10^13 ≤ ∫ t in (575373/2500000:ℝ)..(577041/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (575373/2500000:ℚ) (577041/2500000:ℚ) (890991348/10^13:ℚ) (138:Fin 200) 2924841037514651869055
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((575373/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell63 :
    (929989316:ℝ)/10^13 ≤ ∫ t in (577041/2500000:ℝ)..(578709/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (577041/2500000:ℚ) (578709/2500000:ℚ) (929989316/10^13:ℚ) (137:Fin 200) 3045453872403994525367
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((577041/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell64 :
    (970407928:ℝ)/10^13 ≤ ∫ t in (578709/2500000:ℝ)..(580377/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (578709/2500000:ℚ) (580377/2500000:ℚ) (970407928/10^13:ℚ) (136:Fin 200) 3169988720101616171104
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((578709/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell65 :
    (1012289876:ℝ)/10^13 ≤ ∫ t in (580377/2500000:ℝ)..(116409/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (580377/2500000:ℚ) (116409/500000:ℚ) (1012289876/10^13:ℚ) (135:Fin 200) 3298538100209132868502
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((580377/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell66 :
    (1055679433:ℝ)/10^13 ≤ ∫ t in (116409/500000:ℝ)..(583713/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (116409/500000:ℚ) (583713/2500000:ℚ) (1055679433/10^13:ℚ) (134:Fin 200) 3431197397255469888877
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((116409/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell67 :
    (1100622519:ℝ)/10^13 ≤ ∫ t in (583713/2500000:ℝ)..(585381/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (583713/2500000:ℚ) (585381/2500000:ℚ) (1100622519/10^13:ℚ) (133:Fin 200) 3568064974763757687965
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((583713/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell68 :
    (1147166777:ℝ)/10^13 ≤ ∫ t in (585381/2500000:ℝ)..(587049/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (585381/2500000:ℚ) (587049/2500000:ℚ) (1147166777/10^13:ℚ) (132:Fin 200) 3709242294967093675432
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((585381/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell69 :
    (1195361646:ℝ)/10^13 ≤ ∫ t in (587049/2500000:ℝ)..(588717/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (587049/2500000:ℚ) (588717/2500000:ℚ) (1195361646/10^13:ℚ) (131:Fin 200) 3854834044512032839549
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((587049/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell70 :
    (957533559:ℝ)/10^13 ≤ ∫ t in (588717/2500000:ℝ)..(59/250:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (588717/2500000:ℚ) (59/250:ℚ) (957533559/10^13:ℚ) (130:Fin 200) 4004948266512796200686
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((588717/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell71 :
    (287724884:ℝ)/10^13 ≤ ∫ t in (59/250:ℝ)..(118077/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (59/250:ℚ) (118077/500000:ℚ) (287724884/10^13:ℚ) (130:Fin 200) 4004948266512796200686
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((59/250:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell72 :
    (1296910450:ℝ)/10^13 ≤ ∫ t in (118077/500000:ℝ)..(592053/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (118077/500000:ℚ) (592053/2500000:ℚ) (1296910450/10^13:ℚ) (129:Fin 200) 4159696499345317879532
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((118077/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell73 :
    (1350372997:ℝ)/10^13 ≤ ∫ t in (592053/2500000:ℝ)..(593721/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (592053/2500000:ℚ) (593721/2500000:ℚ) (1350372997/10^13:ℚ) (128:Fin 200) 4319193922598581458510
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((592053/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell74 :
    (1405703561:ℝ)/10^13 ≤ ∫ t in (593721/2500000:ℝ)..(595389/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (593721/2500000:ℚ) (595389/2500000:ℚ) (1405703561/10^13:ℚ) (127:Fin 200) 4483559510631437445712
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((593721/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell75 :
    (1462961862:ℝ)/10^13 ≤ ∫ t in (595389/2500000:ℝ)..(597057/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (595389/2500000:ℚ) (597057/2500000:ℚ) (1462961862/10^13:ℚ) (126:Fin 200) 4652916194216482738252
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((595389/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell76 :
    (1522209969:ℝ)/10^13 ≤ ∫ t in (597057/2500000:ℝ)..(23949/100000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (597057/2500000:ℚ) (23949/100000:ℚ) (1522209969/10^13:ℚ) (125:Fin 200) 4827391030788883243848
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((597057/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell77 :
    (1583512410:ℝ)/10^13 ≤ ∫ t in (23949/100000:ℝ)..(600393/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (23949/100000:ℚ) (600393/2500000:ℚ) (1583512410/10^13:ℚ) (124:Fin 200) 5007115383857525321012
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((23949/100000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell78 :
    (1646936288:ℝ)/10^13 ≤ ∫ t in (600393/2500000:ℝ)..(602061/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (600393/2500000:ℚ) (602061/2500000:ℚ) (1646936288/10^13:ℚ) (123:Fin 200) 5192225112178917174868
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((600393/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell79 :
    (1712551404:ℝ)/10^13 ≤ ∫ t in (602061/2500000:ℝ)..(603729/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (602061/2500000:ℚ) (603729/2500000:ℚ) (1712551404/10^13:ℚ) (122:Fin 200) 5382860769341192572631
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((602061/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell80 :
    (1780430387:ℝ)/10^13 ≤ ∫ t in (603729/2500000:ℝ)..(605397/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (603729/2500000:ℚ) (605397/2500000:ℚ) (1780430387/10^13:ℚ) (121:Fin 200) 5579167814456804040476
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((603729/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell81 :
    (1850648832:ℝ)/10^13 ≤ ∫ t in (605397/2500000:ℝ)..(121413/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (605397/2500000:ℚ) (121413/500000:ℚ) (1850648832/10^13:ℚ) (120:Fin 200) 5781296834718487679436
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((605397/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell82 :
    (1923285446:ℝ)/10^13 ≤ ∫ t in (121413/500000:ℝ)..(608733/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (121413/500000:ℚ) (608733/2500000:ℚ) (1923285446/10^13:ℚ) (119:Fin 200) 5989403780634348887652
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((121413/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell83 :
    (1998422201:ℝ)/10^13 ≤ ∫ t in (608733/2500000:ℝ)..(610401/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (608733/2500000:ℚ) (610401/2500000:ℚ) (1998422201/10^13:ℚ) (118:Fin 200) 6203650214825032584385
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((608733/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell84 :
    (2076144498:ℝ)/10^13 ≤ ∫ t in (610401/2500000:ℝ)..(612069/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (610401/2500000:ℚ) (612069/2500000:ℚ) (2076144498/10^13:ℚ) (117:Fin 200) 6424203575339549741990
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((610401/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell85 :
    (2156541341:ℝ)/10^13 ≤ ∫ t in (612069/2500000:ℝ)..(613737/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (612069/2500000:ℚ) (613737/2500000:ℚ) (2156541341/10^13:ℚ) (116:Fin 200) 6651237454527162789358
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((612069/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell86 :
    (2239705517:ℝ)/10^13 ≤ ∫ t in (613737/2500000:ℝ)..(123081/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (613737/2500000:ℚ) (123081/500000:ℚ) (2239705517/10^13:ℚ) (115:Fin 200) 6884931894591608044155
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((613737/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell87 :
    (2325733799:ℝ)/10^13 ≤ ∫ t in (123081/500000:ℝ)..(617073/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (123081/500000:ℚ) (617073/2500000:ℚ) (2325733799/10^13:ℚ) (114:Fin 200) 7125473701051783334790
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((123081/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell88 :
    (2414727144:ℝ)/10^13 ≤ ∫ t in (617073/2500000:ℝ)..(618741/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (617073/2500000:ℚ) (618741/2500000:ℚ) (2414727144/10^13:ℚ) (113:Fin 200) 7373056775440906108621
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((617073/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell89 :
    (2506790922:ℝ)/10^13 ≤ ∫ t in (618741/2500000:ℝ)..(620409/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (618741/2500000:ℚ) (620409/2500000:ℚ) (2506790922/10^13:ℚ) (112:Fin 200) 7627882468695245961500
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((618741/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell90 :
    (2602035142:ℝ)/10^13 ≤ ∫ t in (620409/2500000:ℝ)..(622077/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (620409/2500000:ℚ) (622077/2500000:ℚ) (2602035142/10^13:ℚ) (111:Fin 200) 7890159956815213305548
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((620409/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell91 :
    (2700574709:ℝ)/10^13 ≤ ∫ t in (622077/2500000:ℝ)..(124749/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (622077/2500000:ℚ) (124749/500000:ℚ) (2700574709/10^13:ℚ) (110:Fin 200) 8160106640527389054497
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((622077/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell92 :
    (2802529686:ℝ)/10^13 ≤ ∫ t in (124749/500000:ℝ)..(625413/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (124749/500000:ℚ) (625413/2500000:ℚ) (2802529686/10^13:ℚ) (109:Fin 200) 8437948570837773326071
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((124749/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell93 :
    (2908025575:ℝ)/10^13 ≤ ∫ t in (625413/2500000:ℝ)..(627081/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (625413/2500000:ℚ) (627081/2500000:ℚ) (2908025575/10^13:ℚ) (108:Fin 200) 8723920902546132170756
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((625413/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell94 :
    (3017193626:ℝ)/10^13 ≤ ∫ t in (627081/2500000:ℝ)..(628749/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (627081/2500000:ℚ) (628749/2500000:ℚ) (3017193626/10^13:ℚ) (107:Fin 200) 9018268377991142852039
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((627081/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell95 :
    (3130171155:ℝ)/10^13 ≤ ∫ t in (628749/2500000:ℝ)..(630417/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (628749/2500000:ℚ) (630417/2500000:ℚ) (3130171155/10^13:ℚ) (106:Fin 200) 9321245843518736437131
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((628749/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell96 :
    (3247101890:ℝ)/10^13 ≤ ∫ t in (630417/2500000:ℝ)..(126417/500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (630417/2500000:ℚ) (126417/500000:ℚ) (3247101890/10^13:ℚ) (105:Fin 200) 9633118801414669264929
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((630417/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell97 :
    (3368136339:ℝ)/10^13 ≤ ∫ t in (126417/500000:ℝ)..(633753/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (126417/500000:ℚ) (633753/2500000:ℚ) (3368136339/10^13:ℚ) (104:Fin 200) 9954164000320450822109
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((126417/500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell98 :
    (3493432190:ℝ)/10^13 ≤ ∫ t in (633753/2500000:ℝ)..(635421/2500000:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (633753/2500000:ℚ) (635421/2500000:ℚ) (3493432190/10^13:ℚ) (103:Fin 200) 10284670067463396451008
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((633753/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell99 :
    (1605014998:ℝ)/10^13 ≤ ∫ t in (635421/2500000:ℝ)..(57/224:ℝ), mainCorrection t := by
  have h := main_cell_lower (57/64:ℚ) (-5/2:ℚ) (635421/2500000:ℚ) (57/224:ℚ) (1605014998/10^13:ℚ) (102:Fin 200) 10624938186381492828769
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro t ht; push_cast; exact mainResidual_eq_C_branch t ((by norm_num [VariableEnvelope.mu] : VariableEnvelope.mu ≤ ((635421/2500000:ℚ):ℝ)).trans ht.1.le))
    (by norm_num [a,floorGrid]) (by norm_num [a,floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem group00_02 :
    (522879258:ℝ)/10^13 ≤ ∫ t in (83/500:ℝ)..(2698/15625:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (83/500) (21167/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (21167/125000) (2698/15625) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell00,cell01]

private theorem group02_04 :
    (564883516:ℝ)/10^13 ≤ ∫ t in (2698/15625:ℝ)..(11209/62500:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (2698/15625) (22001/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (22001/125000) (11209/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell02,cell03]

private theorem group00_04 :
    (1087762774:ℝ)/10^13 ≤ ∫ t in (83/500:ℝ)..(11209/62500:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (83/500) (2698/15625) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (2698/15625) (11209/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_02,group02_04]

private theorem group04_06 :
    (610125583:ℝ)/10^13 ≤ ∫ t in (11209/62500:ℝ)..(5813/31250:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (11209/62500) (4567/25000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (4567/25000) (5813/31250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell04,cell05]

private theorem group06_08 :
    (658606253:ℝ)/10^13 ≤ ∫ t in (5813/31250:ℝ)..(12043/62500:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (5813/31250) (23669/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (23669/125000) (12043/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell06,cell07]

private theorem group04_08 :
    (1268731836:ℝ)/10^13 ≤ ∫ t in (11209/62500:ℝ)..(12043/62500:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (11209/62500) (5813/31250) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (5813/31250) (12043/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group04_06,group06_08]

private theorem group00_08 :
    (2356494610:ℝ)/10^13 ≤ ∫ t in (83/500:ℝ)..(12043/62500:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (83/500) (11209/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (11209/62500) (12043/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_04,group04_08]

private theorem group08_10 :
    (289391161:ℝ)/10^13 ≤ ∫ t in (12043/62500:ℝ)..(488637/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (12043/62500) (25/128) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (25/128) (488637/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell08,cell09]

private theorem group10_12 :
    (149980551:ℝ)/10^13 ≤ ∫ t in (488637/2500000:ℝ)..(491973/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (488637/2500000) (98061/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (98061/500000) (491973/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell10,cell11]

private theorem group08_12 :
    (439371712:ℝ)/10^13 ≤ ∫ t in (12043/62500:ℝ)..(491973/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (12043/62500) (488637/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (488637/2500000) (491973/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group08_10,group10_12]

private theorem group12_14 :
    (165870669:ℝ)/10^13 ≤ ∫ t in (491973/2500000:ℝ)..(495309/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (491973/2500000) (493641/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (493641/2500000) (495309/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell12,cell13]

private theorem group15_17 :
    (192576648:ℝ)/10^13 ≤ ∫ t in (496977/2500000:ℝ)..(500313/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (496977/2500000) (99729/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (99729/500000) (500313/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell15,cell16]

private theorem group14_17 :
    (281939507:ℝ)/10^13 ≤ ∫ t in (495309/2500000:ℝ)..(500313/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (495309/2500000) (496977/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (496977/2500000) (500313/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell14,group15_17]

private theorem group12_17 :
    (447810176:ℝ)/10^13 ≤ ∫ t in (491973/2500000:ℝ)..(500313/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (491973/2500000) (495309/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (495309/2500000) (500313/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group12_14,group14_17]

private theorem group08_17 :
    (887181888:ℝ)/10^13 ≤ ∫ t in (12043/62500:ℝ)..(500313/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (12043/62500) (491973/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (491973/2500000) (500313/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group08_12,group12_17]

private theorem group00_17 :
    (3243676498:ℝ)/10^13 ≤ ∫ t in (83/500:ℝ)..(500313/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (83/500) (12043/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (12043/62500) (500313/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_08,group08_17]

private theorem group17_19 :
    (212469324:ℝ)/10^13 ≤ ∫ t in (500313/2500000:ℝ)..(503649/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (500313/2500000) (501981/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (501981/2500000) (503649/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell17,cell18]

private theorem group19_21 :
    (234415195:ℝ)/10^13 ≤ ∫ t in (503649/2500000:ℝ)..(101397/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (503649/2500000) (505317/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (505317/2500000) (101397/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell19,cell20]

private theorem group17_21 :
    (446884519:ℝ)/10^13 ≤ ∫ t in (500313/2500000:ℝ)..(101397/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (500313/2500000) (503649/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (503649/2500000) (101397/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group17_19,group19_21]

private theorem group21_23 :
    (258571092:ℝ)/10^13 ≤ ∫ t in (101397/500000:ℝ)..(510321/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (101397/500000) (508653/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (508653/2500000) (510321/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell21,cell22]

private theorem group24_26 :
    (299634788:ℝ)/10^13 ≤ ∫ t in (511989/2500000:ℝ)..(20613/100000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (511989/2500000) (513657/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (513657/2500000) (20613/100000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell24,cell25]

private theorem group23_26 :
    (438748310:ℝ)/10^13 ≤ ∫ t in (510321/2500000:ℝ)..(20613/100000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (510321/2500000) (511989/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (511989/2500000) (20613/100000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell23,group24_26]

private theorem group21_26 :
    (697319402:ℝ)/10^13 ≤ ∫ t in (101397/500000:ℝ)..(20613/100000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (101397/500000) (510321/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (510321/2500000) (20613/100000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group21_23,group23_26]

private theorem group17_26 :
    (1144203921:ℝ)/10^13 ≤ ∫ t in (500313/2500000:ℝ)..(20613/100000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (500313/2500000) (101397/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (101397/500000) (20613/100000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group17_21,group21_26]

private theorem group26_28 :
    (330689967:ℝ)/10^13 ≤ ∫ t in (20613/100000:ℝ)..(518661/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (20613/100000) (516993/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (516993/2500000) (518661/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell26,cell27]

private theorem group28_30 :
    (365079029:ℝ)/10^13 ≤ ∫ t in (518661/2500000:ℝ)..(521997/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (518661/2500000) (520329/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (520329/2500000) (521997/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell28,cell29]

private theorem group26_30 :
    (695768996:ℝ)/10^13 ≤ ∫ t in (20613/100000:ℝ)..(521997/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (20613/100000) (518661/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (518661/2500000) (521997/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group26_28,group28_30]

private theorem group30_32 :
    (403108714:ℝ)/10^13 ≤ ∫ t in (521997/2500000:ℝ)..(525333/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (521997/2500000) (104733/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (104733/500000) (525333/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell30,cell31]

private theorem group33_35 :
    (467726630:ℝ)/10^13 ≤ ∫ t in (527001/2500000:ℝ)..(530337/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (527001/2500000) (528669/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (528669/2500000) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell33,cell34]

private theorem group32_35 :
    (684770261:ℝ)/10^13 ≤ ∫ t in (525333/2500000:ℝ)..(530337/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (525333/2500000) (527001/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (527001/2500000) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell32,group33_35]

private theorem group30_35 :
    (1087878975:ℝ)/10^13 ≤ ∫ t in (521997/2500000:ℝ)..(530337/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (521997/2500000) (525333/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (525333/2500000) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group30_32,group32_35]

private theorem group26_35 :
    (1783647971:ℝ)/10^13 ≤ ∫ t in (20613/100000:ℝ)..(530337/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (20613/100000) (521997/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (521997/2500000) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group26_30,group30_35]

private theorem group17_35 :
    (2927851892:ℝ)/10^13 ≤ ∫ t in (500313/2500000:ℝ)..(530337/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (500313/2500000) (20613/100000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (20613/100000) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group17_26,group26_35]

private theorem group00_35 :
    (6171528390:ℝ)/10^13 ≤ ∫ t in (83/500:ℝ)..(530337/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (83/500) (500313/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (500313/2500000) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_17,group17_35]

private theorem group35_37 :
    (516383868:ℝ)/10^13 ≤ ∫ t in (530337/2500000:ℝ)..(533673/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (530337/2500000) (106401/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (106401/500000) (533673/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell35,cell36]

private theorem group37_39 :
    (569944808:ℝ)/10^13 ≤ ∫ t in (533673/2500000:ℝ)..(537009/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (533673/2500000) (535341/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (535341/2500000) (537009/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell37,cell38]

private theorem group35_39 :
    (1086328676:ℝ)/10^13 ≤ ∫ t in (530337/2500000:ℝ)..(537009/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (530337/2500000) (533673/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (533673/2500000) (537009/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group35_37,group37_39]

private theorem group39_41 :
    (628806719:ℝ)/10^13 ≤ ∫ t in (537009/2500000:ℝ)..(108069/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (537009/2500000) (538677/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (538677/2500000) (108069/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell39,cell40]

private theorem group42_44 :
    (727868877:ℝ)/10^13 ≤ ∫ t in (542013/2500000:ℝ)..(545349/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (542013/2500000) (543681/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (543681/2500000) (545349/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell42,cell43]

private theorem group41_44 :
    (1066103830:ℝ)/10^13 ≤ ∫ t in (108069/500000:ℝ)..(545349/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (108069/500000) (542013/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (542013/2500000) (545349/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell41,group42_44]

private theorem group39_44 :
    (1694910549:ℝ)/10^13 ≤ ∫ t in (537009/2500000:ℝ)..(545349/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (537009/2500000) (108069/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (108069/500000) (545349/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group39_41,group41_44]

private theorem group35_44 :
    (2781239225:ℝ)/10^13 ≤ ∫ t in (530337/2500000:ℝ)..(545349/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (530337/2500000) (537009/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (537009/2500000) (545349/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group35_39,group39_44]

private theorem group44_46 :
    (801689275:ℝ)/10^13 ≤ ∫ t in (545349/2500000:ℝ)..(109737/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (545349/2500000) (547017/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (547017/2500000) (109737/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell44,cell45]

private theorem group46_48 :
    (882230704:ℝ)/10^13 ≤ ∫ t in (109737/500000:ℝ)..(552021/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (109737/500000) (550353/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (550353/2500000) (552021/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell46,cell47]

private theorem group44_48 :
    (1683919979:ℝ)/10^13 ≤ ∫ t in (545349/2500000:ℝ)..(552021/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (545349/2500000) (109737/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (109737/500000) (552021/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group44_46,group46_48]

private theorem group48_50 :
    (969911859:ℝ)/10^13 ≤ ∫ t in (552021/2500000:ℝ)..(555357/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (552021/2500000) (553689/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (553689/2500000) (555357/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell48,cell49]

private theorem group51_53 :
    (1115728860:ℝ)/10^13 ≤ ∫ t in (22281/100000:ℝ)..(560361/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (22281/100000) (558693/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (558693/2500000) (560361/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell51,cell52]

private theorem group50_53 :
    (1635909439:ℝ)/10^13 ≤ ∫ t in (555357/2500000:ℝ)..(560361/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (555357/2500000) (22281/100000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (22281/100000) (560361/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell50,group51_53]

private theorem group48_53 :
    (2605821298:ℝ)/10^13 ≤ ∫ t in (552021/2500000:ℝ)..(560361/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (552021/2500000) (555357/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (555357/2500000) (560361/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group48_50,group50_53]

private theorem group44_53 :
    (4289741277:ℝ)/10^13 ≤ ∫ t in (545349/2500000:ℝ)..(560361/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (545349/2500000) (552021/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (552021/2500000) (560361/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group44_48,group48_53]

private theorem group35_53 :
    (7070980502:ℝ)/10^13 ≤ ∫ t in (530337/2500000:ℝ)..(560361/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (530337/2500000) (545349/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (545349/2500000) (560361/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group35_44,group44_53]

private theorem group53_55 :
    (1223097725:ℝ)/10^13 ≤ ∫ t in (560361/2500000:ℝ)..(563697/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (560361/2500000) (562029/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (562029/2500000) (563697/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell53,cell54]

private theorem group55_57 :
    (1339130080:ℝ)/10^13 ≤ ∫ t in (563697/2500000:ℝ)..(567033/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (563697/2500000) (113073/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (113073/500000) (567033/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell55,cell56]

private theorem group53_57 :
    (2562227805:ℝ)/10^13 ≤ ∫ t in (560361/2500000:ℝ)..(567033/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (560361/2500000) (563697/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (563697/2500000) (567033/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group53_55,group55_57]

private theorem group57_59 :
    (1464323401:ℝ)/10^13 ≤ ∫ t in (567033/2500000:ℝ)..(570369/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (567033/2500000) (568701/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (568701/2500000) (570369/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell57,cell58]

private theorem group60_62 :
    (1670466940:ℝ)/10^13 ≤ ∫ t in (572037/2500000:ℝ)..(575373/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (572037/2500000) (114741/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (114741/500000) (575373/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell60,cell61]

private theorem group59_62 :
    (2452583685:ℝ)/10^13 ≤ ∫ t in (570369/2500000:ℝ)..(575373/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (570369/2500000) (572037/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (572037/2500000) (575373/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell59,group60_62]

private theorem group57_62 :
    (3916907086:ℝ)/10^13 ≤ ∫ t in (567033/2500000:ℝ)..(575373/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (567033/2500000) (570369/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (570369/2500000) (575373/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group57_59,group59_62]

private theorem group53_62 :
    (6479134891:ℝ)/10^13 ≤ ∫ t in (560361/2500000:ℝ)..(575373/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (560361/2500000) (567033/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (567033/2500000) (575373/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group53_57,group57_62]

private theorem group62_64 :
    (1820980664:ℝ)/10^13 ≤ ∫ t in (575373/2500000:ℝ)..(578709/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (575373/2500000) (577041/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (577041/2500000) (578709/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell62,cell63]

private theorem group64_66 :
    (1982697804:ℝ)/10^13 ≤ ∫ t in (578709/2500000:ℝ)..(116409/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (578709/2500000) (580377/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (580377/2500000) (116409/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell64,cell65]

private theorem group62_66 :
    (3803678468:ℝ)/10^13 ≤ ∫ t in (575373/2500000:ℝ)..(116409/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (575373/2500000) (578709/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (578709/2500000) (116409/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group62_64,group64_66]

private theorem group66_68 :
    (2156301952:ℝ)/10^13 ≤ ∫ t in (116409/500000:ℝ)..(585381/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (116409/500000) (583713/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (583713/2500000) (585381/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell66,cell67]

private theorem group69_71 :
    (2152895205:ℝ)/10^13 ≤ ∫ t in (587049/2500000:ℝ)..(59/250:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (587049/2500000) (588717/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (588717/2500000) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell69,cell70]

private theorem group68_71 :
    (3300061982:ℝ)/10^13 ≤ ∫ t in (585381/2500000:ℝ)..(59/250:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (585381/2500000) (587049/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (587049/2500000) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell68,group69_71]

private theorem group66_71 :
    (5456363934:ℝ)/10^13 ≤ ∫ t in (116409/500000:ℝ)..(59/250:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (116409/500000) (585381/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (585381/2500000) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group66_68,group68_71]

private theorem group62_71 :
    (9260042402:ℝ)/10^13 ≤ ∫ t in (575373/2500000:ℝ)..(59/250:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (575373/2500000) (116409/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (116409/500000) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group62_66,group66_71]

private theorem group53_71 :
    (15739177293:ℝ)/10^13 ≤ ∫ t in (560361/2500000:ℝ)..(59/250:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (560361/2500000) (575373/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (575373/2500000) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group53_62,group62_71]

private theorem group35_71 :
    (22810157795:ℝ)/10^13 ≤ ∫ t in (530337/2500000:ℝ)..(59/250:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (530337/2500000) (560361/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (560361/2500000) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group35_53,group53_71]

private theorem group00_71 :
    (28981686185:ℝ)/10^13 ≤ ∫ t in (83/500:ℝ)..(59/250:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (83/500) (530337/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (530337/2500000) (59/250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_35,group35_71]

private theorem group72_74 :
    (2647283447:ℝ)/10^13 ≤ ∫ t in (118077/500000:ℝ)..(593721/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (118077/500000) (592053/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (592053/2500000) (593721/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell72,cell73]

private theorem group71_74 :
    (2935008331:ℝ)/10^13 ≤ ∫ t in (59/250:ℝ)..(593721/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (59/250) (118077/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (118077/500000) (593721/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell71,group72_74]

private theorem group74_76 :
    (2868665423:ℝ)/10^13 ≤ ∫ t in (593721/2500000:ℝ)..(597057/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (593721/2500000) (595389/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (595389/2500000) (597057/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell74,cell75]

private theorem group76_78 :
    (3105722379:ℝ)/10^13 ≤ ∫ t in (597057/2500000:ℝ)..(600393/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (597057/2500000) (23949/100000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (23949/100000) (600393/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell76,cell77]

private theorem group74_78 :
    (5974387802:ℝ)/10^13 ≤ ∫ t in (593721/2500000:ℝ)..(600393/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (593721/2500000) (597057/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (597057/2500000) (600393/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group74_76,group76_78]

private theorem group71_78 :
    (8909396133:ℝ)/10^13 ≤ ∫ t in (59/250:ℝ)..(600393/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (59/250) (593721/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (593721/2500000) (600393/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group71_74,group74_78]

private theorem group79_81 :
    (3492981791:ℝ)/10^13 ≤ ∫ t in (602061/2500000:ℝ)..(605397/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (602061/2500000) (603729/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (603729/2500000) (605397/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell79,cell80]

private theorem group78_81 :
    (5139918079:ℝ)/10^13 ≤ ∫ t in (600393/2500000:ℝ)..(605397/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (600393/2500000) (602061/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (602061/2500000) (605397/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell78,group79_81]

private theorem group81_83 :
    (3773934278:ℝ)/10^13 ≤ ∫ t in (605397/2500000:ℝ)..(608733/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (605397/2500000) (121413/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (121413/500000) (608733/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell81,cell82]

private theorem group83_85 :
    (4074566699:ℝ)/10^13 ≤ ∫ t in (608733/2500000:ℝ)..(612069/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (608733/2500000) (610401/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (610401/2500000) (612069/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell83,cell84]

private theorem group81_85 :
    (7848500977:ℝ)/10^13 ≤ ∫ t in (605397/2500000:ℝ)..(612069/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (605397/2500000) (608733/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (608733/2500000) (612069/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group81_83,group83_85]

private theorem group78_85 :
    (12988419056:ℝ)/10^13 ≤ ∫ t in (600393/2500000:ℝ)..(612069/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (600393/2500000) (605397/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (605397/2500000) (612069/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group78_81,group81_85]

private theorem group71_85 :
    (21897815189:ℝ)/10^13 ≤ ∫ t in (59/250:ℝ)..(612069/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (59/250) (600393/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (600393/2500000) (612069/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group71_78,group78_85]

private theorem group86_88 :
    (4565439316:ℝ)/10^13 ≤ ∫ t in (613737/2500000:ℝ)..(617073/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (613737/2500000) (123081/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (123081/500000) (617073/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell86,cell87]

private theorem group85_88 :
    (6721980657:ℝ)/10^13 ≤ ∫ t in (612069/2500000:ℝ)..(617073/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (612069/2500000) (613737/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (613737/2500000) (617073/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell85,group86_88]

private theorem group88_90 :
    (4921518066:ℝ)/10^13 ≤ ∫ t in (617073/2500000:ℝ)..(620409/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (617073/2500000) (618741/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (618741/2500000) (620409/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell88,cell89]

private theorem group90_92 :
    (5302609851:ℝ)/10^13 ≤ ∫ t in (620409/2500000:ℝ)..(124749/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (620409/2500000) (622077/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (622077/2500000) (124749/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell90,cell91]

private theorem group88_92 :
    (10224127917:ℝ)/10^13 ≤ ∫ t in (617073/2500000:ℝ)..(124749/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (617073/2500000) (620409/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (620409/2500000) (124749/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group88_90,group90_92]

private theorem group85_92 :
    (16946108574:ℝ)/10^13 ≤ ∫ t in (612069/2500000:ℝ)..(124749/500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (612069/2500000) (617073/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (617073/2500000) (124749/500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group85_88,group88_92]

private theorem group92_94 :
    (5710555261:ℝ)/10^13 ≤ ∫ t in (124749/500000:ℝ)..(627081/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (124749/500000) (625413/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (625413/2500000) (627081/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell92,cell93]

private theorem group94_96 :
    (6147364781:ℝ)/10^13 ≤ ∫ t in (627081/2500000:ℝ)..(630417/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (627081/2500000) (628749/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (628749/2500000) (630417/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell94,cell95]

private theorem group92_96 :
    (11857920042:ℝ)/10^13 ≤ ∫ t in (124749/500000:ℝ)..(630417/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (124749/500000) (627081/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (627081/2500000) (630417/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group92_94,group94_96]

private theorem group96_98 :
    (6615238229:ℝ)/10^13 ≤ ∫ t in (630417/2500000:ℝ)..(633753/2500000:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (630417/2500000) (126417/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (126417/500000) (633753/2500000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell96,cell97]

private theorem group98_100 :
    (5098447188:ℝ)/10^13 ≤ ∫ t in (633753/2500000:ℝ)..(57/224:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (633753/2500000) (635421/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (635421/2500000) (57/224) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell98,cell99]

private theorem group96_100 :
    (11713685417:ℝ)/10^13 ≤ ∫ t in (630417/2500000:ℝ)..(57/224:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (630417/2500000) (633753/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (633753/2500000) (57/224) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group96_98,group98_100]

private theorem group92_100 :
    (23571605459:ℝ)/10^13 ≤ ∫ t in (124749/500000:ℝ)..(57/224:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (124749/500000) (630417/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (630417/2500000) (57/224) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group92_96,group96_100]

private theorem group85_100 :
    (40517714033:ℝ)/10^13 ≤ ∫ t in (612069/2500000:ℝ)..(57/224:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (612069/2500000) (124749/500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (124749/500000) (57/224) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group85_92,group92_100]

private theorem group71_100 :
    (62415529222:ℝ)/10^13 ≤ ∫ t in (59/250:ℝ)..(57/224:ℝ), mainCorrection t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable (59/250) (612069/2500000) (by norm_num [a]) (by norm_num) (by norm_num))
    (mainCorrection_integrable (612069/2500000) (57/224) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group71_85,group85_100]

/-- The complete common main correction for U4, including the zero strip. -/
theorem U4H248_mainCorrection_ge :
    (28981686185:ℝ)/10^13 ≤ ∫ t in Ico a (59/250:ℝ), mainCorrection t := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num [a] : a ≤ (59/250:ℝ))]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable a (83/500) le_rfl (by norm_num) (by norm_num [a]))
    (mainCorrection_integrable (83/500) (59/250) (by norm_num [a]) (by norm_num) (by norm_num)),
    above_five_zero,zero_add]
  exact group00_71

/-- The full U3 main correction, reusing the U4 overlap once. -/
theorem U3H248_mainCorrection_ge :
    (91397215407:ℝ)/10^13 ≤ ∫ t in Ico a tailCutoff, mainCorrection t := by
  have h4 := U4H248_mainCorrection_ge
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num [a] : a ≤ (59/250:ℝ))] at h4
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num [a,tailCutoff] : a ≤ tailCutoff)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (mainCorrection_integrable a (59/250) le_rfl (by norm_num) (by norm_num [a]))
    (mainCorrection_integrable (59/250) tailCutoff (by norm_num [a]) (by norm_num [tailCutoff]) (by norm_num [tailCutoff]))]
  change _ ≤ (∫ t in a..(59/250:ℝ), mainCorrection t)+(∫ t in (59/250:ℝ)..(57/224:ℝ), mainCorrection t)
  linarith only [h4,group71_100]

end
end ImbalancedChen.Part5UpperTables.OriginalU34
