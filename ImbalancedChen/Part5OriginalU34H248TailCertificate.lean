import ImbalancedChen.Part5OriginalU34OrdinaryChord
import ImbalancedChen.Part5OriginalU34H430ClampKnot
import ImbalancedChen.P2ContinuousSieveRational

/-! Original H248 ideal U3 tail, not an ordinary-only proxy.
The finite open cells and the positive-width clamped knot are certified
with directed rational logarithm bounds. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34
noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a floorGrid floorValue floorKnotValue)
open OriginalU2CoupledRecurrenceSourceOnly (H_eq_one)
open P2ContinuousSieveRational (logUpper log_bounds)

private def ratio (l u : ℚ) : ℚ := u*(1/2-l)/(l*(1/2-u))

private def costUpper (l u : ℚ) (n : ℤ) : ℚ :=
  (1-(n:ℚ)/2^80)*8*logUpper 5 (ratio l u+1)

private theorem tail_integrable (l u : ℝ)
    (hl : a ≤ l) (hu : u ≤ 1/3) (hlu : l ≤ u) :
    IntervalIntegrable (branchCoefficient H248Numerators tailResidual) volume l u := by
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  apply (integrableOn_branchCoefficient continuous_tailResidual
    (fun _ ht => tailResidual_bounds ht) H248Numerators).mono_set
  intro t ht
  exact ⟨hl.trans ht.1, ht.2.le.trans hu⟩

private theorem tail_cost_le_of_point (l u B : ℚ) (n : ℤ)
    (hl : 0 < (l:ℝ)) (hlu : (l:ℝ) < u) (hu : (u:ℝ) ≤ 1/3)
    (hn : (n:ℝ) ≤ 2^80)
    (hpoint : ∀ t ∈ Ioo (l:ℝ) (u:ℝ),
      branchCoefficient H248Numerators tailResidual t =
        (1-(n:ℝ)/2^80)*(4/(((1/2:ℝ)+(-1:ℝ)*t)*t)))
    (hcert : costUpper l u n ≤ B) :
    (∫ t in (l:ℝ)..(u:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ (B:ℝ) := by
  have hlQ : 0 < l := by exact_mod_cast hl
  have hluQ : l < u := by exact_mod_cast hlu
  have huQ : u ≤ 1/3 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hu
  have hR : 1 ≤ ratio l u := by
    unfold ratio
    apply (le_div_iff₀ (mul_pos hlQ (by linarith : (0:ℚ) < 1/2-u))).mpr
    nlinarith only [hluQ]
  have hratio : (ratio l u:ℝ) =
      (u:ℝ)*(1/2+(-1:ℝ)*l)/((l:ℝ)*(1/2+(-1:ℝ)*u)) := by
    unfold ratio
    push_cast
    ring
  have hlog := (log_bounds 5 (ratio l u+1) (by linarith)).2
  push_cast at hlog
  have hlog' : Real.log (ratio l u:ℝ) ≤ (logUpper 5 (ratio l u+1):ℝ) := by
    have he : (ratio l u:ℝ)+1-1 = (ratio l u:ℝ) := by ring
    simpa only [he] using hlog
  have hfac : 0 ≤ (1-(n:ℝ)/2^80)*8 := by
    have h := (div_le_one (by norm_num : (0:ℝ) < 2^80)).mpr hn
    positivity
  have heq :
      (∫ t in (l:ℝ)..(u:ℝ), branchCoefficient H248Numerators tailResidual t) =
        (1-(n:ℝ)/2^80)*8*Real.log (ratio l u:ℝ) := by
    calc
      _ = ∫ t in Ioo (l:ℝ) (u:ℝ), branchCoefficient H248Numerators tailResidual t := by
        rw [intervalIntegral.integral_of_le hlu.le, integral_Ioc_eq_integral_Ioo]
      _ = ∫ t in Ioo (l:ℝ) (u:ℝ),
          (1-(n:ℝ)/2^80)*(4/(((1/2:ℝ)+(-1:ℝ)*t)*t)) := by
        exact setIntegral_congr_fun measurableSet_Ioo hpoint
      _ = (1-(n:ℝ)/2^80)*(∫ t in (l:ℝ)..(u:ℝ), 4/(((1/2:ℝ)+(-1:ℝ)*t)*t)) := by
        rw [integral_const_mul,intervalIntegral.integral_of_le hlu.le,integral_Ioc_eq_integral_Ioo]
      _ = _ := by
        rw [affine_weight_interval_integral_log_ratio (by norm_num : (0:ℝ)<1/2)
          hl hlu.le (by linarith) (by linarith),hratio]
        ring
  rw [heq]
  have hcmp : (costUpper l u n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hcert
  apply (mul_le_mul_of_nonneg_left hlog' hfac).trans_eq ?_ |>.trans hcmp
  simp only [costUpper,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]

private theorem tail_cell_le (l u B : ℚ) (i : Fin 200) (n : ℤ)
    (hl : 0 < (l:ℝ)) (hlu : (l:ℝ)<u) (hu : (u:ℝ)≤1/3)
    (hlo : floorGrid i.val ≤ tailResidual (u:ℝ)/a)
    (hhi : tailResidual (l:ℝ)/a ≤ floorGrid (i.val+1))
    (hg2 : 2 ≤ floorGrid i.val) (hg3 : floorGrid (i.val+1) ≤ 3)
    (hn : H248Numerators i = n) (hnle : (n:ℝ) ≤ 2^80)
    (hcert : costUpper l u n ≤ B) :
    (∫ t in (l:ℝ)..(u:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ (B:ℝ) := by
  apply tail_cost_le_of_point l u B n hl hlu hu hnle _ hcert
  intro t ht
  have ha : 0 < a := by norm_num [a]
  have h1 : floorGrid i.val < tailResidual t/a := hlo.trans_lt
    ((div_lt_div_iff_of_pos_right ha).mpr (by unfold tailResidual; linarith only [ht.2]))
  have h2 : tailResidual t/a < floorGrid (i.val+1) :=
    ((div_lt_div_iff_of_pos_right ha).mpr (by unfold tailResidual; linarith only [ht.1])).trans_le hhi
  have h2' : 2 ≤ tailResidual t/a := hg2.trans h1.le
  have h3' : tailResidual t/a ≤ 3 := h2.le.trans hg3
  have htab : upperRoot H248Numerators (tailResidual t/a) = floorValue H248Numerators i := by
    unfold upperRoot
    rw [max_eq_right h2']
    exact upperFloor_eq_floorValue_on_open_cell H248Numerators i
      ⟨by linarith only [h2'], by linarith only [h3']⟩ ⟨h1,h2⟩
  have hA : upperAmplitude (rootArgument tailResidual t) = 1 := by
    rw [upperAmplitude_eq_H,rootArgument,max_eq_right h2']
    exact H_eq_one (by linarith only [h2']) h3'
  rw [branchCoefficient,hA,htab,floorValue,hn,branchWeight,tailResidual]
  congr 2
  ring

private theorem tail_clamp_le (l u B : ℚ) (n : ℤ)
    (hl : 0 < (l:ℝ)) (hlu : (l:ℝ)<u) (hu : (u:ℝ)≤1/3)
    (hc : tailResidual (l:ℝ)/a ≤ 2)
    (hn : floorKnotValue H248Numerators (50:Fin 201) = (n:ℝ)/2^80)
    (hnle : (n:ℝ) ≤ 2^80) (hcert : costUpper l u n ≤ B) :
    (∫ t in (l:ℝ)..(u:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ (B:ℝ) := by
  apply tail_cost_le_of_point l u B n hl hlu hu hnle _ hcert
  intro t ht
  have ha : 0 < a := by norm_num [a]
  have h2 : tailResidual t/a ≤ 2 :=
    ((div_le_div_iff_of_pos_right ha).mpr (by unfold tailResidual; linarith only [ht.1])).trans hc
  have hA : upperAmplitude (rootArgument tailResidual t) = 1 := by
    rw [upperAmplitude_eq_H,rootArgument,max_eq_left h2]
    exact H_eq_one (by norm_num) (by norm_num)
  rw [branchCoefficient,hA,upperRoot_eq_knot50_of_le_two _ h2,hn,branchWeight,tailResidual]
  congr 2
  ring


set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem cell00 :
    (∫ t in (57/224:ℝ)..(63701/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 21538566321/(10^12:ℝ) := by
  have h := tail_cell_le (57/224:ℚ) (63701/250000:ℚ) (21538566321/10^12:ℚ) (97:Fin 200) 11707530690634435213465
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell01 :
    (∫ t in (63701/250000:ℝ)..(32059/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 105772375990/(10^12:ℝ) := by
  have h := tail_cell_le (63701/250000:ℚ) (32059/125000:ℚ) (105772375990/10^12:ℚ) (96:Fin 200) 11707530690634435213465
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell02 :
    (∫ t in (32059/125000:ℝ)..(12907/50000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 105808946914/(10^12:ℝ) := by
  have h := tail_cell_le (32059/125000:ℚ) (12907/50000:ℚ) (105808946914/10^12:ℚ) (95:Fin 200) 11707530690634435213465
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell03 :
    (∫ t in (12907/50000:ℝ)..(8119/31250:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 105816765874/(10^12:ℝ) := by
  have h := tail_cell_le (12907/50000:ℚ) (8119/31250:ℚ) (105816765874/10^12:ℚ) (94:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell04 :
    (∫ t in (8119/31250:ℝ)..(65369/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 105872263797/(10^12:ℝ) := by
  have h := tail_cell_le (8119/31250:ℚ) (65369/250000:ℚ) (105872263797/10^12:ℚ) (93:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell05 :
    (∫ t in (65369/250000:ℝ)..(32893/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 105937273941/(10^12:ℝ) := by
  have h := tail_cell_le (65369/250000:ℚ) (32893/125000:ℚ) (105937273941/10^12:ℚ) (92:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell06 :
    (∫ t in (32893/125000:ℝ)..(66203/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106011831259/(10^12:ℝ) := by
  have h := tail_cell_le (32893/125000:ℚ) (66203/250000:ℚ) (106011831259/10^12:ℚ) (91:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell07 :
    (∫ t in (66203/250000:ℝ)..(3331/12500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106095975920/(10^12:ℝ) := by
  have h := tail_cell_le (66203/250000:ℚ) (3331/12500:ℚ) (106095975920/10^12:ℚ) (90:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell08 :
    (∫ t in (3331/12500:ℝ)..(67037/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 105927744169/(10^12:ℝ) := by
  have h := tail_cell_le (3331/12500:ℚ) (67037/250000:ℚ) (105927744169/10^12:ℚ) (89:Fin 200) 15092632414667983124207
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell09 :
    (∫ t in (67037/250000:ℝ)..(33727/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106030949865/(10^12:ℝ) := by
  have h := tail_cell_le (67037/250000:ℚ) (33727/125000:ℚ) (106030949865/10^12:ℚ) (88:Fin 200) 15092632414667983124207
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell10 :
    (∫ t in (33727/125000:ℝ)..(67871/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106143871227/(10^12:ℝ) := by
  have h := tail_cell_le (33727/125000:ℚ) (67871/250000:ℚ) (106143871227/10^12:ℚ) (87:Fin 200) 15092632414667983124207
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell11 :
    (∫ t in (67871/250000:ℝ)..(4268/15625:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106266569734/(10^12:ℝ) := by
  have h := tail_cell_le (67871/250000:ℚ) (4268/15625:ℚ) (106266569734/10^12:ℚ) (86:Fin 200) 15092632414667983124207
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell12 :
    (∫ t in (4268/15625:ℝ)..(13741/50000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106399112414/(10^12:ℝ) := by
  have h := tail_cell_le (4268/15625:ℚ) (13741/50000:ℚ) (106399112414/10^12:ℚ) (85:Fin 200) 15092632414667983124207
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell13 :
    (∫ t in (13741/50000:ℝ)..(34561/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106171282679/(10^12:ℝ) := by
  have h := tail_cell_le (13741/50000:ℚ) (34561/125000:ℚ) (106171282679/10^12:ℚ) (84:Fin 200) 19241844675116735333387
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell14 :
    (∫ t in (34561/125000:ℝ)..(69539/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106323207572/(10^12:ℝ) := by
  have h := tail_cell_le (34561/125000:ℚ) (69539/250000:ℚ) (106323207572/10^12:ℚ) (83:Fin 200) 19241844675116735333387
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell15 :
    (∫ t in (69539/250000:ℝ)..(17489/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106485176923/(10^12:ℝ) := by
  have h := tail_cell_le (69539/250000:ℚ) (17489/62500:ℚ) (106485176923/10^12:ℚ) (82:Fin 200) 19241844675116735333387
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell16 :
    (∫ t in (17489/62500:ℝ)..(70373/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106623184801/(10^12:ℝ) := by
  have h := tail_cell_le (17489/62500:ℚ) (70373/250000:ℚ) (106623184801/10^12:ℚ) (81:Fin 200) 19622158737315234772625
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell17 :
    (∫ t in (70373/250000:ℝ)..(7079/25000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106805460557/(10^12:ℝ) := by
  have h := tail_cell_le (70373/250000:ℚ) (7079/25000:ℚ) (106805460557/10^12:ℚ) (80:Fin 200) 19622158737315234772625
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell18 :
    (∫ t in (7079/25000:ℝ)..(71207/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106658844696/(10^12:ℝ) := by
  have h := tail_cell_le (7079/25000:ℚ) (71207/250000:ℚ) (106658844696/10^12:ℚ) (79:Fin 200) 23392662167451201542069
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell19 :
    (∫ t in (71207/250000:ℝ)..(8953/31250:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106861243662/(10^12:ℝ) := by
  have h := tail_cell_le (71207/250000:ℚ) (8953/31250:ℚ) (106861243662/10^12:ℚ) (78:Fin 200) 23392662167451201542069
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell20 :
    (∫ t in (8953/31250:ℝ)..(72041/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 106992456142/(10^12:ℝ) := by
  have h := tail_cell_le (8953/31250:ℚ) (72041/250000:ℚ) (106992456142/10^12:ℚ) (77:Fin 200) 24297314414572758828400
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell21 :
    (∫ t in (72041/250000:ℝ)..(36229/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 107215844352/(10^12:ℝ) := by
  have h := tail_cell_le (72041/250000:ℚ) (36229/125000:ℚ) (107215844352/10^12:ℚ) (76:Fin 200) 24297314414572758828400
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell22 :
    (∫ t in (36229/125000:ℝ)..(583/2000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 107306246259/(10^12:ℝ) := by
  have h := tail_cell_le (36229/125000:ℚ) (583/2000:ℚ) (107306246259/10^12:ℚ) (75:Fin 200) 25882112474838437899604
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell23 :
    (∫ t in (583/2000:ℝ)..(18323/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 107430249188/(10^12:ℝ) := by
  have h := tail_cell_le (583/2000:ℚ) (18323/62500:ℚ) (107430249188/10^12:ℚ) (74:Fin 200) 27209941765990190696379
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell24 :
    (∫ t in (18323/62500:ℝ)..(73709/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 107647453635/(10^12:ℝ) := by
  have h := tail_cell_le (18323/62500:ℚ) (73709/250000:ℚ) (107647453635/10^12:ℚ) (73:Fin 200) 27629665206051917890618
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell25 :
    (∫ t in (73709/250000:ℝ)..(37063/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 107913971327/(10^12:ℝ) := by
  have h := tail_cell_le (73709/250000:ℚ) (37063/125000:ℚ) (107913971327/10^12:ℚ) (72:Fin 200) 27629665206051917890618
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell26 :
    (∫ t in (37063/125000:ℝ)..(74543/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 108042148276/(10^12:ℝ) := by
  have h := tail_cell_le (37063/125000:ℚ) (74543/250000:ℚ) (108042148276/10^12:ℚ) (71:Fin 200) 29263664385134534428258
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell27 :
    (∫ t in (74543/250000:ℝ)..(937/3125:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 108331056450/(10^12:ℝ) := by
  have h := tail_cell_le (74543/250000:ℚ) (937/3125:ℚ) (108331056450/10^12:ℚ) (70:Fin 200) 29263664385134534428258
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell28 :
    (∫ t in (937/3125:ℝ)..(75377/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 108498122207/(10^12:ℝ) := by
  have h := tail_cell_le (937/3125:ℚ) (75377/250000:ℚ) (108498122207/10^12:ℚ) (69:Fin 200) 30713129362971778616548
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell29 :
    (∫ t in (75377/250000:ℝ)..(37897/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 108810096706/(10^12:ℝ) := by
  have h := tail_cell_le (75377/250000:ℚ) (37897/125000:ℚ) (108810096706/10^12:ℚ) (68:Fin 200) 30713129362971778616548
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell30 :
    (∫ t in (37897/125000:ℝ)..(76211/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 109014655851/(10^12:ℝ) := by
  have h := tail_cell_le (37897/125000:ℚ) (76211/250000:ℚ) (109014655851/10^12:ℚ) (67:Fin 200) 32002237413575573818167
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell31 :
    (∫ t in (76211/250000:ℝ)..(19157/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 109350442218/(10^12:ℝ) := by
  have h := tail_cell_le (76211/250000:ℚ) (19157/62500:ℚ) (109350442218/10^12:ℚ) (66:Fin 200) 32002237413575573818167
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell32 :
    (∫ t in (19157/62500:ℝ)..(15409/50000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 109593545458/(10^12:ℝ) := by
  have h := tail_cell_le (19157/62500:ℚ) (15409/50000:ℚ) (109593545458/10^12:ℚ) (65:Fin 200) 33129463419628246204509
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell33 :
    (∫ t in (15409/50000:ℝ)..(38731/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 109906518909/(10^12:ℝ) := by
  have h := tail_cell_le (15409/50000:ℚ) (38731/125000:ℚ) (109906518909/10^12:ℚ) (64:Fin 200) 33636883241557881581002
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell34 :
    (∫ t in (38731/125000:ℝ)..(77879/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 110232936130/(10^12:ℝ) := by
  have h := tail_cell_le (38731/125000:ℚ) (77879/250000:ℚ) (110232936130/10^12:ℚ) (63:Fin 200) 34134171912539708304607
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell35 :
    (∫ t in (77879/250000:ℝ)..(9787/31250:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 110618898445/(10^12:ℝ) := by
  have h := tail_cell_le (77879/250000:ℚ) (9787/31250:ℚ) (110618898445/10^12:ℚ) (62:Fin 200) 34134171912539708304607
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell36 :
    (∫ t in (9787/31250:ℝ)..(78713/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 110928184372/(10^12:ℝ) := by
  have h := tail_cell_le (9787/31250:ℚ) (78713/250000:ℚ) (110928184372/10^12:ℚ) (61:Fin 200) 35086186003263848719050
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell37 :
    (∫ t in (78713/250000:ℝ)..(7913/25000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 111340649584/(10^12:ℝ) := by
  have h := tail_cell_le (78713/250000:ℚ) (7913/25000:ℚ) (111340649584/10^12:ℚ) (60:Fin 200) 35086186003263848719050
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell38 :
    (∫ t in (7913/25000:ℝ)..(79547/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 111695087266/(10^12:ℝ) := by
  have h := tail_cell_le (7913/25000:ℚ) (79547/250000:ℚ) (111695087266/10^12:ℚ) (59:Fin 200) 35840639323826951551273
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell39 :
    (∫ t in (79547/250000:ℝ)..(19991/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 112135167122/(10^12:ℝ) := by
  have h := tail_cell_le (79547/250000:ℚ) (19991/62500:ℚ) (112135167122/10^12:ℚ) (58:Fin 200) 35840639323826951551273
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell40 :
    (∫ t in (19991/62500:ℝ)..(80381/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 112535093862/(10^12:ℝ) := by
  have h := tail_cell_le (19991/62500:ℚ) (80381/250000:ℚ) (112535093862/10^12:ℚ) (57:Fin 200) 36408783836192972340588
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell41 :
    (∫ t in (80381/250000:ℝ)..(40399/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 112977902577/(10^12:ℝ) := by
  have h := tail_cell_le (80381/250000:ℚ) (40399/125000:ℚ) (112977902577/10^12:ℚ) (56:Fin 200) 36679633182855057199888
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell42 :
    (∫ t in (40399/125000:ℝ)..(16243/50000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 113453240927/(10^12:ℝ) := by
  have h := tail_cell_le (40399/125000:ℚ) (16243/50000:ℚ) (113453240927/10^12:ℚ) (55:Fin 200) 36767045475397127803139
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell43 :
    (∫ t in (16243/50000:ℝ)..(5102/15625:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 113931000555/(10^12:ℝ) := by
  have h := tail_cell_le (16243/50000:ℚ) (5102/15625:ℚ) (113931000555/10^12:ℚ) (54:Fin 200) 36986482643722599810481
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell44 :
    (∫ t in (5102/15625:ℝ)..(82049/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 114445676698/(10^12:ℝ) := by
  have h := tail_cell_le (5102/15625:ℚ) (82049/250000:ℚ) (114445676698/10^12:ℚ) (53:Fin 200) 36986482643722599810481
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell45 :
    (∫ t in (82049/250000:ℝ)..(41233/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 114970056149/(10^12:ℝ) := by
  have h := tail_cell_le (82049/250000:ℚ) (41233/125000:ℚ) (114970056149/10^12:ℚ) (52:Fin 200) 37051106177624312459104
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell46 :
    (∫ t in (41233/125000:ℝ)..(82883/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 115517171392/(10^12:ℝ) := by
  have h := tail_cell_le (41233/125000:ℚ) (82883/250000:ℚ) (115517171392/10^12:ℚ) (51:Fin 200) 37051106177624312459104
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell47 :
    (∫ t in (82883/250000:ℝ)..(833/2500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 116081111188/(10^12:ℝ) := by
  have h := tail_cell_le (82883/250000:ℚ) (833/2500:ℚ) (116081111188/10^12:ℚ) (50:Fin 200) 37051106177624312459104
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid,tailResidual,a]) (by norm_num [floorGrid,tailResidual,a])
    (by norm_num [floorGrid]) (by norm_num [floorGrid]) (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem cell48 :
    (∫ t in (833/2500:ℝ)..(1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 9303919948/(10^12:ℝ) := by
  have hn49 : H248Numerators (49:Fin 200) = 37051106177624312459104 := by decide
  have hn50 : H248Numerators (50:Fin 200) = 37051106177624312459104 := by decide
  have h := tail_clamp_le (833/2500:ℚ) (1/3:ℚ) (9303919948/10^12:ℚ) 37051106177624312459104
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [tailResidual,a])
    (by simp [floorKnotValue,floorValue,hn49,hn50]) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow] using h

private theorem group01_03 :
    (∫ t in (63701/250000:ℝ)..(12907/50000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 211581322904/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (63701/250000) (32059/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (32059/125000) (12907/50000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell01,cell02]

private theorem group00_03 :
    (∫ t in (57/224:ℝ)..(12907/50000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 233119889225/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (57/224) (63701/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (63701/250000) (12907/50000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell00,group01_03]

private theorem group04_06 :
    (∫ t in (8119/31250:ℝ)..(32893/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 211809537738/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (8119/31250) (65369/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (65369/250000) (32893/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell04,cell05]

private theorem group03_06 :
    (∫ t in (12907/50000:ℝ)..(32893/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 317626303612/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (12907/50000) (8119/31250) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (8119/31250) (32893/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell03,group04_06]

private theorem group00_06 :
    (∫ t in (57/224:ℝ)..(32893/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 550746192837/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (57/224) (12907/50000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (12907/50000) (32893/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_03,group03_06]

private theorem group07_09 :
    (∫ t in (66203/250000:ℝ)..(67037/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 212023720089/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (66203/250000) (3331/12500) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (3331/12500) (67037/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell07,cell08]

private theorem group06_09 :
    (∫ t in (32893/125000:ℝ)..(67037/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 318035551348/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (32893/125000) (66203/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (66203/250000) (67037/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell06,group07_09]

private theorem group10_12 :
    (∫ t in (33727/125000:ℝ)..(4268/15625:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 212410440961/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (33727/125000) (67871/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (67871/250000) (4268/15625) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell10,cell11]

private theorem group09_12 :
    (∫ t in (67037/250000:ℝ)..(4268/15625:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 318441390826/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (67037/250000) (33727/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (33727/125000) (4268/15625) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell09,group10_12]

private theorem group06_12 :
    (∫ t in (32893/125000:ℝ)..(4268/15625:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 636476942174/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (32893/125000) (67037/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (67037/250000) (4268/15625) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group06_09,group09_12]

private theorem group00_12 :
    (∫ t in (57/224:ℝ)..(4268/15625:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 1187223135011/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (57/224) (32893/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (32893/125000) (4268/15625) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_06,group06_12]

private theorem group13_15 :
    (∫ t in (13741/50000:ℝ)..(69539/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 212494490251/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (13741/50000) (34561/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (34561/125000) (69539/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell13,cell14]

private theorem group12_15 :
    (∫ t in (4268/15625:ℝ)..(69539/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 318893602665/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (4268/15625) (13741/50000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (13741/50000) (69539/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell12,group13_15]

private theorem group16_18 :
    (∫ t in (17489/62500:ℝ)..(7079/25000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 213428645358/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (17489/62500) (70373/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (70373/250000) (7079/25000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell16,cell17]

private theorem group15_18 :
    (∫ t in (69539/250000:ℝ)..(7079/25000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 319913822281/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (69539/250000) (17489/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (17489/62500) (7079/25000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell15,group16_18]

private theorem group12_18 :
    (∫ t in (4268/15625:ℝ)..(7079/25000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 638807424946/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (4268/15625) (69539/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (69539/250000) (7079/25000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group12_15,group15_18]

private theorem group19_21 :
    (∫ t in (71207/250000:ℝ)..(72041/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 213853699804/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (71207/250000) (8953/31250) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (8953/31250) (72041/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell19,cell20]

private theorem group18_21 :
    (∫ t in (7079/25000:ℝ)..(72041/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 320512544500/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (7079/25000) (71207/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (71207/250000) (72041/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell18,group19_21]

private theorem group22_24 :
    (∫ t in (36229/125000:ℝ)..(18323/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 214736495447/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (36229/125000) (583/2000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (583/2000) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell22,cell23]

private theorem group21_24 :
    (∫ t in (72041/250000:ℝ)..(18323/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 321952339799/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (72041/250000) (36229/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (36229/125000) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell21,group22_24]

private theorem group18_24 :
    (∫ t in (7079/25000:ℝ)..(18323/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 642464884299/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (7079/25000) (72041/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (72041/250000) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group18_21,group21_24]

private theorem group12_24 :
    (∫ t in (4268/15625:ℝ)..(18323/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 1281272309245/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (4268/15625) (7079/25000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (7079/25000) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group12_18,group18_24]

private theorem group00_24 :
    (∫ t in (57/224:ℝ)..(18323/62500:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 2468495444256/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (57/224) (4268/15625) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (4268/15625) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_12,group12_24]

private theorem group25_27 :
    (∫ t in (73709/250000:ℝ)..(74543/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 215956119603/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (73709/250000) (37063/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (37063/125000) (74543/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell25,cell26]

private theorem group24_27 :
    (∫ t in (18323/62500:ℝ)..(74543/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 323603573238/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (18323/62500) (73709/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (73709/250000) (74543/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell24,group25_27]

private theorem group28_30 :
    (∫ t in (937/3125:ℝ)..(37897/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 217308218913/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (937/3125) (75377/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (75377/250000) (37897/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell28,cell29]

private theorem group27_30 :
    (∫ t in (74543/250000:ℝ)..(37897/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 325639275363/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (74543/250000) (937/3125) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (937/3125) (37897/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell27,group28_30]

private theorem group24_30 :
    (∫ t in (18323/62500:ℝ)..(37897/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 649242848601/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (18323/62500) (74543/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (74543/250000) (37897/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group24_27,group27_30]

private theorem group31_33 :
    (∫ t in (76211/250000:ℝ)..(15409/50000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 218943987676/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (76211/250000) (19157/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (19157/62500) (15409/50000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell31,cell32]

private theorem group30_33 :
    (∫ t in (37897/125000:ℝ)..(15409/50000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 327958643527/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (37897/125000) (76211/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (76211/250000) (15409/50000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell30,group31_33]

private theorem group34_36 :
    (∫ t in (38731/125000:ℝ)..(9787/31250:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 220851834575/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (38731/125000) (77879/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (77879/250000) (9787/31250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell34,cell35]

private theorem group33_36 :
    (∫ t in (15409/50000:ℝ)..(9787/31250:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 330758353484/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (15409/50000) (38731/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (38731/125000) (9787/31250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell33,group34_36]

private theorem group30_36 :
    (∫ t in (37897/125000:ℝ)..(9787/31250:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 658716997011/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (37897/125000) (15409/50000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (15409/50000) (9787/31250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group30_33,group33_36]

private theorem group24_36 :
    (∫ t in (18323/62500:ℝ)..(9787/31250:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 1307959845612/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (18323/62500) (37897/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (37897/125000) (9787/31250) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group24_30,group30_36]

private theorem group37_39 :
    (∫ t in (78713/250000:ℝ)..(79547/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 223035736850/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (78713/250000) (7913/25000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (7913/25000) (79547/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell37,cell38]

private theorem group36_39 :
    (∫ t in (9787/31250:ℝ)..(79547/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 333963921222/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (9787/31250) (78713/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (78713/250000) (79547/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell36,group37_39]

private theorem group40_42 :
    (∫ t in (19991/62500:ℝ)..(40399/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 225512996439/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (19991/62500) (80381/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (80381/250000) (40399/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell40,cell41]

private theorem group39_42 :
    (∫ t in (79547/250000:ℝ)..(40399/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 337648163561/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (79547/250000) (19991/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (19991/62500) (40399/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell39,group40_42]

private theorem group36_42 :
    (∫ t in (9787/31250:ℝ)..(40399/125000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 671612084783/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (9787/31250) (79547/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (79547/250000) (40399/125000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group36_39,group39_42]

private theorem group43_45 :
    (∫ t in (16243/50000:ℝ)..(82049/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 228376677253/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (16243/50000) (5102/15625) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (5102/15625) (82049/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell43,cell44]

private theorem group42_45 :
    (∫ t in (40399/125000:ℝ)..(82049/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 341829918180/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (40399/125000) (16243/50000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (16243/50000) (82049/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell42,group43_45]

private theorem group45_47 :
    (∫ t in (82049/250000:ℝ)..(82883/250000:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 230487227541/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (82049/250000) (41233/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (41233/125000) (82883/250000) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell45,cell46]

private theorem group47_49 :
    (∫ t in (82883/250000:ℝ)..(1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 125385031136/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (82883/250000) (833/2500) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (833/2500) (1/3) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [cell47,cell48]

private theorem group45_49 :
    (∫ t in (82049/250000:ℝ)..(1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 355872258677/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (82049/250000) (82883/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (82883/250000) (1/3) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group45_47,group47_49]

private theorem group42_49 :
    (∫ t in (40399/125000:ℝ)..(1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 697702176857/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (40399/125000) (82049/250000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (82049/250000) (1/3) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group42_45,group45_49]

private theorem group36_49 :
    (∫ t in (9787/31250:ℝ)..(1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 1369314261640/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (9787/31250) (40399/125000) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (40399/125000) (1/3) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group36_42,group42_49]

private theorem group24_49 :
    (∫ t in (18323/62500:ℝ)..(1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 2677274107252/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (18323/62500) (9787/31250) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (9787/31250) (1/3) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group24_36,group36_49]

private theorem group00_49 :
    (∫ t in (57/224:ℝ)..(1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ 5145769551508/(10^12:ℝ) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tail_integrable (57/224) (18323/62500) (by norm_num [a]) (by norm_num) (by norm_num))
    (tail_integrable (18323/62500) (1/3) (by norm_num [a]) (by norm_num) (by norm_num))]
  linarith only [group00_24,group24_49]

/-- The actual whole H248 ideal U3 tail cost, including all open cells
and the positive-width adjacent-minimum clamp. -/
theorem U3H248_tail_integral_le :
    (∫ t in Ico tailCutoff (1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤
      (514576956:ℝ)/100000000 := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num [tailCutoff] : tailCutoff ≤ (1/3:ℝ))] 
  change (∫ t in (57/224:ℝ)..(1/3:ℝ), branchCoefficient H248Numerators tailResidual t) ≤ _
  exact group00_49.trans (by norm_num)

/-- Consume the checked tail in the literal full U3 coefficient.
Only the main interval remains in its baseline numerical obligation. -/
theorem U3H248_integral_le_main_add_certifiedTail :
    (∫ t in Ico a (1/3:ℝ), U3H248Coefficient t) ≤
      (∫ t in Ico a tailCutoff, branchCoefficient H248Numerators mainResidual t) +
        (514576956:ℝ)/100000000 := by
  have hcut : tailCutoff ≤ (1/3:ℝ) := by norm_num [tailCutoff]
  have hac : a ≤ tailCutoff := by norm_num [a,tailCutoff]
  have hmain : IntegrableOn (branchCoefficient H248Numerators mainResidual)
      (Ico a (1/3:ℝ)) :=
    (integrableOn_branchCoefficient continuous_mainResidual
      (fun _ ht => mainResidual_bounds ht) H248Numerators).mono_set Ico_subset_Icc_self
  have htail : IntegrableOn (branchCoefficient H248Numerators tailResidual)
      (Ico a (1/3:ℝ)) :=
    (integrableOn_branchCoefficient continuous_tailResidual
      (fun _ ht => tailResidual_bounds ht) H248Numerators).mono_set Ico_subset_Icc_self
  have hs0 : Ico a (1/3:ℝ) ∩ Iio tailCutoff = Ico a tailCutoff := by
    ext t
    change (a ≤ t ∧ t < (1/3:ℝ)) ∧ t < tailCutoff ↔ a ≤ t ∧ t < tailCutoff
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.trans_le hcut⟩,h.2⟩
  have hs1 : Ico a (1/3:ℝ) ∩ Ici tailCutoff = Ico tailCutoff (1/3:ℝ) := by
    ext t
    change (a ≤ t ∧ t < (1/3:ℝ)) ∧ tailCutoff ≤ t ↔ tailCutoff ≤ t ∧ t < (1/3:ℝ)
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨hac.trans h.1,h.2⟩,h.1⟩
  unfold U3H248Coefficient
  rw [integral_add (hmain.indicator measurableSet_Iio) (htail.indicator measurableSet_Ici),
    setIntegral_indicator measurableSet_Iio, setIntegral_indicator measurableSet_Ici,hs0,hs1]
  exact add_le_add le_rfl U3H248_tail_integral_le

end
end ImbalancedChen.Part5UpperTables.OriginalU34
