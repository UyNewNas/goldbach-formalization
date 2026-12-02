import ImbalancedChen.Part5OriginalU34H430OpenCell
import ImbalancedChen.Part5OriginalU34H430AffinePrimitive
import ImbalancedChen.P2ContinuousSieveRational
import ImbalancedChen.P5OriginalCoefficientArithmetic

/-!
The original F089 removed-H248 integral. This uses the literal H248 table,
the original 60 pieces (indices 89 through 148), and the original saved
upper endpoint. Each cell uses six terms of the existing directed logarithm
series and an outward 112-bit rational rounding. No H profile is replaced.

Frozen source:
chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa,
verification/data/lower-start-convex-corner-transfer-independent-review.json,
removed_H248_pieces and independent_removed_H248_interval.

Exact-source verification is recorded in
docs/dev/20261202-locked-f089-removed-h248-receipt.json.
-/

namespace ImbalancedChen.P5OriginalRemovedH248Bound

noncomputable section

open Set MeasureTheory
open Part5UpperTables
open Part5UpperTables.OriginalU34 (affine_weight_interval_integral_log_ratio)
open Part5OriginalUpsilon5CausalDictionary (floorGrid floorValue)
open P2ContinuousSieveRational (logUpper log_bounds)

private def removedKernel (t : ℝ) : ℝ :=
  H248 ((1-t)/(2*t)) * (4 / (((1/2:ℝ)+(-1/2)*t)*t))

private theorem removedKernel_integrable (l u : ℝ)
    (hl : (25:ℝ)/224 ≤ l) (hu : u ≤ (19:ℝ)/125) (hlu : l ≤ u) :
    IntervalIntegrable removedKernel volume l u := by
  have hden : Continuous (fun t : ℝ => ((1/2:ℝ)+(-1/2)*t)*t) := by
    fun_prop
  have hW : ContinuousOn (fun t : ℝ => 4 / (((1/2:ℝ)+(-1/2)*t)*t))
      (Icc l u) := by
    apply ContinuousOn.div continuousOn_const hden.continuousOn
    intro t ht
    have ht0 : 0 < t := by linarith only [hl, ht.1]
    have hr0 : 0 < (1/2:ℝ)+(-1/2)*t := by linarith only [hu, ht.2]
    exact mul_ne_zero hr0.ne' ht0.ne'
  have hi := integrableOn_upperRoot_mul (μ := volume) H248Numerators
    (show Measurable (fun t : ℝ => (1-t)/(2*t)) by fun_prop)
    measurableSet_Icc hW.integrableOn_Icc
  have hj : IntegrableOn removedKernel (Icc l u) := by
    apply hi.congr_fun ?_ measurableSet_Icc
    intro t ht
    have ht0 : 0 < t := by linarith only [hl, ht.1]
    have h2 : (2:ℝ) ≤ (1-t)/(2*t) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*t)).mpr
      linarith only [hu, ht.2]
    simp only [removedKernel, H248, upperRoot, max_eq_right h2]
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le hlu).2
  exact hj.mono_set Ico_subset_Icc_self

private def cellRatio (l u : ℚ) : ℚ :=
  u*((1/2:ℚ)+(-1/2)*l)/(l*((1/2:ℚ)+(-1/2)*u))

private def cellUpper (l u : ℚ) (n : ℤ) : ℚ :=
  ((n:ℚ)/2^80)*8*logUpper 6 (cellRatio l u+1)

/-- A genuine open table cell; knot values remain unchanged and disappear
only through the existing measure-zero interval endpoint equality. -/
private theorem removed_cell_le (l u B : ℚ) (i : Fin 200) (n : ℤ)
    (hl : 0 < l) (hlu : l < u) (hu : u < 1)
    (hlo : floorGrid i.val ≤ (1-(u:ℝ))/(2*(u:ℝ)))
    (hhi : (1-(l:ℝ))/(2*(l:ℝ)) ≤ floorGrid (i.val+1))
    (hg1 : 1 ≤ floorGrid i.val) (hg5 : floorGrid (i.val+1) ≤ 5)
    (hn : H248Numerators i = n) (hn0 : 0 ≤ n)
    (hcert : cellUpper l u n ≤ B) :
    (∫ t in (l:ℝ)..(u:ℝ), removedKernel t) ≤ (B:ℝ) := by
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have hluR : (l:ℝ) < (u:ℝ) := by exact_mod_cast hlu
  have huR : (u:ℝ) < 1 := by exact_mod_cast hu
  have hu0 : 0 < (u:ℝ) := hlR.trans hluR
  have hpoint (t : ℝ) (ht : t ∈ Ioo (l:ℝ) (u:ℝ)) :
      removedKernel t = ((n:ℝ)/2^80)*(4/(((1/2:ℝ)+(-1/2)*t)*t)) := by
    have ht0 : 0 < t := hlR.trans ht.1
    have hqu : (1-(u:ℝ))/(2*(u:ℝ)) < (1-t)/(2*t) := by
      apply (div_lt_div_iff₀ (by positivity : (0:ℝ) < 2*(u:ℝ))
        (by positivity : (0:ℝ) < 2*t)).mpr
      nlinarith only [ht.2]
    have hql : (1-t)/(2*t) < (1-(l:ℝ))/(2*(l:ℝ)) := by
      apply (div_lt_div_iff₀ (by positivity : (0:ℝ) < 2*t)
        (by positivity : (0:ℝ) < 2*(l:ℝ))).mpr
      nlinarith only [ht.1]
    have h1 : floorGrid i.val < (1-t)/(2*t) := hlo.trans_lt hqu
    have h2 : (1-t)/(2*t) < floorGrid (i.val+1) := hql.trans_le hhi
    have htab : H248 ((1-t)/(2*t)) = (n:ℝ)/2^80 := by
      calc
        _ = floorValue H248Numerators i :=
          upperFloor_eq_floorValue_on_open_cell H248Numerators i
            ⟨hg1.trans h1.le, h2.le.trans hg5⟩ ⟨h1,h2⟩
        _ = _ := by rw [floorValue, hn]
    rw [removedKernel, htab]
  have hR : 1 ≤ cellRatio l u := by
    unfold cellRatio
    apply (le_div_iff₀ (mul_pos hl
      (by linarith only [hu] : (0:ℚ) < 1/2+(-1/2)*u))).mpr
    nlinarith only [hlu]
  have hcast : (cellRatio l u:ℝ) =
      (u:ℝ)*((1/2:ℝ)+(-1/2)*(l:ℝ))/((l:ℝ)*((1/2:ℝ)+(-1/2)*(u:ℝ))) := by
    unfold cellRatio
    push_cast
    rfl
  have hlog := (log_bounds 6 (cellRatio l u+1) (by linarith)).2
  push_cast at hlog
  have hlog' : Real.log (cellRatio l u:ℝ) ≤ (logUpper 6 (cellRatio l u+1):ℝ) := by
    simpa only [show (cellRatio l u:ℝ)+1-1 = (cellRatio l u:ℝ) by ring] using hlog
  have hfac : 0 ≤ ((n:ℝ)/2^80)*8 := by
    have hnR : (0:ℝ) ≤ n := by exact_mod_cast hn0
    positivity
  have heq : (∫ t in (l:ℝ)..(u:ℝ), removedKernel t) =
      ((n:ℝ)/2^80)*8*Real.log (cellRatio l u:ℝ) := by
    calc
      _ = ∫ t in Ioo (l:ℝ) (u:ℝ), removedKernel t := by
        rw [intervalIntegral.integral_of_le hluR.le, integral_Ioc_eq_integral_Ioo]
      _ = ∫ t in Ioo (l:ℝ) (u:ℝ),
          ((n:ℝ)/2^80)*(4/(((1/2:ℝ)+(-1/2)*t)*t)) :=
        setIntegral_congr_fun measurableSet_Ioo hpoint
      _ = ((n:ℝ)/2^80)*(∫ t in (l:ℝ)..(u:ℝ), 4/(((1/2:ℝ)+(-1/2)*t)*t)) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hluR.le,
          integral_Ioc_eq_integral_Ioo]
      _ = _ := by
        rw [affine_weight_interval_integral_log_ratio
          (by norm_num : (0:ℝ) < 1/2) hlR hluR.le
          (by linarith only [hluR, huR]) (by linarith only [huR]), hcast]
        ring
  rw [heq]
  have hcmp : (cellUpper l u n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hcert
  apply (mul_le_mul_of_nonneg_left hlog' hfac).trans_eq ?_ |>.trans hcmp
  simp only [cellUpper, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_ofNat]

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Original frozen piece 148: [25/224, 25/223]. -/
private theorem cell148 :
    (∫ t in (25/224:ℝ)..(25/223:ℝ), removedKernel t) ≤
      (331639518555694593638530595728:ℝ)/2^112 := by
  have h := removed_cell_le (25/224:ℚ) (25/223:ℚ)
    (331639518555694593638530595728/2^112:ℚ) (148:Fin 200) 1915914041622659583802
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 147: [25/223, 25/222]. -/
private theorem cell147 :
    (∫ t in (25/223:ℝ)..(25/222:ℝ), removedKernel t) ≤
      (348267007664677817742393366216:ℝ)/2^112 := by
  have h := removed_cell_le (25/223:ℚ) (25/222:ℚ)
    (348267007664677817742393366216/2^112:ℚ) (147:Fin 200) 2001836752327456348714
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 146: [25/222, 25/221]. -/
private theorem cell146 :
    (∫ t in (25/222:ℝ)..(25/221:ℝ), removedKernel t) ≤
      (365611524824190894350464646191:ℝ)/2^112 := by
  have h := removed_cell_le (25/222:ℚ) (25/221:ℚ)
    (365611524824190894350464646191/2^112:ℚ) (146:Fin 200) 2090892218290495151885
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 145: [25/221, 5/44]. -/
private theorem cell145 :
    (∫ t in (25/221:ℝ)..(5/44:ℝ), removedKernel t) ≤
      (383696218258867222680173744217:ℝ)/2^112 := by
  have h := removed_cell_le (25/221:ℚ) (5/44:ℚ)
    (383696218258867222680173744217/2^112:ℚ) (145:Fin 200) 2183149543007254889029
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 144: [5/44, 25/219]. -/
private theorem cell144 :
    (∫ t in (5/44:ℝ)..(25/219:ℝ), removedKernel t) ≤
      (402545061044220914792314800262:ℝ)/2^112 := by
  have h := removed_cell_le (5/44:ℚ) (25/219:ℚ)
    (402545061044220914792314800262/2^112:ℚ) (144:Fin 200) 2278679804374763824534
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 143: [25/219, 25/218]. -/
private theorem cell143 :
    (∫ t in (25/219:ℝ)..(25/218:ℝ), removedKernel t) ≤
      (422182885212832819357186118439:ℝ)/2^112 := by
  have h := removed_cell_le (25/219:ℚ) (25/218:ℚ)
    (422182885212832819357186118439/2^112:ℚ) (143:Fin 200) 2377556126731158831696
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 142: [25/218, 25/217]. -/
private theorem cell142 :
    (∫ t in (25/218:ℝ)..(25/217:ℝ), removedKernel t) ≤
      (442635417503895656302064510017:ℝ)/2^112 := by
  have h := removed_cell_le (25/218:ℚ) (25/217:ℚ)
    (442635417503895656302064510017/2^112:ℚ) (142:Fin 200) 2479853756146369450561
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 141: [25/217, 25/216]. -/
private theorem cell141 :
    (∫ t in (25/217:ℝ)..(25/216:ℝ), removedKernel t) ≤
      (463929316847911140972949147834:ℝ)/2^112 := by
  have h := removed_cell_le (25/217:ℚ) (25/216:ℚ)
    (463929316847911140972949147834/2^112:ℚ) (141:Fin 200) 2585650139140724380353
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 140: [25/216, 5/43]. -/
private theorem cell140 :
    (∫ t in (25/216:ℝ)..(5/43:ℝ), removedKernel t) ≤
      (486092213684234579129709909623:ℝ)/2^112 := by
  have h := removed_cell_le (25/216:ℚ) (5/43:ℚ)
    (486092213684234579129709909623/2^112:ℚ) (140:Fin 200) 2695025005019631308143
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 139: [5/43, 25/214]. -/
private theorem cell139 :
    (∫ t in (5/43:ℝ)..(25/214:ℝ), removedKernel t) ≤
      (509152751215498991540944653028:ℝ)/2^112 := by
  have h := removed_cell_le (5/43:ℚ) (25/214:ℚ)
    (509152751215498991540944653028/2^112:ℚ) (139:Fin 200) 2808060452024681597011
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 138: [25/214, 25/213]. -/
private theorem cell138 :
    (∫ t in (25/214:ℝ)..(25/213:ℝ), removedKernel t) ≤
      (533140628709757626969013492766:ℝ)/2^112 := by
  have h := removed_cell_le (25/214:ℚ) (25/213:ℚ)
    (533140628709757626969013492766/2^112:ℚ) (138:Fin 200) 2924841037514651869055
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 137: [25/213, 25/212]. -/
private theorem cell137 :
    (∫ t in (25/213:ℝ)..(25/212:ℝ), removedKernel t) ≤
      (558086646968500411344508612401:ℝ)/2^112 := by
  have h := removed_cell_le (25/213:ℚ) (25/212:ℚ)
    (558086646968500411344508612401/2^112:ℚ) (137:Fin 200) 3045453872403994525367
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 136: [25/212, 25/211]. -/
private theorem cell136 :
    (∫ t in (25/212:ℝ)..(25/211:ℝ), removedKernel t) ≤
      (584022756086569905719371865740:ℝ)/2^112 := by
  have h := removed_cell_le (25/212:ℚ) (25/211:ℚ)
    (584022756086569905719371865740/2^112:ℚ) (136:Fin 200) 3169988720101616171104
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 135: [25/211, 5/42]. -/
private theorem cell135 :
    (∫ t in (25/211:ℝ)..(5/42:ℝ), removedKernel t) ≤
      (610982105638473338024783147592:ℝ)/2^112 := by
  have h := removed_cell_le (25/211:ℚ) (5/42:ℚ)
    (610982105638473338024783147592/2^112:ℚ) (135:Fin 200) 3298538100209132868502
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 134: [5/42, 25/209]. -/
private theorem cell134 :
    (∫ t in (5/42:ℝ)..(25/209:ℝ), removedKernel t) ≤
      (638999097434711503600908158109:ℝ)/2^112 := by
  have h := removed_cell_le (5/42:ℚ) (25/209:ℚ)
    (638999097434711503600908158109/2^112:ℚ) (134:Fin 200) 3431197397255469888877
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 133: [25/209, 25/208]. -/
private theorem cell133 :
    (∫ t in (25/209:ℝ)..(25/208:ℝ), removedKernel t) ≤
      (668109441001580212458309090962:ℝ)/2^112 := by
  have h := removed_cell_le (25/209:ℚ) (25/208:ℚ)
    (668109441001580212458309090962/2^112:ℚ) (133:Fin 200) 3568064974763757687965
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 132: [25/208, 25/207]. -/
private theorem cell132 :
    (∫ t in (25/208:ℝ)..(25/207:ℝ), removedKernel t) ≤
      (698350211948508628354662838999:ℝ)/2^112 := by
  have h := removed_cell_le (25/208:ℚ) (25/207:ℚ)
    (698350211948508628354662838999/2^112:ℚ) (132:Fin 200) 3709242294967093675432
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 131: [25/207, 25/206]. -/
private theorem cell131 :
    (∫ t in (25/207:ℝ)..(25/206:ℝ), removedKernel t) ≤
      (729759913398450782916442080733:ℝ)/2^112 := by
  have h := removed_cell_le (25/207:ℚ) (25/206:ℚ)
    (729759913398450782916442080733/2^112:ℚ) (131:Fin 200) 3854834044512032839549
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 130: [25/206, 5/41]. -/
private theorem cell130 :
    (∫ t in (25/206:ℝ)..(5/41:ℝ), removedKernel t) ≤
      (762378540669218320529138594165:ℝ)/2^112 := by
  have h := removed_cell_le (25/206:ℚ) (5/41:ℚ)
    (762378540669218320529138594165/2^112:ℚ) (130:Fin 200) 4004948266512796200686
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 129: [5/41, 25/204]. -/
private theorem cell129 :
    (∫ t in (5/41:ℝ)..(25/204:ℝ), removedKernel t) ≤
      (796247649407018588214065593039:ℝ)/2^112 := by
  have h := removed_cell_le (5/41:ℚ) (25/204:ℚ)
    (796247649407018588214065593039/2^112:ℚ) (129:Fin 200) 4159696499345317879532
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 128: [25/204, 25/203]. -/
private theorem cell128 :
    (∫ t in (25/204:ℝ)..(25/203:ℝ), removedKernel t) ≤
      (831410427387935785506298654465:ℝ)/2^112 := by
  have h := removed_cell_le (25/204:ℚ) (25/203:ℚ)
    (831410427387935785506298654465/2^112:ℚ) (128:Fin 200) 4319193922598581458510
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 127: [25/203, 25/202]. -/
private theorem cell127 :
    (∫ t in (25/203:ℝ)..(25/202:ℝ), removedKernel t) ≤
      (867911770218767128772703712817:ℝ)/2^112 := by
  have h := removed_cell_le (25/203:ℚ) (25/202:ℚ)
    (867911770218767128772703712817/2^112:ℚ) (127:Fin 200) 4483559510631437445712
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 126: [25/202, 25/201]. -/
private theorem cell126 :
    (∫ t in (25/202:ℝ)..(25/201:ℝ), removedKernel t) ≤
      (905798361185614970701420695893:ℝ)/2^112 := by
  have h := removed_cell_le (25/202:ℚ) (25/201:ℚ)
    (905798361185614970701420695893/2^112:ℚ) (126:Fin 200) 4652916194216482738252
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 125: [25/201, 1/8]. -/
private theorem cell125 :
    (∫ t in (25/201:ℝ)..(1/8:ℝ), removedKernel t) ≤
      (945118755517065997325806466423:ℝ)/2^112 := by
  have h := removed_cell_le (25/201:ℚ) (1/8:ℚ)
    (945118755517065997325806466423/2^112:ℚ) (125:Fin 200) 4827391030788883243848
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 124: [1/8, 25/199]. -/
private theorem cell124 :
    (∫ t in (1/8:ℝ)..(25/199:ℝ), removedKernel t) ≤
      (985923469348800298571823838928:ℝ)/2^112 := by
  have h := removed_cell_le (1/8:ℚ) (25/199:ℚ)
    (985923469348800298571823838928/2^112:ℚ) (124:Fin 200) 5007115383857525321012
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 123: [25/199, 25/198]. -/
private theorem cell123 :
    (∫ t in (25/199:ℝ)..(25/198:ℝ), removedKernel t) ≤
      (1028265073698222133573711992437:ℝ)/2^112 := by
  have h := removed_cell_le (25/199:ℚ) (25/198:ℚ)
    (1028265073698222133573711992437/2^112:ℚ) (123:Fin 200) 5192225112178917174868
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 122: [25/198, 25/197]. -/
private theorem cell122 :
    (∫ t in (25/198:ℝ)..(25/197:ℝ), removedKernel t) ≤
      (1072198293781363964561701584093:ℝ)/2^112 := by
  have h := removed_cell_le (25/198:ℚ) (25/197:ℚ)
    (1072198293781363964561701584093/2^112:ℚ) (122:Fin 200) 5382860769341192572631
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 121: [25/197, 25/196]. -/
private theorem cell121 :
    (∫ t in (25/197:ℝ)..(25/196:ℝ), removedKernel t) ≤
      (1117780114030078933094589761439:ℝ)/2^112 := by
  have h := removed_cell_le (25/197:ℚ) (25/196:ℚ)
    (1117780114030078933094589761439/2^112:ℚ) (121:Fin 200) 5579167814456804040476
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 120: [25/196, 5/39]. -/
private theorem cell120 :
    (∫ t in (25/196:ℝ)..(5/39:ℝ), removedKernel t) ≤
      (1165069889195619811173496603024:ℝ)/2^112 := by
  have h := removed_cell_le (25/196:ℚ) (5/39:ℚ)
    (1165069889195619811173496603024/2^112:ℚ) (120:Fin 200) 5781296834718487679436
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 119: [5/39, 25/194]. -/
private theorem cell119 :
    (∫ t in (5/39:ℝ)..(25/194:ℝ), removedKernel t) ≤
      (1214129461955345196220641030140:ℝ)/2^112 := by
  have h := removed_cell_le (5/39:ℚ) (25/194:ℚ)
    (1214129461955345196220641030140/2^112:ℚ) (119:Fin 200) 5989403780634348887652
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 118: [25/194, 25/193]. -/
private theorem cell118 :
    (∫ t in (25/194:ℝ)..(25/193:ℝ), removedKernel t) ≤
      (1265023287472765504617307916941:ℝ)/2^112 := by
  have h := removed_cell_le (25/194:ℚ) (25/193:ℚ)
    (1265023287472765504617307916941/2^112:ℚ) (118:Fin 200) 6203650214825032584385
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 117: [25/193, 25/192]. -/
private theorem cell117 :
    (∫ t in (25/193:ℝ)..(25/192:ℝ), removedKernel t) ≤
      (1317818565397743722465322850447:ℝ)/2^112 := by
  have h := removed_cell_le (25/193:ℚ) (25/192:ℚ)
    (1317818565397743722465322850447/2^112:ℚ) (117:Fin 200) 6424203575339549741990
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 116: [25/192, 25/191]. -/
private theorem cell116 :
    (∫ t in (25/192:ℝ)..(25/191:ℝ), removedKernel t) ≤
      (1372585379833737288366139114982:ℝ)/2^112 := by
  have h := removed_cell_le (25/192:ℚ) (25/191:ℚ)
    (1372585379833737288366139114982/2^112:ℚ) (116:Fin 200) 6651237454527162789358
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 115: [25/191, 5/38]. -/
private theorem cell115 :
    (∫ t in (25/191:ℝ)..(5/38:ℝ), removedKernel t) ≤
      (1429396847842888238968375190278:ℝ)/2^112 := by
  have h := removed_cell_le (25/191:ℚ) (5/38:ℚ)
    (1429396847842888238968375190278/2^112:ℚ) (115:Fin 200) 6884931894591608044155
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 114: [5/38, 25/189]. -/
private theorem cell114 :
    (∫ t in (5/38:ℝ)..(25/189:ℝ), removedKernel t) ≤
      (1488329277107967012717729873921:ℝ)/2^112 := by
  have h := removed_cell_le (5/38:ℚ) (25/189:ℚ)
    (1488329277107967012717729873921/2^112:ℚ) (114:Fin 200) 7125473701051783334790
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 113: [25/189, 25/188]. -/
private theorem cell113 :
    (∫ t in (25/189:ℝ)..(25/188:ℝ), removedKernel t) ≤
      (1549462333423133936303666849904:ℝ)/2^112 := by
  have h := removed_cell_le (25/189:ℚ) (25/188:ℚ)
    (1549462333423133936303666849904/2^112:ℚ) (113:Fin 200) 7373056775440906108621
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 112: [25/188, 25/187]. -/
private theorem cell112 :
    (∫ t in (25/188:ℝ)..(25/187:ℝ), removedKernel t) ≤
      (1612879218743746904303090523682:ℝ)/2^112 := by
  have h := removed_cell_le (25/188:ℚ) (25/187:ℚ)
    (1612879218743746904303090523682/2^112:ℚ) (112:Fin 200) 7627882468695245961500
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 111: [25/187, 25/186]. -/
private theorem cell111 :
    (∫ t in (25/187:ℝ)..(25/186:ℝ), removedKernel t) ≤
      (1678666860589631488955060974659:ℝ)/2^112 := by
  have h := removed_cell_le (25/187:ℚ) (25/186:ℚ)
    (1678666860589631488955060974659/2^112:ℚ) (111:Fin 200) 7890159956815213305548
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 110: [25/186, 5/37]. -/
private theorem cell110 :
    (∫ t in (25/186:ℝ)..(5/37:ℝ), removedKernel t) ≤
      (1746916113667040755583966109261:ℝ)/2^112 := by
  have h := removed_cell_le (25/186:ℚ) (5/37:ℚ)
    (1746916113667040755583966109261/2^112:ℚ) (110:Fin 200) 8160106640527389054497
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 109: [5/37, 25/184]. -/
private theorem cell109 :
    (∫ t in (5/37:ℝ)..(25/184:ℝ), removedKernel t) ≤
      (1817721974652761798157551902172:ℝ)/2^112 := by
  have h := removed_cell_le (5/37:ℚ) (25/184:ℚ)
    (1817721974652761798157551902172/2^112:ℚ) (109:Fin 200) 8437948570837773326071
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 108: [25/184, 25/183]. -/
private theorem cell108 :
    (∫ t in (25/184:ℝ)..(25/183:ℝ), removedKernel t) ≤
      (1891183811170379960734999093824:ℝ)/2^112 := by
  have h := removed_cell_le (25/184:ℚ) (25/183:ℚ)
    (1891183811170379960734999093824/2^112:ℚ) (108:Fin 200) 8723920902546132170756
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 107: [25/183, 25/182]. -/
private theorem cell107 :
    (∫ t in (25/183:ℝ)..(25/182:ℝ), removedKernel t) ≤
      (1967405606084622916434139665634:ℝ)/2^112 := by
  have h := removed_cell_le (25/183:ℚ) (25/182:ℚ)
    (1967405606084622916434139665634/2^112:ℚ) (107:Fin 200) 9018268377991142852039
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 106: [25/182, 25/181]. -/
private theorem cell106 :
    (∫ t in (25/182:ℝ)..(25/181:ℝ), removedKernel t) ≤
      (2046496218346156326270328693686:ℝ)/2^112 := by
  have h := removed_cell_le (25/182:ℚ) (25/181:ℚ)
    (2046496218346156326270328693686/2^112:ℚ) (106:Fin 200) 9321245843518736437131
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 105: [25/181, 5/36]. -/
private theorem cell105 :
    (∫ t in (25/181:ℝ)..(5/36:ℝ), removedKernel t) ≤
      (2128569661737544085297159206315:ℝ)/2^112 := by
  have h := removed_cell_le (25/181:ℚ) (5/36:ℚ)
    (2128569661737544085297159206315/2^112:ℚ) (105:Fin 200) 9633118801414669264929
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 104: [5/36, 25/179]. -/
private theorem cell104 :
    (∫ t in (5/36:ℝ)..(25/179:ℝ), removedKernel t) ≤
      (2213745403002873618086768035835:ℝ)/2^112 := by
  have h := removed_cell_le (5/36:ℚ) (25/179:ℚ)
    (2213745403002873618086768035835/2^112:ℚ) (104:Fin 200) 9954164000320450822109
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 103: [25/179, 25/178]. -/
private theorem cell103 :
    (∫ t in (25/179:ℝ)..(25/178:ℝ), removedKernel t) ≤
      (2302148680990569966326832726778:ℝ)/2^112 := by
  have h := removed_cell_le (25/179:ℚ) (25/178:ℚ)
    (2302148680990569966326832726778/2^112:ℚ) (103:Fin 200) 10284670067463396451008
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 102: [25/178, 25/177]. -/
private theorem cell102 :
    (∫ t in (25/178:ℝ)..(25/177:ℝ), removedKernel t) ≤
      (2393910848603247151119951590835:ℝ)/2^112 := by
  have h := removed_cell_le (25/178:ℚ) (25/177:ℚ)
    (2393910848603247151119951590835/2^112:ℚ) (102:Fin 200) 10624938186381492828769
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 101: [25/177, 25/176]. -/
private theorem cell101 :
    (∫ t in (25/177:ℝ)..(25/176:ℝ), removedKernel t) ≤
      (2489169739532461855472457340789:ℝ)/2^112 := by
  have h := removed_cell_le (25/177:ℚ) (25/176:ℚ)
    (2489169739532461855472457340789/2^112:ℚ) (101:Fin 200) 10975282824217466498546
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 100: [25/176, 1/7]. -/
private theorem cell100 :
    (∫ t in (25/176:ℝ)..(1/7:ℝ), removedKernel t) ≤
      (2588070061962716470226125647204:ℝ)/2^112 := by
  have h := removed_cell_le (25/176:ℚ) (1/7:ℚ)
    (2588070061962716470226125647204/2^112:ℚ) (100:Fin 200) 11336032513100348508513
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 99: [1/7, 25/174]. -/
private theorem cell99 :
    (∫ t in (1/7:ℝ)..(25/174:ℝ), removedKernel t) ≤
      (2690763821661233311123968988988:ℝ)/2^112 := by
  have h := removed_cell_le (1/7:ℚ) (25/174:ℚ)
    (2690763821661233311123968988988/2^112:ℚ) (99:Fin 200) 11707530690634435213465
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 98: [25/174, 25/173]. -/
private theorem cell98 :
    (∫ t in (25/174:ℝ)..(25/173:ℝ), removedKernel t) ≤
      (2708883579843866365347435854580:ℝ)/2^112 := by
  have h := removed_cell_le (25/174:ℚ) (25/173:ℚ)
    (2708883579843866365347435854580/2^112:ℚ) (98:Fin 200) 11707530690634435213465
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 97: [25/173, 25/172]. -/
private theorem cell97 :
    (∫ t in (25/173:ℝ)..(25/172:ℝ), removedKernel t) ≤
      (2727249032467209764206412457002:ℝ)/2^112 := by
  have h := removed_cell_le (25/173:ℚ) (25/172:ℚ)
    (2727249032467209764206412457002/2^112:ℚ) (97:Fin 200) 11707530690634435213465
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 96: [25/172, 25/171]. -/
private theorem cell96 :
    (∫ t in (25/172:ℝ)..(25/171:ℝ), removedKernel t) ≤
      (2745865210894093766606586098427:ℝ)/2^112 := by
  have h := removed_cell_le (25/172:ℚ) (25/171:ℚ)
    (2745865210894093766606586098427/2^112:ℚ) (96:Fin 200) 11707530690634435213465
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 95: [25/171, 5/34]. -/
private theorem cell95 :
    (∫ t in (25/171:ℝ)..(5/34:ℝ), removedKernel t) ≤
      (2764737284809287417080392984394:ℝ)/2^112 := by
  have h := removed_cell_le (25/171:ℚ) (5/34:ℚ)
    (2764737284809287417080392984394/2^112:ℚ) (95:Fin 200) 11707530690634435213465
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 94: [5/34, 25/169]. -/
private theorem cell94 :
    (∫ t in (5/34:ℝ)..(25/169:ℝ), removedKernel t) ≤
      (2886638729206106319081211483063:ℝ)/2^112 := by
  have h := removed_cell_le (5/34:ℚ) (25/169:ℚ)
    (2886638729206106319081211483063/2^112:ℚ) (94:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 93: [25/169, 25/168]. -/
private theorem cell93 :
    (∫ t in (25/169:ℝ)..(25/168:ℝ), removedKernel t) ≤
      (2906754840788541935495938835734:ℝ)/2^112 := by
  have h := removed_cell_le (25/169:ℚ) (25/168:ℚ)
    (2906754840788541935495938835734/2^112:ℚ) (93:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 92: [25/168, 25/167]. -/
private theorem cell92 :
    (∫ t in (25/168:ℝ)..(25/167:ℝ), removedKernel t) ≤
      (2927153287213457160821207603846:ℝ)/2^112 := by
  have h := removed_cell_le (25/168:ℚ) (25/167:ℚ)
    (2927153287213457160821207603846/2^112:ℚ) (92:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 91: [25/167, 25/166]. -/
private theorem cell91 :
    (∫ t in (25/167:ℝ)..(25/166:ℝ), removedKernel t) ≤
      (2947840054477188436062486870931:ℝ)/2^112 := by
  have h := removed_cell_le (25/167:ℚ) (25/166:ℚ)
    (2947840054477188436062486870931/2^112:ℚ) (91:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 90: [25/166, 5/33]. -/
private theorem cell90 :
    (∫ t in (25/166:ℝ)..(5/33:ℝ), removedKernel t) ≤
      (2968821298999443760199726688088:ℝ)/2^112 := by
  have h := removed_cell_le (25/166:ℚ) (5/33:ℚ)
    (2968821298999443760199726688088/2^112:ℚ) (90:Fin 200) 12139720831670263839706
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

/-- Original frozen piece 89: [5/33, 19/125]. -/
private theorem cell89 :
    (∫ t in (5/33:ℝ)..(19/125:ℝ), removedKernel t) ≤
      (1953218508911119277384191967878:ℝ)/2^112 := by
  have h := removed_cell_le (5/33:ℚ) (19/125:ℚ)
    (1953218508911119277384191967878/2^112:ℚ) (89:Fin 200) 15092632414667983124207
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by norm_num [floorGrid]) (by norm_num [floorGrid])
    (by decide) (by norm_num) (by decide_cbv)
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using h

private theorem group01_03 :
    (∫ t in (25/223:ℝ)..(25/221:ℝ), removedKernel t) ≤
      (713878532488868712092858012407:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/223) (25/222) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/222) (25/221) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell147, cell146]

private theorem group00_03 :
    (∫ t in (25/224:ℝ)..(25/221:ℝ), removedKernel t) ≤
      (1045518051044563305731388608135:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/224) (25/223) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/223) (25/221) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell148, group01_03]

private theorem group03_05 :
    (∫ t in (25/221:ℝ)..(25/219:ℝ), removedKernel t) ≤
      (786241279303088137472488544479:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/221) (5/44) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/44) (25/219) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell145, cell144]

private theorem group05_07 :
    (∫ t in (25/219:ℝ)..(25/217:ℝ), removedKernel t) ≤
      (864818302716728475659250628456:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/219) (25/218) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/218) (25/217) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell143, cell142]

private theorem group03_07 :
    (∫ t in (25/221:ℝ)..(25/217:ℝ), removedKernel t) ≤
      (1651059582019816613131739172935:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/221) (25/219) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/219) (25/217) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group03_05, group05_07]

private theorem group00_07 :
    (∫ t in (25/224:ℝ)..(25/217:ℝ), removedKernel t) ≤
      (2696577633064379918863127781070:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/224) (25/221) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/221) (25/217) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group00_03, group03_07]

private theorem group07_09 :
    (∫ t in (25/217:ℝ)..(5/43:ℝ), removedKernel t) ≤
      (950021530532145720102659057457:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/217) (25/216) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/216) (5/43) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell141, cell140]

private theorem group09_11 :
    (∫ t in (5/43:ℝ)..(25/213:ℝ), removedKernel t) ≤
      (1042293379925256618509958145794:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (5/43) (25/214) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/214) (25/213) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell139, cell138]

private theorem group07_11 :
    (∫ t in (25/217:ℝ)..(25/213:ℝ), removedKernel t) ≤
      (1992314910457402338612617203251:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/217) (5/43) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/43) (25/213) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group07_09, group09_11]

private theorem group11_13 :
    (∫ t in (25/213:ℝ)..(25/211:ℝ), removedKernel t) ≤
      (1142109403055070317063880478141:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/213) (25/212) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/212) (25/211) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell137, cell136]

private theorem group13_15 :
    (∫ t in (25/211:ℝ)..(25/209:ℝ), removedKernel t) ≤
      (1249981203073184841625691305701:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/211) (5/42) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/42) (25/209) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell135, cell134]

private theorem group11_15 :
    (∫ t in (25/213:ℝ)..(25/209:ℝ), removedKernel t) ≤
      (2392090606128255158689571783842:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/213) (25/211) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/211) (25/209) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group11_13, group13_15]

private theorem group07_15 :
    (∫ t in (25/217:ℝ)..(25/209:ℝ), removedKernel t) ≤
      (4384405516585657497302188987093:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/217) (25/213) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/213) (25/209) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group07_11, group11_15]

private theorem group00_15 :
    (∫ t in (25/224:ℝ)..(25/209:ℝ), removedKernel t) ≤
      (7080983149650037416165316768163:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/224) (25/217) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/217) (25/209) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group00_07, group07_15]

private theorem group16_18 :
    (∫ t in (25/208:ℝ)..(25/206:ℝ), removedKernel t) ≤
      (1428110125346959411271104919732:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/208) (25/207) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/207) (25/206) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell132, cell131]

private theorem group15_18 :
    (∫ t in (25/209:ℝ)..(25/206:ℝ), removedKernel t) ≤
      (2096219566348539623729414010694:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/209) (25/208) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/208) (25/206) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell133, group16_18]

private theorem group18_20 :
    (∫ t in (25/206:ℝ)..(25/204:ℝ), removedKernel t) ≤
      (1558626190076236908743204187204:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/206) (5/41) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/41) (25/204) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell130, cell129]

private theorem group20_22 :
    (∫ t in (25/204:ℝ)..(25/202:ℝ), removedKernel t) ≤
      (1699322197606702914279002367282:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/204) (25/203) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/203) (25/202) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell128, cell127]

private theorem group18_22 :
    (∫ t in (25/206:ℝ)..(25/202:ℝ), removedKernel t) ≤
      (3257948387682939823022206554486:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/206) (25/204) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/204) (25/202) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group18_20, group20_22]

private theorem group15_22 :
    (∫ t in (25/209:ℝ)..(25/202:ℝ), removedKernel t) ≤
      (5354167954031479446751620565180:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/209) (25/206) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/206) (25/202) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group15_18, group18_22]

private theorem group22_24 :
    (∫ t in (25/202:ℝ)..(1/8:ℝ), removedKernel t) ≤
      (1850917116702680968027227162316:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/202) (25/201) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/201) (1/8) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell126, cell125]

private theorem group24_26 :
    (∫ t in (1/8:ℝ)..(25/198:ℝ), removedKernel t) ≤
      (2014188543047022432145535831365:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (1/8) (25/199) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/199) (25/198) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell124, cell123]

private theorem group22_26 :
    (∫ t in (25/202:ℝ)..(25/198:ℝ), removedKernel t) ≤
      (3865105659749703400172762993681:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/202) (1/8) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (1/8) (25/198) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group22_24, group24_26]

private theorem group26_28 :
    (∫ t in (25/198:ℝ)..(25/196:ℝ), removedKernel t) ≤
      (2189978407811442897656291345532:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/198) (25/197) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/197) (25/196) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell122, cell121]

private theorem group28_30 :
    (∫ t in (25/196:ℝ)..(25/194:ℝ), removedKernel t) ≤
      (2379199351150965007394137633164:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/196) (5/39) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/39) (25/194) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell120, cell119]

private theorem group26_30 :
    (∫ t in (25/198:ℝ)..(25/194:ℝ), removedKernel t) ≤
      (4569177758962407905050428978696:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/198) (25/196) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/196) (25/194) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group26_28, group28_30]

private theorem group22_30 :
    (∫ t in (25/202:ℝ)..(25/194:ℝ), removedKernel t) ≤
      (8434283418712111305223191972377:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/202) (25/198) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/198) (25/194) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group22_26, group26_30]

private theorem group15_30 :
    (∫ t in (25/209:ℝ)..(25/194:ℝ), removedKernel t) ≤
      (13788451372743590751974812537557:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/209) (25/202) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/202) (25/194) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group15_22, group22_30]

private theorem group00_30 :
    (∫ t in (25/224:ℝ)..(25/194:ℝ), removedKernel t) ≤
      (20869434522393628168140129305720:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/224) (25/209) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/209) (25/194) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group00_15, group15_30]

private theorem group31_33 :
    (∫ t in (25/193:ℝ)..(25/191:ℝ), removedKernel t) ≤
      (2690403945231481010831461965429:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/193) (25/192) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/192) (25/191) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell117, cell116]

private theorem group30_33 :
    (∫ t in (25/194:ℝ)..(25/191:ℝ), removedKernel t) ≤
      (3955427232704246515448769882370:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/194) (25/193) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/193) (25/191) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell118, group31_33]

private theorem group33_35 :
    (∫ t in (25/191:ℝ)..(25/189:ℝ), removedKernel t) ≤
      (2917726124950855251686105064199:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/191) (5/38) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/38) (25/189) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell115, cell114]

private theorem group35_37 :
    (∫ t in (25/189:ℝ)..(25/187:ℝ), removedKernel t) ≤
      (3162341552166880840606757373586:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/189) (25/188) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/188) (25/187) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell113, cell112]

private theorem group33_37 :
    (∫ t in (25/191:ℝ)..(25/187:ℝ), removedKernel t) ≤
      (6080067677117736092292862437785:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/191) (25/189) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/189) (25/187) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group33_35, group35_37]

private theorem group30_37 :
    (∫ t in (25/194:ℝ)..(25/187:ℝ), removedKernel t) ≤
      (10035494909821982607741632320155:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/194) (25/191) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/191) (25/187) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group30_33, group33_37]

private theorem group37_39 :
    (∫ t in (25/187:ℝ)..(5/37:ℝ), removedKernel t) ≤
      (3425582974256672244539027083920:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/187) (25/186) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/186) (5/37) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell111, cell110]

private theorem group39_41 :
    (∫ t in (5/37:ℝ)..(25/183:ℝ), removedKernel t) ≤
      (3708905785823141758892550995996:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (5/37) (25/184) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/184) (25/183) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell109, cell108]

private theorem group37_41 :
    (∫ t in (25/187:ℝ)..(25/183:ℝ), removedKernel t) ≤
      (7134488760079814003431578079916:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/187) (5/37) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/37) (25/183) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group37_39, group39_41]

private theorem group41_43 :
    (∫ t in (25/183:ℝ)..(25/181:ℝ), removedKernel t) ≤
      (4013901824430779242704468359320:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/183) (25/182) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/182) (25/181) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell107, cell106]

private theorem group43_45 :
    (∫ t in (25/181:ℝ)..(25/179:ℝ), removedKernel t) ≤
      (4342315064740417703383927242150:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/181) (5/36) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/36) (25/179) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell105, cell104]

private theorem group41_45 :
    (∫ t in (25/183:ℝ)..(25/179:ℝ), removedKernel t) ≤
      (8356216889171196946088395601470:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/183) (25/181) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/181) (25/179) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group41_43, group43_45]

private theorem group37_45 :
    (∫ t in (25/187:ℝ)..(25/179:ℝ), removedKernel t) ≤
      (15490705649251010949519973681386:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/187) (25/183) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/183) (25/179) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group37_41, group41_45]

private theorem group30_45 :
    (∫ t in (25/194:ℝ)..(25/179:ℝ), removedKernel t) ≤
      (25526200559072993557261606001541:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/194) (25/187) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/187) (25/179) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group30_37, group37_45]

private theorem group46_48 :
    (∫ t in (25/178:ℝ)..(25/176:ℝ), removedKernel t) ≤
      (4883080588135709006592408931624:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/178) (25/177) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/177) (25/176) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell102, cell101]

private theorem group45_48 :
    (∫ t in (25/179:ℝ)..(25/176:ℝ), removedKernel t) ≤
      (7185229269126278972919241658402:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/179) (25/178) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/178) (25/176) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell103, group46_48]

private theorem group48_50 :
    (∫ t in (25/176:ℝ)..(25/174:ℝ), removedKernel t) ≤
      (5278833883623949781350094636192:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/176) (1/7) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (1/7) (25/174) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell100, cell99]

private theorem group50_52 :
    (∫ t in (25/174:ℝ)..(25/172:ℝ), removedKernel t) ≤
      (5436132612311076129553848311582:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/174) (25/173) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/173) (25/172) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell98, cell97]

private theorem group48_52 :
    (∫ t in (25/176:ℝ)..(25/172:ℝ), removedKernel t) ≤
      (10714966495935025910903942947774:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/176) (25/174) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/174) (25/172) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group48_50, group50_52]

private theorem group45_52 :
    (∫ t in (25/179:ℝ)..(25/172:ℝ), removedKernel t) ≤
      (17900195765061304883823184606176:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/179) (25/176) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/176) (25/172) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group45_48, group48_52]

private theorem group52_54 :
    (∫ t in (25/172:ℝ)..(5/34:ℝ), removedKernel t) ≤
      (5510602495703381183686979082821:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/172) (25/171) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/171) (5/34) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell96, cell95]

private theorem group54_56 :
    (∫ t in (5/34:ℝ)..(25/168:ℝ), removedKernel t) ≤
      (5793393569994648254577150318797:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (5/34) (25/169) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/169) (25/168) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell94, cell93]

private theorem group52_56 :
    (∫ t in (25/172:ℝ)..(25/168:ℝ), removedKernel t) ≤
      (11303996065698029438264129401618:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/172) (5/34) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/34) (25/168) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group52_54, group54_56]

private theorem group56_58 :
    (∫ t in (25/168:ℝ)..(25/166:ℝ), removedKernel t) ≤
      (5874993341690645596883694474777:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/168) (25/167) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/167) (25/166) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell92, cell91]

private theorem group58_60 :
    (∫ t in (25/166:ℝ)..(19/125:ℝ), removedKernel t) ≤
      (4922039807910563037583918655966:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/166) (5/33) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (5/33) (19/125) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [cell90, cell89]

private theorem group56_60 :
    (∫ t in (25/168:ℝ)..(19/125:ℝ), removedKernel t) ≤
      (10797033149601208634467613130743:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/168) (25/166) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/166) (19/125) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group56_58, group58_60]

private theorem group52_60 :
    (∫ t in (25/172:ℝ)..(19/125:ℝ), removedKernel t) ≤
      (22101029215299238072731742532361:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/172) (25/168) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/168) (19/125) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group52_56, group56_60]

private theorem group45_60 :
    (∫ t in (25/179:ℝ)..(19/125:ℝ), removedKernel t) ≤
      (40001224980360542956554927138537:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/179) (25/172) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/172) (19/125) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group45_52, group52_60]

private theorem group30_60 :
    (∫ t in (25/194:ℝ)..(19/125:ℝ), removedKernel t) ≤
      (65527425539433536513816533140078:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/194) (25/179) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/179) (19/125) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group30_45, group45_60]

private theorem group00_60 :
    (∫ t in (25/224:ℝ)..(19/125:ℝ), removedKernel t) ≤
      (86396860061827164681956662445798:ℝ)/2^112 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (removedKernel_integrable (25/224) (25/194) (by norm_num) (by norm_num) (by norm_num))
    (removedKernel_integrable (25/194) (19/125) (by norm_num) (by norm_num) (by norm_num))]
  linarith only [group00_30, group30_60]

/-- The entire original removed H248 correction is bounded by its original
saved upper endpoint. The factor four belongs to H_rem before the outer
Chen quarter; neither the table nor the endpoint budget is replaced. -/
theorem original_removedH248_integral_le :
    4 * (∫ t in (25/224:ℝ)..(19/125:ℝ),
      H248 ((1-t)/(2*t)) / (t*(1-t)/2)) ≤
        P5OriginalCoefficientArithmetic.removedH248 := by
  have heq : (fun t : ℝ => 4 * (H248 ((1-t)/(2*t)) / (t*(1-t)/2))) =
      removedKernel := by
    funext t
    unfold removedKernel
    have hden : ((1/2:ℝ)+(-1/2)*t)*t = t*(1-t)/2 := by ring
    rw [hden]
    ring
  rw [← intervalIntegral.integral_const_mul, heq]
  exact group00_60.trans (by norm_num [P5OriginalCoefficientArithmetic.removedH248])

end
end ImbalancedChen.P5OriginalRemovedH248Bound

