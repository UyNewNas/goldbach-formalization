import ImbalancedChen.P2OriginalCompactPrimitive2DSoundness
import ImbalancedChen.P2ContinuousSieveRational

/-! Actual Q80 records from the fixed 16384-grid producer, indices
32768..32800. Four rational log terms suffice for these first 32 cells,
so the pilot can be accepted without the larger delayed-table reader. -/

namespace ImbalancedChen.P2OriginalCompactPrimitive2DPrefixPilot

noncomputable section
open P2OriginalCompactPrimitive2DSoundness
open P2ContinuousSieveRational
open OriginalU2CoupledRecurrenceSourceOnly

def endpointLo (i : ℕ) : ℤ :=
  [0, 36891236462130190143, 73777970011745298770, 110660201335838809010, 147537931121270051777, 184411160054764238514, 221279888822912493931, 258144118112171888724, 295003848608865472291, 331859080999182305438, 368709815969177493075, 405556054204772216897, 442397796391753768062, 479235043215775579859, 516067795362357260359, 552896053516884625066, 589719818364609729553, 626539090590650902085, 663353870879992776243, 700164159917486323523, 736969958387848885944, 773771266975664208627, 810568086365382472380, 847360417241320326263, 884148260287660920149, 920931616188453937273, 957710485627615626771, 994484869288928836212, 1031254767856043044118, 1068020182012474392474, 1104781112441605719228, 1141537559826686590786, 1178289524850833334490].getD i 0

def midHi (i : ℕ) : ℤ :=
  [18446181166703050922, 55335166143949574526, 92219648552184746189, 129099629078334971270, 165975108409192519285, 202846087231415556648, 239712566231528179401, 276574546095920445929, 313432027510848409674, 350285011162434151833, 387133497736665814048, 423977487919397631088, 460816982396349963514, 497651981853109330351, 534482486975128441727, 571308498447726231523, 608130016956087890000, 644947043185264896425, 681759577820175051680, 718567621545602510866, 755371175046197815899, 792170239006477928088, 828964814110826260712, 865754901043492711583, 902540500488593695602, 939321613130112177302, 976098239651897703382, 1012870380737666435235, 1049638037071001181464, 1086401209335351430382, 1123159898214033382517, 1159914104390229983092].getD i 0

def midpoint (i : ℕ) : ℚ := (grid i+grid (i+1))/2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem endpoint_guards :
    ∀ i : Fin 33, (endpointLo i.val : ℚ)/(2:ℚ)^80 ≤
      logLower 4 (grid i.val)/grid i.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem midpoint_guards :
    ∀ i : Fin 32, logUpper 4 (midpoint i.val)/midpoint i.val ≤
      (midHi i.val : ℚ)/(2:ℚ)^80 := by decide +kernel

private theorem grid_range (i : ℕ) (hi : i ≤ 32) :
    2 ≤ grid i ∧ grid i ≤ 4 := by
  have h : (i:ℚ) ≤ 32 := by exact_mod_cast hi
  have h0 : (0:ℚ) ≤ (i:ℚ) := by positivity
  unfold grid
  constructor <;> linarith

private theorem endpoint_sound (i : ℕ) (hi : i ≤ 32) :
    q80 (endpointLo i) ≤ fbar (grid i:ℝ) := by
  obtain ⟨ha,hb⟩ := grid_range i hi
  have h := (lower_rational_node_bounds 4 (grid i) ha hb).1
  have haR : (2:ℝ) ≤ (grid i:ℝ) := by exact_mod_cast ha
  have hguard := Rat.cast_mono (K := ℝ) (endpoint_guards ⟨i,by omega⟩)
  have hguard' : q80 (endpointLo i) ≤ ((logLower 4 (grid i)/grid i : ℚ):ℝ) := by
    simpa only [q80, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hguard
  change q80 (endpointLo i) ≤ actualExtendedThirdLowerFactor (grid i:ℝ)
  rw [← lower_eq_actual haR]
  exact hguard'.trans h

private theorem midpoint_sound (i : ℕ) (hi : i < 32) :
    fbar (((grid i:ℝ)+(grid (i+1):ℝ))/2) ≤ q80 (midHi i) := by
  have h0 := grid_range i (by omega)
  have h1 := grid_range (i+1) (by omega)
  have ha : 2 ≤ midpoint i := by unfold midpoint; linarith [h0.1,h1.1]
  have hb : midpoint i ≤ 4 := by unfold midpoint; linarith [h0.2,h1.2]
  have haR : (2:ℝ) ≤ (midpoint i:ℝ) := by exact_mod_cast ha
  have h := (lower_rational_node_bounds 4 (midpoint i) ha hb).2
  have hg := Rat.cast_mono (K := ℝ) (midpoint_guards ⟨i,hi⟩)
  have hg' : ((logUpper 4 (midpoint i)/midpoint i : ℚ):ℝ) ≤ q80 (midHi i) := by
    simpa only [q80, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] using hg
  have heq : (midpoint i:ℝ) = ((grid i:ℝ)+(grid (i+1):ℝ))/2 := by
    simp [midpoint]
  change actualExtendedThirdLowerFactor (((grid i:ℝ)+(grid (i+1):ℝ))/2) ≤ q80 (midHi i)
  rw [← heq, ← lower_eq_actual haR]
  exact h.trans hg'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem actual_prefix32_values :
    primitivePrefix endpointLo midHi 32 =
      (1151421403739467942, 1151422502358636495) := by decide +kernel

/-- Genuine primitive enclosure at the original index 32800, with all
33 endpoint lower and 32 midpoint upper bounds checked by the kernel. -/
theorem actual_primitive_prefix32 :
    q80 1151421403739467942 ≤ primitive (grid 32:ℝ) ∧
      primitive (grid 32:ℝ) ≤ q80 1151422502358636495 := by
  have h := prefix_sound endpointLo midHi 32 endpoint_sound midpoint_sound
  rw [actual_prefix32_values] at h
  exact h

end
end ImbalancedChen.P2OriginalCompactPrimitive2DPrefixPilot

#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DPrefixPilot.actual_prefix32_values
#print axioms ImbalancedChen.P2OriginalCompactPrimitive2DPrefixPilot.actual_primitive_prefix32
