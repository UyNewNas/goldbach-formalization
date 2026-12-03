import ImbalancedChen.P5U6ManuscriptPhysical
import ImbalancedChen.P2EnhancedLowerFinitePhysicalGraph
import ImbalancedChen.P2EnhancedLowerPrimeChildCarriers
import ImbalancedChen.P2EnhancedLowerPrimeChildGeometry
import ImbalancedChen.P2ActualPairPlanRunSupport
import ImbalancedChen.ActualSelectedSubproductParameters
import ImbalancedChen.ActualDwellSelectedRemainder

/-! The original sixth pair supplies a typed lower node. Its first
Buchstab child admits the upper short-seed comparison at the same total
level and with the same selected prime. -/

namespace ImbalancedChen.P5U6CausalLevelGeometry

open Set
open scoped Classical
open P2EnhancedLowerPhysicalNode
  (PhysicalNode fullGates selectedGates SquareGates word selectedWord remainingWord unselected)
open P2EnhancedLowerPhysicalTransition
  (StepShape LocalDomain OneGate buchstabArgument perform_gates perform_alpha)
open P2EnhancedLowerFinitePhysicalGraph
  (TypedNode advance incomingAllowed)

private abbrev Pair := ℕ × ℕ

noncomputable section

private theorem scaled_exponent_ne_nat_of_coprime {N p k m : ℕ} {x : ℝ}
    (hp : 1 < p) (hcop : p.Coprime N) (hk : 0 < k)
    (hx : (N : ℝ) ^ x = p) : x * (k : ℝ) ≠ m := by
  intro he
  have hpow : ((p : ℝ) ^ k) = (N : ℝ) ^ m := by
    rw [← hx, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
      he, Real.rpow_natCast]
  have hnat : p ^ k = N ^ m := by exact_mod_cast hpow
  have hc : Nat.Coprime (p ^ k) (N ^ m) := (hcop.pow_left k).pow_right m
  rw [← hnat] at hc
  have hone : p ^ k = 1 := by simpa [Nat.Coprime] using hc
  exact (ne_of_gt (one_lt_pow' hp (Nat.ne_of_gt hk))) hone

/-- No actual target-coprime sixth pair lies on the first lower band wall,
the cap switch, or the residual cutoff wall. The mixed wall uses the
literal integer product (p^2q^5). -/
theorem manuscriptRows_strict_walls {N : ℕ} (hN : 1 < N) {E : ℕ × ℕ → Prop}
    {p : ℕ × ℕ} (hp : p ∈ manuscriptRows N E) :
    let x := currentChenUpsilon6LogCoordinates N p
    a < x 0 ∧ x 1 ≠ VariableEnvelope.mu ∧ 2 * a < residual x := by
  let x := currentChenUpsilon6LogCoordinates N p
  have hdom : x ∈ manuscriptAdoptedDomain := manuscriptRows_mem_domain hN hp
  have hr := mem_currentChenUpsilon6LogRectangle.mp hdom.1
  obtain ⟨hcar, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  obtain ⟨hpc, hqc⟩ := Finset.mem_product.mp hcar
  obtain ⟨_, hprimeP, hcopP⟩ := mem_chenAdditivePrimeCarrier.mp hpc
  obtain ⟨_, hprimeQ, hcopQ⟩ := mem_chenAdditivePrimeCarrier.mp hqc
  have hpos (i : Fin 2) : 0 < (![p.1, p.2] : Fin 2 → ℕ) i := by
    fin_cases i
    · exact hprimeP.pos
    · exact hprimeQ.pos
  have hpow0 : (N : ℝ) ^ x 0 = p.1 :=
    actualPrimeTupleLog_rpow hN ![p.1, p.2] hpos 0
  have hpow1 : (N : ℝ) ^ x 1 = p.2 :=
    actualPrimeTupleLog_rpow hN ![p.1, p.2] hpos 1
  have hu : a < x 0 := by
    apply lt_of_le_of_ne hr.1
    intro he
    exact scaled_exponent_ne_nat_of_coprime (k := 5000) (m := 417)
      hprimeP.one_lt hcopP (by norm_num) hpow0 (by rw [← he]; norm_num [a])
  have hmu : x 1 ≠ VariableEnvelope.mu := by
    intro he
    exact scaled_exponent_ne_nat_of_coprime (k := 128) (m := 25)
      hprimeQ.one_lt hcopQ (by norm_num) hpow1 (by rw [he]; norm_num [VariableEnvelope.mu])
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : (N : ℝ) ^ (2 * x 0 + 5 * x 1) = ((p.1 ^ 2 * p.2 ^ 5 : ℕ) : ℝ) := by
    rw [Real.rpow_add hNpos, mul_comm (2 : ℝ), mul_comm (5 : ℝ),
      Real.rpow_mul hNpos.le, Real.rpow_mul hNpos.le, hpow0, hpow1]
    change (p.1 : ℝ) ^ ((2 : ℕ) : ℝ) * (p.2 : ℝ) ^ ((5 : ℕ) : ℝ) = _
    simp only [Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow]
  have hprod : 1 < p.1 ^ 2 * p.2 ^ 5 := by
    have hp2 := one_lt_pow' hprimeP.one_lt (by decide : (2 : ℕ) ≠ 0)
    exact hp2.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hprimeQ.pos _))
  have hcop : (p.1 ^ 2 * p.2 ^ 5).Coprime N :=
    (hcopP.pow_left 2).mul_left (hcopQ.pow_left 5)
  have hwall : x 0 + (5 / 2) * x 1 < 57 / 64 - 2 * a := by
    apply lt_of_le_of_ne (mem_manuscriptAdoptedDomain_iff.mp hdom).2
    intro he
    apply scaled_exponent_ne_nat_of_coprime (k := 20000) (m := 28953)
      hprod hcop (by norm_num) hpow
    norm_num [a] at he ⊢
    linarith only [he]
  refine ⟨hu, hmu, ?_⟩
  rw [residual_eq_min_of_sixth hr.1 hr.2.2.1, lt_min_iff]
  constructor
  · norm_num [a, h, d] at *
    linarith only [hr.2.1, hr.2.2.2]
  · linarith only [hwall]

/-- The original wall-strip deletion leaves room for the two root buffers.
The root seed uses the physical level of this very marked pair. -/
theorem manuscriptRows_buffered_root {N : ℕ} (hN : 1 < N) {width e : ℝ}
    (he : 0 < e) (heSmall : e ≤ 1 / 1000) (hwidth : 2 * e ≤ width)
    {t : Pair} (ht : t ∈ manuscriptRows N (fun u =>
      currentChenUpsilon6LogCoordinates N u ∈
        primeAffineWallStrip manuscriptRowForms manuscriptRowCaps width)) :
    let x := currentChenUpsilon6LogCoordinates N t
    let seed := physicalLevel (x 0) (x 1) - 2 * e
    1 / 2 ≤ seed ∧ seed ≤ 153 / 256 ∧
      2 * x 1 < seed ∧ x 1 + 2 * x 0 < seed ∧ x 1 + x 0 + 2 * a ≤ seed := by
  let x := currentChenUpsilon6LogCoordinates N t
  let seed := physicalLevel (x 0) (x 1) - 2 * e
  have hdom := manuscriptRows_mem_domain hN ht
  have hc := mem_currentChenUpsilon6LogRectangle.mp hdom.1
  have hwall := manuscriptAdoptedDomain_le_rowCaps hdom 4
  have haway := (Finset.mem_filter.mp ht).2.1
  have hgap : width < |manuscriptRowForms 4 x - manuscriptRowCaps 4| :=
    lt_of_not_ge fun hle => haway ⟨4, hle⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hwall)] at hgap
  change width < -(x 0 + (5 / 2) * x 1 - (57 / 64 - 2 * a)) at hgap
  have hfirstPlane : 2 * a + 2 * e ≤ 1 / 2 - x 1 / 2 - x 0 := by
    have hu := hc.2.1.le
    have ht' := hc.2.2.2.le
    norm_num [a, h, d] at hu ht' ⊢
    linarith only [hu, ht', heSmall]
  have hres : 2 * a + 2 * e ≤ residual x := by
    rw [residual_eq_min_of_sixth hc.1 hc.2.2.1, le_min_iff]
    exact ⟨hfirstPlane, by linarith only [hgap, hwidth]⟩
  have hhead : x 1 + x 0 + 2 * a ≤ seed := by
    unfold seed
    unfold residual at hres
    linarith only [hres]
  have hlow : 1 / 2 ≤ seed := by
    unfold seed
    rw [physicalLevel_eq_v_of_sixth hc.1 hc.2.2.1, VariableEnvelope.v_eq_min]
    have hA : 1 / 2 + 2 * e ≤ VariableEnvelope.A (x 1) := by
      have ht' := hc.2.2.1
      norm_num [VariableEnvelope.A, h] at ht' ⊢
      linarith only [ht', heSmall]
    have hC : 1 / 2 + 2 * e ≤ VariableEnvelope.C (x 1) := by
      have ht' := hc.2.2.2.le
      norm_num [VariableEnvelope.C, d] at ht' ⊢
      linarith only [ht', heSmall]
    linarith only [le_min hA hC]
  refine ⟨hlow, ?_, ?_, ?_, hhead⟩
  · exact (sub_le_self _ (by positivity)).trans
      (P5CausalPrimeCorrectionPayment.original_U6_level_le_cap x)
  · have ht' := hc.2.2.2
    norm_num [d] at ht'
    linarith only [ht', hlow]
  · have hu := hc.2.1
    norm_num [h] at hu
    norm_num [a] at hhead
    linarith only [hu, hhead]

/-- The sixth occurrence has the larger specified prime selected.
Smaller primes are appended in the existing physical graph. -/
def manuscriptLowerNode (x : Point) : TypedNode :=
  ⟨false, ⟨5, physicalLevel (x 0) (x 1),
    [⟨x 1, true⟩, unselected (x 0)], x 0, argument x⟩⟩

@[simp] theorem manuscriptLowerNode_residual (x : Point) :
    P2EnhancedLowerPhysicalNode.residual (manuscriptLowerNode x).physical = residual x := by
  simp only [manuscriptLowerNode, P2EnhancedLowerPhysicalNode.residual, word, unselected,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, residual]
  ring

/-- The actual residual gate provides the initial full and selected
squares and the original ratio for the typed lower state. -/
theorem manuscriptLowerNode_gates {x : Point} (hx : x ∈ manuscriptAdoptedDomain) :
    fullGates (manuscriptLowerNode x).physical ∧
    selectedGates (manuscriptLowerNode x).physical ∧
    2 ≤ P2EnhancedLowerPhysicalNode.alpha (manuscriptLowerNode x).physical := by
  obtain ⟨hfull, hsel, _⟩ := root_squares_at_argument_ge_two hx.1 hx.2
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx.1
  have hlev := (physicalLevel_bounds hc.1 hc.2.1.le hc.2.2.1 hc.2.2.2.le).2
  have ha : 0 < a := by norm_num [a]
  have hR := (le_div_iff₀ ha).mp hx.2
  have hRp := (mul_pos (by norm_num : 0 < (2 : ℝ)) ha).trans_le hR
  refine ⟨?_, ?_, ?_⟩
  · simpa [fullGates, SquareGates, word, manuscriptLowerNode, unselected] using
      And.intro hfull.le hsel.le
  · simpa [selectedGates, SquareGates, selectedWord, remainingWord, manuscriptLowerNode, unselected]
      using hsel.le
  · unfold P2EnhancedLowerPhysicalNode.alpha
    rw [manuscriptLowerNode_residual, le_div_iff₀ hRp]
    simp only [manuscriptLowerNode, word, unselected, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, residual]
    linarith only [hlev]

/-- The original prime pairs have an interior physical level and a strict
initial cutoff below their least marked prime exponent. -/
theorem manuscriptLowerNode_strict_at_rows {N : ℕ} (hN : 1 < N) {E : Pair → Prop}
    {p : Pair} (hp : p ∈ manuscriptRows N E) :
    let x := currentChenUpsilon6LogCoordinates N p
    let n := (manuscriptLowerNode x).physical
    1 / 2 < n.total ∧ n.total < VariableEnvelope.cap ∧
    2 * a < P2EnhancedLowerPhysicalNode.residual n ∧
    P2EnhancedLowerPhysicalNode.residual n / n.argument = a ∧ a < n.ceiling := by
  let x := currentChenUpsilon6LogCoordinates N p
  have hx := manuscriptRows_mem_domain hN hp
  have hc := mem_currentChenUpsilon6LogRectangle.mp hx.1
  obtain ⟨hu, hmu, hR⟩ := manuscriptRows_strict_walls hN hp
  have hlo := (physicalLevel_bounds hc.1 hc.2.1.le hc.2.2.1 hc.2.2.2.le).1
  have hhi : physicalLevel (x 0) (x 1) < VariableEnvelope.cap := by
    rw [physicalLevel_eq_v_of_sixth hc.1 hc.2.2.1]
    rcases lt_or_gt_of_ne hmu with hm | hm
    · rw [VariableEnvelope.v_eq_A hm.le]
      norm_num [VariableEnvelope.A, VariableEnvelope.cap, VariableEnvelope.mu] at hm ⊢
      linarith only [hm]
    · rw [VariableEnvelope.v_eq_C hm.le]
      norm_num [VariableEnvelope.C, VariableEnvelope.cap, VariableEnvelope.mu] at hm ⊢
      linarith only [hm]
  refine ⟨hlo, hhi, by simpa only [manuscriptLowerNode_residual] using hR, ?_, hu⟩
  rw [manuscriptLowerNode_residual]
  change residual x / (residual x / a) = a
  have ha : 0 < a := by norm_num [a]
  have hRp := (mul_pos (by norm_num : 0 < (2 : ℝ)) ha).trans hR
  field_simp [ha.ne', hRp.ne']
  exact div_self hRp.ne'

private def seedCoordinates (x : Point) (v : ℝ) : Point :=
  ![residual x / (v + 1), 0]

def manuscriptSeedChild (x : Point) (v : ℝ) : TypedNode :=
  advance (manuscriptLowerNode x) .buchstabLower (seedCoordinates x v)

/-- The first Buchstab child for the short seed is a literal graph
transition. Its seed comparison cutoff is no larger than the newly appended
prime and at most the original third-slot bound. -/
theorem manuscriptSeedChild_admitted {x : Point} (hx : x ∈ manuscriptAdoptedDomain)
    {v : ℝ} (hv : v ∈ Icc (argument x - 1) (11 / 5)) :
    let root := manuscriptLowerNode x
    let child := manuscriptSeedChild x v
    incomingAllowed root.upper .buchstabLower ∧
    LocalDomain root.physical .buchstabLower ![residual x / (v + 1), 0] ∧
    child.upper = true ∧ child.physical.argument = v ∧
    child.physical.total = root.physical.total ∧
    selectedWord child.physical.slots = selectedWord root.physical.slots ∧
    fullGates child.physical ∧ selectedGates child.physical ∧
    P2EnhancedLowerPhysicalNode.alpha root.physical ≤
      P2EnhancedLowerPhysicalNode.alpha child.physical ∧
    P2EnhancedLowerPhysicalNode.residual child.physical / (11 / 5) ≤
      child.physical.ceiling ∧ child.physical.ceiling ≤ a := by
  have ha : 0 < a := by norm_num [a]
  have hxarg : 2 ≤ argument x := hx.2
  have hR := (le_div_iff₀ ha).mp hxarg
  have hRp := (mul_pos (by norm_num : 0 < (2 : ℝ)) ha).trans_le hR
  have hv1 : 1 ≤ v := by linarith only [hxarg, hv.1]
  have hvp : 0 < v + 1 := by linarith
  let z := residual x / (v + 1)
  have hzp : 0 < z := div_pos hRp hvp
  have hz : z * (v + 1) = residual x := div_mul_cancel₀ _ hvp.ne'
  have hza : z ≤ a := by
    apply (div_le_iff₀ hvp).mpr
    exact (div_le_iff₀ ha).mp (by linarith only [hv.1] : argument x ≤ v + 1) |>.trans_eq
      (mul_comm _ _)
  have hsq : 2 * z ≤ residual x := by nlinarith only [hz, mul_nonneg hzp.le (sub_nonneg.mpr hv1)]
  have hquery : buchstabArgument (manuscriptLowerNode x).physical (seedCoordinates x v) = v := by
    simp only [buchstabArgument, manuscriptLowerNode_residual, seedCoordinates, Matrix.cons_val_zero]
    change residual x / z - 1 = v
    rw [← hz, mul_comm z, mul_div_cancel_right₀ _ hzp.ne']
    ring
  have hlocal : LocalDomain (manuscriptLowerNode x).physical .buchstabLower (seedCoordinates x v) := by
    have hu := (mem_currentChenUpsilon6LogRectangle.mp hx.1).1
    refine ⟨by simpa only [manuscriptLowerNode_residual] using hRp, hxarg,
      ⟨hzp, hza.trans hu, ?_⟩, ?_⟩
    · rw [manuscriptLowerNode_residual]
      exact hsq
    · rw [hquery]
      exact ⟨hv.1, hv.2.trans (by norm_num)⟩
  have hp := manuscriptLowerNode_gates hx
  have hg := perform_gates hp.1 hp.2.1 hlocal
  have halpha := perform_alpha hlocal hp.2.2
  have heq : (manuscriptSeedChild x v).physical =
      P2EnhancedLowerPhysicalNode.appendOne (manuscriptLowerNode x).physical z v := by
    unfold manuscriptSeedChild advance
    simp only [P2EnhancedLowerPhysicalTransition.perform, hquery]
    rfl
  refine ⟨rfl, hlocal, rfl, ?_, ?_, ?_, hg.1, hg.2, halpha, ?_, ?_⟩
  · rw [heq]; rfl
  · rw [heq]; rfl
  · rw [heq, P2EnhancedLowerPhysicalNode.selected_appendOne]
  · rw [heq, P2EnhancedLowerPhysicalNode.residual_appendOne, manuscriptLowerNode_residual]
    change (residual x - z) / (11 / 5) ≤ z
    apply (div_le_iff₀ (by norm_num : 0 < (11 / 5 : ℝ))).mpr
    nlinarith only [hz, mul_le_mul_of_nonneg_left hv.2 hzp.le]
  · rw [heq]
    exact hza

open P2EnhancedLowerPrimeChildCarriers
  (parentWindow parentProduct residualLevel physicalPrime singleChildren mem_singleChildren)

def manuscriptPrimeLevel (N : ℕ) (p : Pair) : ℝ :=
  let x := currentChenUpsilon6LogCoordinates N p
  (N : ℝ) ^ physicalLevel (x 0) (x 1)

theorem manuscriptPrimeResidualLevel {N : ℕ} (hN : 1 < N)
    {E : Pair → Prop} {p : Pair} (hp : p ∈ manuscriptRows N E) :
    residualLevel (manuscriptPrimeLevel N p) [p.2, p.1] =
      (N : ℝ) ^ residual (currentChenUpsilon6LogCoordinates N p) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hpw := pair_product_power hNr (Finset.mem_filter.mp hp).1
  simp only [residualLevel, parentProduct, List.prod_cons, List.prod_nil, mul_one,
    mul_comm p.2 p.1, manuscriptPrimeLevel]
  rw [← hpw, ← Real.rpow_sub (zero_lt_one.trans hNr)]
  congr 1
  unfold residual
  ring

/-- The literal marked product and level satisfy the arithmetic child
carrier's parent window. -/
theorem manuscriptSeedParentWindow {N : ℕ} (hN : 1 < N) {E : Pair → Prop}
    {p : Pair} (hp : p ∈ manuscriptRows N E) :
    parentWindow N (manuscriptPrimeLevel N p) [p.2, p.1]
      (currentChenUpsilon6LogCoordinates N p 0) := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hcar, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have hp0 := (mem_chenAdditivePrimeCarrier.mp (Finset.mem_product.mp hcar).1).2.1.pos
  have hp1 := (mem_chenAdditivePrimeCarrier.mp (Finset.mem_product.mp hcar).2).2.1.pos
  have hprod : 0 < parentProduct [p.2, p.1] := by
    simpa [parentProduct] using mul_pos hp1 hp0
  obtain ⟨_, htotal, hR, _, hceiling⟩ := manuscriptLowerNode_strict_at_rows hN hp
  have ha : (0 : ℝ) < a := by norm_num [a]
  have hres := Real.one_lt_rpow hNr ((mul_pos (by norm_num : 0 < (2 : ℝ)) ha).trans hR)
  rw [manuscriptLowerNode_residual, ← manuscriptPrimeResidualLevel hN hp] at hres
  unfold residualLevel at hres
  have hprodR : 0 < (parentProduct [p.2, p.1] : ℝ) := by exact_mod_cast hprod
  refine ⟨hN, hprod, ?_, ?_, ha.trans hceiling⟩
  · simpa only [one_mul] using (lt_div_iff₀ hprodR).mp hres
  · unfold manuscriptPrimeLevel
    calc
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr.le
        (htotal.le.trans (by norm_num [VariableEnvelope.cap]))
      _ = _ := Real.rpow_one _

/-- The actual members of the first lower Buchstab prime carrier, on the
short-seed interval, realize the same child with the literal third-prime
logarithm. Its comparison cutoff is strictly below the parent's original
third-slot bound. -/
theorem manuscriptSeedChild_of_actual_prime {N : ℕ} (hN : 1 < N) {E : Pair → Prop}
    {p : Pair} (hp : p ∈ manuscriptRows N E) {q : Fin (N + 1)}
    (hchild : q ∈ singleChildren
      (.buchstab false (argument (currentChenUpsilon6LogCoordinates N p)))
      N (manuscriptPrimeLevel N p) [p.2, p.1] (currentChenUpsilon6LogCoordinates N p 0))
    (hseed : P2EnhancedLowerPrimeChildCarriers.buchstabArgument
      (manuscriptPrimeLevel N p) [p.2, p.1] q.val ≤ 11 / 5) :
    let x := currentChenUpsilon6LogCoordinates N p
    let v := P2EnhancedLowerPrimeChildCarriers.buchstabArgument
      (manuscriptPrimeLevel N p) [p.2, p.1] q.val
    let n := manuscriptSeedChild x v
    n.physical.slots =
      (manuscriptLowerNode x).physical.slots ++ [unselected (physicalPrime N q.val)] ∧
    n.physical.argument = v ∧
    P2EnhancedLowerPhysicalNode.residual n.physical / (11 / 5) ≤ physicalPrime N q.val ∧
    physicalPrime N q.val < a := by
  let x := currentChenUpsilon6LogCoordinates N p
  let v := P2EnhancedLowerPrimeChildCarriers.buchstabArgument
    (manuscriptPrimeLevel N p) [p.2, p.1] q.val
  obtain ⟨⟨hq, hcop⟩, _, hd, _, _⟩ := mem_singleChildren.mp hchild
  change (2 ≤ argument x) ∧
    v ∈ P5OriginalActionMassBound.buchstabLowerDomain (argument x) at hd
  have hv : v ∈ Icc (argument x - 1) (11 / 5) := ⟨hd.2.1, hseed⟩
  have hvp : 0 < v + 1 := by linarith only [hd.1, hv.1]
  have hlogq : 0 < Real.log (q.val : ℝ) :=
    Real.log_pos (by exact_mod_cast hq.one_lt)
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hLogN := Real.log_pos hNr
  have hmul : Real.log (q.val : ℝ) * (v + 1) = residual x * Real.log (N : ℝ) := by
    unfold v P2EnhancedLowerPrimeChildCarriers.buchstabArgument
    rw [manuscriptPrimeResidualLevel hN hp, Real.log_rpow (zero_lt_one.trans hNr)]
    field_simp [hlogq.ne']
    change residual x * Real.log (N : ℝ) - Real.log (q.val : ℝ) +
      Real.log (q.val : ℝ) = Real.log (N : ℝ) * residual x
    ring
  have hcoord : residual x / (v + 1) = physicalPrime N q.val := by
    unfold physicalPrime
    apply (div_eq_div_iff hvp.ne' hLogN.ne').mpr
    simpa only [mul_comm (v + 1)] using hmul.symm
  have hgeo := manuscriptSeedChild_admitted (manuscriptRows_mem_domain hN hp) hv
  have hs : (manuscriptSeedChild x v).physical.ceiling = physicalPrime N q.val := hcoord
  have hle : physicalPrime N q.val ≤ a := hs ▸ hgeo.2.2.2.2.2.2.2.2.2.2
  have hcopN : q.val.Coprime N := (Nat.coprime_mul_iff_right.mp hcop).1
  have hpow : (N : ℝ) ^ physicalPrime N q.val = q.val :=
    actualPrimeTupleLog_rpow hN (fun _ : Fin 1 => q.val) (fun _ => hq.pos) 0
  have hlt : physicalPrime N q.val < a := by
    apply lt_of_le_of_ne hle
    intro he
    exact scaled_exponent_ne_nat_of_coprime (k := 5000) (m := 417)
      hq.one_lt hcopN (by norm_num) hpow (by rw [he]; norm_num [a])
  refine ⟨?_, hgeo.2.2.2.1, ?_, hlt⟩
  · exact congrArg (fun y => (manuscriptLowerNode x).physical.slots ++ [unselected y]) hcoord
  · rw [← hs]
    exact hgeo.2.2.2.2.2.2.2.2.2.1

/-- The original short-seed endpoint cannot occur for a target-coprime
marked prime word. This makes its inherited cutoff comparison strict. -/
theorem manuscriptSeedChild_argument_lt {N : ℕ} (hN : 1 < N) {E : Pair → Prop}
    {p : Pair} (hp : p ∈ manuscriptRows N E) {q : Fin (N + 1)}
    (hchild : q ∈ singleChildren
      (.buchstab false (argument (currentChenUpsilon6LogCoordinates N p)))
      N (manuscriptPrimeLevel N p) [p.2, p.1] (currentChenUpsilon6LogCoordinates N p 0))
    (hseed : P2EnhancedLowerPrimeChildCarriers.buchstabArgument
      (manuscriptPrimeLevel N p) [p.2, p.1] q.val ≤ 11 / 5) :
    P2EnhancedLowerPrimeChildCarriers.buchstabArgument
      (manuscriptPrimeLevel N p) [p.2, p.1] q.val < 11 / 5 := by
  let x := currentChenUpsilon6LogCoordinates N p
  let chi := physicalPrime N q.val
  have hx := mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN hp).1
  obtain ⟨hcar, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hcar
  obtain ⟨_, hprime1, hcop1⟩ := mem_chenAdditivePrimeCarrier.mp hp1
  obtain ⟨_, hprime2, hcop2⟩ := mem_chenAdditivePrimeCarrier.mp hp2
  obtain ⟨⟨hprimeq, hcopq⟩, _⟩ := mem_singleChildren.mp hchild
  have hNreal : (1 : ℝ) < N := by exact_mod_cast hN
  have hNpos := zero_lt_one.trans hNreal
  have hlogN := Real.log_pos hNreal
  have hlogq : 0 < Real.log (q.val : ℝ) := Real.log_pos (by exact_mod_cast hprimeq.one_lt)
  refine lt_of_le_of_ne hseed ?_
  intro hEq
  unfold P2EnhancedLowerPrimeChildCarriers.buchstabArgument at hEq
  rw [manuscriptPrimeResidualLevel hN hp, Real.log_rpow hNpos] at hEq
  have hmul := (div_eq_iff hlogq.ne').mp hEq
  have hres : residual x = (16 / 5) * chi := by
    unfold chi physicalPrime
    rw [← mul_div_assoc]
    apply (eq_div_iff hlogN.ne').mpr
    linarith only [hmul]
  have hpos (i : Fin 2) : 0 < (![p.1, p.2] : Fin 2 → ℕ) i := by
    fin_cases i
    · exact hprime1.pos
    · exact hprime2.pos
  have hpow1 : (N : ℝ) ^ x 0 = p.1 := actualPrimeTupleLog_rpow hN ![p.1,p.2] hpos 0
  have hpow2 : (N : ℝ) ^ x 1 = p.2 := actualPrimeTupleLog_rpow hN ![p.1,p.2] hpos 1
  have hpowq : (N : ℝ) ^ chi = q.val :=
    actualPrimeTupleLog_rpow hN (fun _ : Fin 1 => q.val) (fun _ => hprimeq.pos) 0
  have hcopqN := (Nat.coprime_mul_iff_right.mp hcopq).1
  have hnoninteger (k1 k2 k3 m : ℕ) (hk : 0 < k1)
      (hE : (k1 : ℝ) * x 0 + (k2 : ℝ) * x 1 + (k3 : ℝ) * chi = m) : False := by
    have hprod : 1 < p.1 ^ k1 * p.2 ^ k2 * q.val ^ k3 := calc
      1 < p.1 ^ k1 := one_lt_pow' hprime1.one_lt hk.ne'
      _ ≤ p.1 ^ k1 * p.2 ^ k2 := Nat.le_mul_of_pos_right _ (pow_pos hprime2.pos _)
      _ ≤ p.1 ^ k1 * p.2 ^ k2 * q.val ^ k3 := Nat.le_mul_of_pos_right _ (pow_pos hprimeq.pos _)
    have hcop := ((hcop1.pow_left k1).mul_left (hcop2.pow_left k2)).mul_left (hcopqN.pow_left k3)
    have hpow : (N : ℝ) ^ ((k1 : ℝ) * x 0 + (k2 : ℝ) * x 1 + (k3 : ℝ) * chi) =
        (p.1 ^ k1 * p.2 ^ k2 * q.val ^ k3 : ℕ) := by
      rw [Real.rpow_add hNpos, Real.rpow_add hNpos, mul_comm (k1 : ℝ) (x 0),
        mul_comm (k2 : ℝ) (x 1), mul_comm (k3 : ℝ) chi]
      simp only [Real.rpow_mul hNpos.le, hpow1, hpow2, hpowq, Real.rpow_natCast,
        Nat.cast_mul, Nat.cast_pow]
    exact scaled_exponent_ne_nat_of_coprime (k := 1) (m := m) hprod hcop
      (by decide) hpow (by simpa only [Nat.cast_one, mul_one] using hE)
  rw [residual_eq_min_of_sixth hx.1 hx.2.2.1] at hres
  rcases le_total (1 / 2 - x 1 / 2 - x 0) (57 / 64 - 5 / 2 * x 1 - x 0) with hAC | hCA
  · rw [min_eq_left hAC] at hres
    exact hnoninteger 10 5 32 5 (by decide) (by norm_num; linarith only [hres])
  · rw [min_eq_right hCA] at hres
    exact hnoninteger 320 800 1024 285 (by decide) (by norm_num; linarith only [hres])

open P5OriginalActionMassBound (W1Target W1Anchor W1Domain originalW2At originalW2At_mem
  originalRepairedW2Bank_geometry W2SingletonDomain W2PairDomain a0 a1)
open P2EnhancedLowerPrimeChildCarriers (relativePrime pairChildren mem_pairChildren)
open P2EnhancedLowerPrimeChildGeometry (relativePrime_physical single_actual_residual
  single_residual_square pair_residual_squares parentWindow_logs)

/-- The first actual Buchstab child, with its literal integer history,
is the input to the W comparisons, singletons, and pairs. The parent residual
is measured at that same total level, and the inherited ceiling is its third prime. -/
theorem manuscriptSeedChild_W_actions {N : ℕ} (hN : 1 < N) {E : Pair → Prop}
    {p : Pair} (hp : p ∈ manuscriptRows N E) {q : Fin (N + 1)}
    (hq : q ∈ singleChildren
      (.buchstab false (argument (currentChenUpsilon6LogCoordinates N p)))
      N (manuscriptPrimeLevel N p) [p.2, p.1] (currentChenUpsilon6LogCoordinates N p 0))
    (hseed : P2EnhancedLowerPrimeChildCarriers.buchstabArgument
      (manuscriptPrimeLevel N p) [p.2, p.1] q.val ≤ 11 / 5) :
    let v := P2EnhancedLowerPrimeChildCarriers.buchstabArgument
      (manuscriptPrimeLevel N p) [p.2, p.1] q.val
    let n := manuscriptSeedChild (currentChenUpsilon6LogCoordinates N p) v
    let Q := manuscriptPrimeLevel N p
    let old := [p.2, p.1, q.val]
    let chi := physicalPrime N q.val
    (∀ (i : Fin 7) (j : Fin 10), incomingAllowed n.upper (.w1Fixed i j) ∧
      LocalDomain n.physical (.w1Fixed i j) ![0, 0]) ∧
    (∀ (bank : Fin 36) (anchor : Bool), v ≤ (originalW2At bank).s →
      incomingAllowed n.upper (.w2Fixed bank anchor) ∧
      LocalDomain n.physical (.w2Fixed bank anchor) ![0, 0]) ∧
    (∀ (i : Fin 7) (j : Fin 10) (r : Fin (N + 1)),
      r ∈ singleChildren (.w1 i j) N Q old chi →
      incomingAllowed n.upper (.w1Singleton i j) ∧
      LocalDomain n.physical (.w1Singleton i j) ![physicalPrime N r.val, 0]) ∧
    (∀ (bank : Fin 36) (piece : Fin 3) (r : Fin (N + 1)),
      v ≤ (originalW2At bank).s → r ∈ singleChildren (.w2 bank piece) N Q old chi →
      incomingAllowed n.upper (.w2Singleton bank piece) ∧
      LocalDomain n.physical (.w2Singleton bank piece) ![physicalPrime N r.val, 0]) ∧
    (∀ (bank : Fin 36) (piece : Fin 4) (r : Fin (N + 1) × Fin (N + 1)),
      v ≤ (originalW2At bank).s → r ∈ pairChildren bank piece N Q old chi →
      incomingAllowed n.upper (.w2Pair bank piece) ∧
      LocalDomain n.physical (.w2Pair bank piece)
        ![physicalPrime N r.1.val, physicalPrime N r.2.val]) := by
  let x := currentChenUpsilon6LogCoordinates N p
  let Q := manuscriptPrimeLevel N p
  let v := P2EnhancedLowerPrimeChildCarriers.buchstabArgument Q [p.2, p.1] q.val
  let n := manuscriptSeedChild x v
  let old := [p.2, p.1, q.val]
  let chi := physicalPrime N q.val
  have hg := manuscriptSeedChild_of_actual_prime hN hp hq hseed
  have hslots : n.physical.slots =
      (manuscriptLowerNode x).physical.slots ++ [unselected chi] := hg.1
  have hc := congrArg List.getLast? hslots
  change some (unselected (residual x / (v + 1))) = some (unselected chi) at hc
  have hchi : residual x / (v + 1) = chi := congrArg
    P2EnhancedLowerPhysicalNode.Slot.exponent (Option.some.inj hc)
  have hceiling : n.physical.ceiling = chi := hchi
  have harg : n.physical.argument = v := hg.2.1
  have hres : P2EnhancedLowerPhysicalNode.residual n.physical = residual x - chi := by
    change P2EnhancedLowerPhysicalNode.residual
      (P2EnhancedLowerPhysicalNode.appendOne (manuscriptLowerNode x).physical
        (residual x / (v + 1)) _) = _
    rw [P2EnhancedLowerPhysicalNode.residual_appendOne, manuscriptLowerNode_residual, hchi]
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hrootLevel : P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q [p.2, p.1] = residual x := by
    unfold P2EnhancedLowerPrimeChildGeometry.physicalLevel Q x
    rw [manuscriptPrimeResidualLevel hN hp, Real.log_rpow (zero_lt_one.trans hNr)]
    exact mul_div_cancel_right₀ _ (Real.log_pos hNr).ne'
  have hlevel : P2EnhancedLowerPrimeChildGeometry.physicalLevel N Q old =
      P2EnhancedLowerPhysicalNode.residual n.physical := by
    rw [hres, ← hrootLevel]
    exact (single_actual_residual hq).2.2
  have hchildDomain := (mem_singleChildren.mp hq).2.2.1
  change (2 ≤ argument x) ∧ v ∈ P5OriginalActionMassBound.buchstabLowerDomain (argument x)
    at hchildDomain
  have hv : 0 < v := by linarith only [hchildDomain.1, hchildDomain.2.1]
  have hfactor : P2EnhancedLowerPhysicalNode.residual n.physical = v * chi := by
    rw [hres]
    have hmul := (div_eq_iff (by linarith only [hv] : v + 1 ≠ 0)).mp hchi
    nlinarith only [hmul]
  have hlog_pos {r : ℕ} (hr : r.Prime) : 0 < physicalPrime N r :=
    div_pos (Real.log_pos (by exact_mod_cast hr.one_lt)) (Real.log_pos hNr)
  have hchi_pos : 0 < chi := hlog_pos (mem_singleChildren.mp hq).1.1
  have hpositive (hwindow : parentWindow N Q old chi) :
      0 < P2EnhancedLowerPhysicalNode.residual n.physical :=
    hlevel ▸ (parentWindow_logs hwindow).2.2
  have hrelative (hwindow : parentWindow N Q old chi) (r : ℕ) :
      physicalPrime N r / P2EnhancedLowerPhysicalNode.residual n.physical =
        relativePrime Q old r := by
    apply (div_eq_iff (hpositive hwindow).ne').mpr
    rw [mul_comm, ← hlevel]
    exact (relativePrime_physical hwindow).symm
  have hcut {target : ℝ} (ht : v ≤ target) :
      P2EnhancedLowerPhysicalNode.residual n.physical / target ≤ n.physical.ceiling := by
    rw [hceiling, hfactor]
    apply (div_le_iff₀ (hv.trans_le ht)).mpr
    rw [mul_comm chi target]
    exact mul_le_mul_of_nonneg_right ht hchi_pos.le
  have hadmit {rule : P2EnhancedLowerPrimeChildCarriers.SingleRule} {r : Fin (N + 1)}
      (hr : r ∈ singleChildren rule N Q old chi) :
      OneGate n.physical (physicalPrime N r.val) := by
    have hrm := mem_singleChildren.mp hr
    exact ⟨hlog_pos hrm.1.1, hceiling.symm ▸ hrm.2.2.2.1.le,
      hlevel ▸ single_residual_square hr⟩
  have hseed_pos : 0 < P2EnhancedLowerPhysicalNode.residual n.physical := by
    rw [hfactor]
    exact mul_pos hv hchi_pos
  have hW1 (i : Fin 7) : v ≤ W1Target i := by
    unfold W1Target
    linarith only [hseed, (Nat.cast_nonneg i.val : (0 : ℝ) ≤ i.val)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have ha : v ≤ W1Anchor j := by
      unfold W1Anchor
      linarith only [hseed, (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]
    exact ⟨rfl, hseed_pos, harg.symm ▸ hW1 i, hcut ha⟩
  · intro bank anchor ht
    let params := originalW2At bank
    obtain ⟨h0, h01, _, _, _, _, _, h3, _⟩ :=
      originalRepairedW2Bank_geometry params (originalW2At_mem bank)
    have hmin : (0 : ℝ) < a0 params := (by norm_num : (0 : ℝ) < 1 / 5).trans_le h0
    have hs0 : 0 < params.s0 := one_div_pos.mp hmin
    have hphi1 : 0 < params.phi1 := one_div_pos.mp (hmin.trans_le h01)
    have h3' : a1 params ≤ 1 / 3 := by linarith only [h3]
    have hs0lo : 3 ≤ params.s0 := by
      have hh := (div_le_iff₀ hs0).mp (h01.trans h3')
      linarith only [hh]
    have hphi1lo : 3 ≤ params.phi1 := by
      have hh := (div_le_iff₀ hphi1).mp h3'
      linarith only [hh]
    have ha : v ≤ (if anchor then params.s0 else params.phi1) := by
      split <;> linarith only [hseed, hs0lo, hphi1lo]
    exact ⟨rfl, hseed_pos, harg.symm ▸ ht, hcut ha⟩
  · intro i j r hr
    have hrm := mem_singleChildren.mp hr
    have hd : relativePrime Q old r.val ∈ W1Domain i j := hrm.2.2.1
    have ht := hW1 i
    refine ⟨rfl, hpositive hrm.2.1, hadmit hr, ?_, harg.symm ▸ ht, hcut ht⟩
    change physicalPrime N r.val / P2EnhancedLowerPhysicalNode.residual n.physical ∈ W1Domain i j
    rwa [hrelative hrm.2.1 r.val]
  · intro bank piece r ht hr
    have hrm := mem_singleChildren.mp hr
    have hd : relativePrime Q old r.val ∈ W2SingletonDomain (originalW2At bank) piece := hrm.2.2.1
    refine ⟨rfl, hpositive hrm.2.1, hadmit hr, ?_, harg.symm ▸ ht, hcut ht⟩
    change physicalPrime N r.val / P2EnhancedLowerPhysicalNode.residual n.physical ∈
      W2SingletonDomain (originalW2At bank) piece
    rwa [hrelative hrm.2.1 r.val]
  · intro bank piece r ht hr
    have hrm := mem_pairChildren.mp hr
    have hsmall := hrm.1.1.1
    have hsorted : physicalPrime N r.1.val < physicalPrime N r.2.val :=
      div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast hsmall.pos)
        (by exact_mod_cast hrm.2.2.1)) (Real.log_pos hNr)
    have hs := pair_residual_squares hr
    rw [hlevel] at hs
    have hvector : P2EnhancedLowerPhysicalTransition.normalized n.physical
        ![physicalPrime N r.1.val, physicalPrime N r.2.val] =
        P2EnhancedLowerPrimeChildCarriers.pairPoint Q old r.1.val r.2.val := by
      funext i
      fin_cases i
      · exact hrelative hrm.2.1 r.1.val
      · exact hrelative hrm.2.1 r.2.val
    have hd : P2EnhancedLowerPrimeChildCarriers.pairPoint Q old r.1.val r.2.val ∈
        W2PairDomain (originalW2At bank) piece := hrm.2.2.2.1
    exact ⟨rfl, hpositive hrm.2.1,
      ⟨hlog_pos hsmall, hsorted, hceiling.symm ▸ hrm.2.2.2.2.2.1.le, hs.1.le, hs.2.le⟩,
      hvector.symm ▸ hd, harg.symm ▸ ht, hcut ht⟩

open P2PhysicalIncomingPrefixCells (CapPlan)
open P2LowerCapPlanIntegerRetention (coordinate coordinate_power physicalWord physicalWord_power run_word)
open P2OriginalPairRootRoughProducer (pairPolicy pairRoot pair_policy_support_iff)
open P2ActualPairPlanRawSupport (PlanCeiling accepted_run_sum_le_and_squares)
open P5CausalPrimeCorrectionPayment (cutoff original_U6_level_le_cap)
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation (prefixSquareBound_append_singleton_iff)

private theorem manuscript_pairPolicy_retained_word {depth mesh : ℕ}
    (P : CapPlan depth mesh) {level : ℝ} (hP : PlanCeiling P level)
    (left right seed : ℝ) (hseed : seed ≤ level) {N : ℕ} (hN : 1 < N)
    {t : Pair} (w : ℝ)
    (hfirst : coordinate N t.2 + coordinate N t.1 + 2 * a ≤ level)
    {q : ℕ} (hq : q ∈ fixedEvenRoughSupport (pairPolicy P left right seed N t)
      N (Nat.ceil (cutoff N)) w (cutoff N)) :
    ∃ primes : List ℕ, primes.prod = q ∧ (∀ p ∈ primes, p.Prime) ∧
      (coordinate N t.2 + coordinate N t.1 + (primes.map (coordinate N)).sum ≤ level) ∧
      SquareGates level (coordinate N t.2 + coordinate N t.1) (primes.map (coordinate N)) ∧
      primes.Sublist (roughPrimeUniverse N (Nat.ceil (cutoff N)) w (cutoff N)) := by
  let H := pairRoot N t seed
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨primes, hsub, hacc, rfl⟩ :=
    (pair_policy_support_iff P left right seed N _ t w (cutoff N) q).mp hq
  have hp (p : ℕ) (hp : p ∈ primes) : p.Prime :=
    mem_roughPrimeUniverse_prime (hsub.subset hp)
  have hmono {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (h : p ≤ r) :
      coordinate N p ≤ coordinate N r := by
    apply (Real.rpow_le_rpow_left_iff hNr).mp
    rw [coordinate_power hNr hp, coordinate_power hNr hr]
    exact_mod_cast h
  have hsort : (primes.map (coordinate N)).Pairwise (· ≥ ·) := by
    rw [List.pairwise_map]
    exact ((roughPrimeUniverse_pairwise_gt N _ w (cutoff N)).sublist hsub).imp_of_mem
      (fun hp' hr' h => hmono (hp _ hr').pos (hp _ hp').pos h.le)
  have hnonneg : ∀ y ∈ primes.map (coordinate N), 0 ≤ y := by
    intro y hy
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hy
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (hp p hp').one_lt.le))
      (Real.log_pos hNr).le
  have hhead : ∀ y ∈ primes.map (coordinate N), y ≤ a := by
    intro y hy
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hy
    apply (Real.rpow_le_rpow_left_iff hNr).mp
    rw [coordinate_power hNr (hp p hp').pos]
    exact (mem_roughPrimeUniverse_upper (hsub.subset hp')).le
  have hcarry : H.word.sum + 2 * a ≤ level := by
    simpa [H, pairRoot] using hfirst
  obtain ⟨hsum, hsquares⟩ := accepted_run_sum_le_and_squares P level hP left right
    (primes.map (coordinate N)) H a (by simp [H, pairRoot]) hseed
    (by linarith [show 0 ≤ a by norm_num [a]]) (fun _ => hcarry) (fun _ => hhead)
    hsort hnonneg hacc
  rw [run_word, List.sum_append] at hsum
  exact ⟨primes, rfl, hp, by simpa [H, pairRoot] using hsum,
    by simpa [H, pairRoot] using hsquares, hsub⟩

/-- The actual first-exit policy supplies the marked rough support at its
chosen row level. -/
theorem manuscriptRows_pairPolicy_marked_rough_le_at_level {depth mesh : ℕ}
    (P : CapPlan depth mesh) {level : ℝ} (hP : PlanCeiling P level)
    (left right seed : ℝ) (hseed : seed ≤ level) {N : ℕ} (hN : 1 < N)
    {E : Pair → Prop} {t : Pair} (ht : t ∈ manuscriptRows N E) (w : ℝ)
    (hfirst : coordinate N t.2 + coordinate N t.1 + 2 * a ≤ level)
    {q : ℕ} (hq : q ∈ fixedEvenRoughSupport (pairPolicy P left right seed N t)
      N (Nat.ceil (cutoff N)) w (cutoff N)) :
    (((t.1 * t.2) * q : ℕ) : ℝ) ≤ (N : ℝ) ^ level := by
  obtain ⟨primes, rfl, hp, hsum, _⟩ :=
    manuscript_pairPolicy_retained_word P hP left right seed hseed hN w hfirst hq
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hpow := physicalWord_power hNr primes.reverse
    (fun p hp' => (hp p (List.mem_reverse.mp hp')).pos)
  simp only [physicalWord, List.reverse_reverse, List.prod_reverse] at hpow
  rw [Nat.cast_mul, ← pair_product_power hNr (Finset.mem_filter.mp ht).1, ← hpow,
    ← Real.rpow_add (zero_lt_one.trans hNr)]
  apply Real.rpow_le_rpow_of_exponent_le hNr.le
  simpa [coordinate, currentChenUpsilon6LogCoordinates, add_comm]
    using hsum

/-- The manuscript's common ceiling bounds the marked rough support. -/
theorem manuscriptRows_pairPolicy_marked_rough_le {depth mesh : ℕ}
    (P : CapPlan depth mesh) (hP : PlanCeiling P (153 / 256))
    (left right seed : ℝ) (hseed : seed ≤ 153 / 256) {N : ℕ} (hN : 1 < N)
    {E : Pair → Prop} {t : Pair} (ht : t ∈ manuscriptRows N E) (w : ℝ)
    {q : ℕ} (hq : q ∈ fixedEvenRoughSupport (pairPolicy P left right seed N t)
      N (Nat.ceil (cutoff N)) w (cutoff N)) :
    (((t.1 * t.2) * q : ℕ) : ℝ) ≤ (N : ℝ) ^ (153 / 256 : ℝ) := by
  have hx := manuscriptRows_mem_domain hN ht
  apply manuscriptRows_pairPolicy_marked_rough_le_at_level P hP left right seed hseed hN ht w _ hq
  simpa [currentChenUpsilon6LogCoordinates, coordinate, add_comm] using
    ((root_squares_at_argument_ge_two hx.1 hx.2).2.2.trans
      (original_U6_level_le_cap (currentChenUpsilon6LogCoordinates N t)))

/-- The complete physical support of this continuation stays within the
selected row's level after charging the actual Rosser attachment. -/
theorem manuscriptRows_pairPolicy_active_le_at_level {depth mesh : ℕ}
    (P : CapPlan depth mesh) {level : ℝ} (hP : PlanCeiling P level)
    (left right seed : ℝ) (hseed : seed ≤ level) {N : ℕ} (hN : 1 < N)
    {E : Pair → Prop} {t : Pair} (ht : t ∈ manuscriptRows N E) (precision : ℝ)
    (hfirst : coordinate N t.2 + coordinate N t.1 + 2 * a ≤ level)
    {k : ℕ} (hk : k ∈ P5CausalRhoQuotientBridge.active (pairPolicy P left right seed N t)
      N (Nat.ceil (cutoff N)) (manuscriptBetaCutoff N precision) (cutoff N)
        (manuscriptBetaLevel N precision)) :
    (((t.1 * t.2) * k : ℕ) : ℝ) ≤ (N : ℝ) ^
      (level + precision) := by
  apply manuscript_active_le_of_marked_rough hN _ _ hk
  intro q hq _
  exact manuscriptRows_pairPolicy_marked_rough_le_at_level P hP left right seed hseed
    hN ht _ hfirst hq

private theorem dwell_of_exponent_squares {N : ℕ} (hN : 1 < (N : ℝ)) (level : ℝ)
    (primes : List ℕ) (hp : ∀ p ∈ primes, 0 < p)
    (hg : SquareGates level 0 (primes.map (coordinate N))) :
    actualDwellSupport ((N : ℝ) ^ level) primes := by
  induction primes using List.reverseRecOn with
  | nil =>
      intro i hi
      simp at hi
  | append_singleton old p ih =>
      rw [List.map_append, List.map_singleton,
        P2EnhancedLowerPhysicalNode.squareGates_append_iff] at hg
      apply (prefixSquareBound_append_singleton_iff (fun p : ℕ => (p : ℝ)) _ old p).mpr
      have hpos : ∀ r ∈ old, 0 < r := fun r hr => hp r (List.mem_append_left _ hr)
      refine ⟨ih hpos hg.1, ?_⟩
      have hsum : (old.map (coordinate N)).sum + 2 * coordinate N p ≤ level := by
        simpa [SquareGates] using hg.2
      have hprod := physicalWord_power hN old.reverse
        (fun r hr => hpos r (List.mem_reverse.mp hr))
      simp only [physicalWord, List.reverse_reverse, List.prod_reverse] at hprod
      have hpow := coordinate_power hN (hp p (by simp))
      have hN0 := zero_lt_one.trans hN
      rw [actualNatList_cast_prod, ← hprod, ← hpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN.le (by simpa [mul_comm] using hsum)

/-- Recover the whole original prime word, with the marked larger prime in
front. Every full square is now available to the existing selected-prefix
allocation and to the full-word repair when the right capacity is below one.
The rough cutoff bounds the number of remaining slots using only the
residual exponent. -/
theorem manuscriptRows_pairPolicy_dwell_support {depth mesh : ℕ}
    (P : CapPlan depth mesh) {level : ℝ} (hP : PlanCeiling P level)
    (left right seed : ℝ) (hseed : seed ≤ level) {N : ℕ} (hN : 1 < N)
    {E : Pair → Prop} {t : Pair} (ht : t ∈ manuscriptRows N E) (w : ℝ)
    (hhalf : 1 / 2 ≤ level)
    (hfirst : coordinate N t.2 + coordinate N t.1 + 2 * a ≤ level)
    {q : ℕ} (hq : q ∈ fixedEvenRoughSupport (pairPolicy P left right seed N t)
      N (Nat.ceil (cutoff N)) w (cutoff N)) :
    ∃ primes : List ℕ, primes.prod = q ∧ (∀ p ∈ primes, p.Prime) ∧
      (∀ τ : ℝ, (N : ℝ) ^ τ ≤ w →
        (primes.length : ℝ) * τ ≤ level - (coordinate N t.2 + coordinate N t.1)) ∧
      actualDwellSupport ((N : ℝ) ^ level) (t.2 :: t.1 :: primes) := by
  obtain ⟨primes, hprod, hp, hsum, htail, hsub⟩ :=
    manuscript_pairPolicy_retained_word P hP left right seed hseed hN w hfirst hq
  obtain ⟨htp, htq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  have hp1 := (mem_chenAdditivePrimeCarrier.mp htp).2.1
  have hp2 := (mem_chenAdditivePrimeCarrier.mp htq).2.1
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hpos (p : ℕ) (hm : p ∈ t.2 :: t.1 :: primes) : 0 < p := by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp2.pos
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hp1.pos
    · exact (hp p hm).pos
  have hroot := mem_currentChenUpsilon6LogRectangle.mp (manuscriptRows_mem_domain hN ht).1
  have hy : coordinate N t.2 < d := hroot.2.2.2
  have hx : coordinate N t.1 < h := hroot.2.1
  refine ⟨primes, hprod, hp, ?_, dwell_of_exponent_squares hNr level _ hpos ?_⟩
  · intro τ hτ
    have hmin (p : ℕ) (hpm : p ∈ primes) : τ ≤ coordinate N p := by
      apply (Real.rpow_le_rpow_left_iff hNr).mp
      rw [coordinate_power hNr (hp p hpm).pos]
      exact hτ.trans (mem_roughPrimeUniverse_lower (hsub.subset hpm))
    have hlength (ps : List ℕ) (hslots : ∀ p ∈ ps, τ ≤ coordinate N p) :
        (ps.length : ℝ) * τ ≤ (ps.map (coordinate N)).sum := by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        have hpmin := hslots p (List.mem_cons_self ..)
        have hps := ih (fun q hq => hslots q (List.mem_cons_of_mem p hq))
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          List.map_cons, List.sum_cons]
        linarith only [hpmin, hps]
    exact (hlength primes hmin).trans (by linarith only [hsum])
  · change (0 + 2 * coordinate N t.2 ≤ level) ∧
      ((0 + coordinate N t.2) + 2 * coordinate N t.1 ≤ level) ∧ _
    simp only [zero_add]
    exact ⟨by norm_num [d] at hy; linarith only [hy, hhalf],
      by norm_num [h, a] at hx hfirst; linarith only [hx, hfirst], htail⟩

/-- The marked pair-root policy gives primitive squarefree active moduli
within the full carrier reserve after the small-prime attachment. -/
theorem manuscriptRows_pairPolicy_active_block_data {depth mesh : ℕ}
    (P : CapPlan depth mesh) (hP : PlanCeiling P (153 / 256))
    (left right seed : ℝ) (hseed : seed ≤ 153 / 256) {N : ℕ} (hN : 1 < N)
    {E : Pair → Prop} {t : Pair} (ht : t ∈ manuscriptRows N E)
    {precision : ℝ} (he : 0 < precision) (heSmall : precision < 1 / 1000)
    {x : ℕ × ℕ} :
    let policy := pairPolicy P left right seed N t
    let cap := Nat.ceil (cutoff N)
    let w := manuscriptBetaCutoff N precision
    let L := manuscriptBetaLevel N precision
    let b := t.1 * t.2
    let m := (b * x.1) * x.2
    x ∈ P5CausalRhoFactorization.activePairs policy N cap w (cutoff N) L →
      Nat.Coprime b x.1 ∧ Nat.Coprime b x.2 ∧ Nat.Coprime x.1 x.2 ∧
        Squarefree m ∧ Nat.Coprime m N ∧
          |P5CausalRhoFactorization.coefficient policy N cap w (cutoff N) L x| ≤ 1 ∧
          (m : ℝ) < (N : ℝ) ^ (599 / 1000 : ℝ) := by
  dsimp only
  intro hx
  have hw := (manuscriptBeta_gates hN he
    (heSmall.trans (by norm_num : (1 : ℝ) / 1000 < 1 / 8))).2.2
  have hpair := (Finset.mem_filter.mp hx).1
  obtain ⟨hb1, hb2, h12, hsf, hcop⟩ := P5CausalRhoFactorization.original_U6_three_block_data
    (Finset.mem_filter.mp ht).1 _ _ _ hw hpair
  have hk : x.1 * x.2 ∈ P5CausalRhoQuotientBridge.active
      (pairPolicy P left right seed N t) N (Nat.ceil (cutoff N))
      (manuscriptBetaCutoff N precision) (cutoff N) (manuscriptBetaLevel N precision) := by
    rw [P5CausalRhoFactorization.active_eq_image]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  refine ⟨hb1, hb2, h12, hsf, hcop,
    P5CausalRhoFactorization.coefficient_abs_le_one _ _ _ _ _ _ hpair, ?_⟩
  rw [Nat.mul_assoc]
  exact manuscriptBeta_active_lt_total_carrier hN _ heSmall
    (fun _ hq _ => manuscriptRows_pairPolicy_marked_rough_le P hP left right seed hseed
      hN ht _ hq) hk

/-- The original larger marked slot is selected at the sixth root. Its
two upper constraints and lower constraint hold for the enlarged endpoint
at the local complete-product scale, using the reserve below the root cap. -/
theorem manuscriptRows_selected_critical_interval {N : ℕ} (hN : 1 < N)
    {E : Pair → Prop} {t : Pair} (ht : t ∈ manuscriptRows N E)
    {e kappa zeta q0 cover upper : ℝ} (he : 0 < e) (heSmall : e ≤ 1 / 1000)
    (hkappa : kappa ≤ e / 8) (hzeta : zeta ≤ e / 16)
    (hq0 : 1 ≤ q0) (hqmax : q0 ≤ 1 + kappa)
    (hcover : cover ≤ physicalLevel (currentChenUpsilon6LogCoordinates N t 0)
        (currentChenUpsilon6LogCoordinates N t 1) - e)
    (hupper : currentChenUpsilon6LogCoordinates N t 1 ≤ upper)
    (hinflate : upper ≤ currentChenUpsilon6LogCoordinates N t 1 + e / 32) :
    let theta := q0 * cover + 2 * zeta
    2 * theta - 1 ≤ q0 * upper ∧
      q0 * upper ≤ actualSelectedSubproductUpper (1 + 3 * kappa) theta := by
  let x := currentChenUpsilon6LogCoordinates N t
  let theta := q0 * cover + 2 * zeta
  have hx := (manuscriptRows_mem_domain hN ht).1
  obtain ⟨ha, _, htlo, hthi⟩ := mem_currentChenUpsilon6LogRectangle.mp hx
  have hv := physicalLevel_eq_v_of_sixth ha htlo
  have hcap := original_U6_level_le_cap x
  have hcle : cover ≤ 1 := by linarith only [hcover, hcap, he]
  have hscaleCover : (q0 - 1) * cover ≤ kappa :=
    (mul_le_of_le_one_right (sub_nonneg.mpr hq0) hcle).trans (by linarith only [hqmax])
  have htheta : theta + e / 2 ≤ VariableEnvelope.v (x 1) := by
    dsimp only [theta]
    linarith only [hscaleCover, hcover, hv, hkappa, hzeta, he]
  have hupperHalf : upper ≤ 1 / 2 := by
    norm_num [d] at hthi
    linarith only [hthi, hinflate, heSmall]
  have hupperNonneg : 0 ≤ upper := by
    norm_num [h] at htlo
    linarith only [htlo, hupper]
  have hslotLower : x 1 ≤ q0 * upper := hupper.trans (le_mul_of_one_le_left hupperNonneg hq0)
  have hscaleUpper : (q0 - 1) * upper ≤ e / 16 := by
    calc
      _ ≤ (q0 - 1) * (1 / 2) := mul_le_mul_of_nonneg_left hupperHalf (sub_nonneg.mpr hq0)
      _ ≤ _ := by linarith only [hqmax, hkappa]
  have hslotUpper : q0 * upper ≤ x 1 + e / 8 := by
    linarith only [hscaleUpper, hinflate, he]
  have hmargin : theta + e / 4 ≤ VariableEnvelope.v (q0 * upper) := by
    rw [VariableEnvelope.v_eq_min] at htheta ⊢
    have hleft := htheta.trans (min_le_left _ _)
    have hright := htheta.trans (min_le_right _ _)
    refine le_min ?_ ?_
    · dsimp only [VariableEnvelope.A] at hleft ⊢
      linarith only [hleft, hslotLower, he]
    · dsimp only [VariableEnvelope.C] at hright ⊢
      linarith only [hright, hslotUpper, he]
  exact (actualSelectedSubproduct_critical_iff _ _ _).mp
    ((le_add_of_nonneg_right (show 0 ≤ e / 8 by positivity)).trans
      (actualSelectedSubproductV_residue_margin he.le (by linarith only [hkappa, he]) hmargin))

end
end ImbalancedChen.P5U6CausalLevelGeometry
