import ImbalancedChen.P3BM001ActualSquareRoughInnerCount
import ImbalancedChen.P3BM001ActualSquareRoughShiftCount
import ImbalancedChen.P3BM001ActualSquareCommonAlpha
import ImbalancedChen.P3BM001ActualSquareRestorationCount
import Batteries.Tactic.OpenPrivate

/-!
# The actual rough-modulus branch with a prime in the common modulus

The low-divisor part retains the exact square progression saving. The
complement is paid by a higher mixed moment on the positive product
window. Both shifted arguments remain nonzero.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter Asymptotics
open scoped BigOperators Topology

open private squareCommon_qd_divisor_sum_le squareCommon_product_weight_le
  from ImbalancedChen.P3BM001ActualSquareCommonAlpha
open private square_restoration_class_card_le from ImbalancedChen.P3BM001ActualSquareRestorationCount

private abbrev roughInnerTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => roughInnerTau

private abbrev roughInnerShift (a : MediumAtom) (v : ℕ) : ℕ :=
  (a.residue - (v : ℤ)).natAbs

/-- The signed square-divisibility events in the original positive product
window, with witnesses no larger than the actual common modulus cap. -/
def squareRoughInsideEvents (a : MediumAtom) (j : ℕ) : Finset ℕ :=
  squareShiftExceptions a.residue (Nat.floor (5*a.scale))
    (Nat.ceil (a.scale ^ (1 / (Real.log (Real.log a.scale))^3)))
    (Nat.floor (5*(a.Q1*(2 : ℝ)^j)))

private def roughInsideBase (a : MediumAtom) (ell n₁ n₂ m : ℕ) : Prop :=
  Nat.ModEq ell n₁ n₂ ∧
    (roughInnerShift a (n₁*m) ≠ 0 ∧ ell ∣ roughInnerShift a (n₁*m)) ∧
    (roughInnerShift a (n₂*m) ≠ 0 ∧ ell ∣ roughInnerShift a (n₂*m))

/-- Symmetric support for the common-modulus branch of the actual
rough rejection. One of the two signed shifted products has a square. -/
def squareRoughInsideKeep (a : MediumAtom) (j ell n₁ n₂ m : ℕ) : Prop :=
  (roughInnerShift a (n₁*m) ≠ 0 ∧ ell ∣ roughInnerShift a (n₁*m)) ∧
  (roughInnerShift a (n₂*m) ≠ 0 ∧ ell ∣ roughInnerShift a (n₂*m)) ∧
  (n₁*m ∈ squareRoughInsideEvents a j ∨ n₂*m ∈ squareRoughInsideEvents a j)

theorem squareRoughInsideKeep_comm (a : MediumAtom) (j ell n₁ n₂ m : ℕ) :
    squareRoughInsideKeep a j ell n₁ n₂ m ↔ squareRoughInsideKeep a j ell n₂ n₁ m := by
  unfold squareRoughInsideKeep
  tauto

/-- The one-sided nonnegative shifted energy supplied by the actual
signed S3 bound for the common-modulus square branch. -/
def squareRoughInside_shiftedEnergy (a : MediumAtom) (j : ℕ) : ℝ :=
  ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
    ∑ n₁ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
      let W := roughInnerShift a (n₁*m)
      if W ≠ 0 ∧ q*d ∣ W then τ d^2 * τ W^4 *
        ((a.alphaCarrier.filter (fun n₂ =>
          Nat.ModEq (q*d) n₁ n₂ ∧ squareRoughInsideKeep a j (q*d) n₁ n₂ m)).card : ℝ)
      else 0

private def roughInsideHighWeight (a : MediumAtom) (v : ℕ) : ℝ :=
  τ v^2 * τ (roughInnerShift a v)^12

private theorem roughInner_tau_one_le {n : ℕ} (hn : n ≠ 0) : 1 ≤ τ n := by
  exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)

private theorem roughInner_product_mem (a : MediumAtom) {n m : ℕ}
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V)
    (hn : n ∈ a.alphaCarrier) (hm : m ∈ smoothMajorantCarrier a.V) :
    n*m ∈ Ioc 0 (Nat.floor (5*a.scale)) := by
  have hn' : n ∈ factorCarrier a.U := (mem_filter.mp hn).1
  have hnb := e1FactorCarrier_bounds (zero_le_one.trans hU) hn'
  have hnpos : 0 < n := by exact_mod_cast zero_lt_one.trans_le (hU.trans hnb.1)
  refine mem_Ioc.mpr ⟨Nat.mul_pos hnpos (smoothMajorantCarrier_pos hV hm), Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*a.U)*(5*a.V/2) := mul_le_mul hnb.2
      (smoothMajorantCarrier_bounds hV hm).2 (Nat.cast_nonneg m) (by positivity)
    _ = _ := by unfold MediumAtom.scale; ring

private theorem roughInner_high_product_le (a : MediumAtom) {v₁ v : ℕ} {H w : ℝ}
    (hH : 0 < H) (hv₁ : v₁ ≠ 0) (hv : v ≠ 0) (hW : roughInnerShift a v ≠ 0)
    (hw : w ≤ τ (roughInnerShift a v₁)^6)
    (hHigh : H ≤ τ v ∨ H ≤ τ (roughInnerShift a v)) :
    w ≤ (roughInsideHighWeight a v₁ + roughInsideHighWeight a v) / H := by
  have hv12 : 1 ≤ τ v^2 := one_le_pow₀ (roughInner_tau_one_le hv)
  have hv₁2 : 1 ≤ τ v₁^2 := one_le_pow₀ (roughInner_tau_one_le hv₁)
  have hW1 := roughInner_tau_one_le hW
  have hchoose : ∃ T : ℝ, H ≤ T ∧ T^2 ≤ roughInsideHighWeight a v := by
    rcases hHigh with h | h
    · refine ⟨τ v, h, ?_⟩
      unfold roughInsideHighWeight
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hW1)
    · refine ⟨τ (roughInnerShift a v), h, ?_⟩
      unfold roughInsideHighWeight
      exact (pow_le_pow_right₀ hW1 (by norm_num : (2 : ℕ) ≤ 12)).trans
        (le_mul_of_one_le_left (by positivity) hv12)
  obtain ⟨T,hHT,hT⟩ := hchoose
  apply (le_div_iff₀ hH).mpr
  calc
    _ ≤ τ (roughInnerShift a v₁)^6*T :=
      mul_le_mul hw hHT hH.le (by positivity)
    _ ≤ (τ (roughInnerShift a v₁)^6)^2 + T^2 := by
      nlinarith only [sq_nonneg (τ (roughInnerShift a v₁)^6 - T),
        sq_nonneg (τ (roughInnerShift a v₁)^6), sq_nonneg T]
    _ ≤ _ := by
      apply add_le_add _ hT
      rw [← pow_mul]
      unfold roughInsideHighWeight
      exact le_mul_of_one_le_left (by positivity) hv₁2

private theorem roughInner_indicator_nonneg (P : Prop) : 0 ≤ (if P then (1:ℝ) else 0) := by
  split_ifs <;> norm_num

private theorem roughInner_cell_le (a : MediumAtom) (j q d n₁ n₂ m : ℕ) {H : ℝ}
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) (hH : 0 < H)
    (hn₁ : n₁ ∈ a.alphaCarrier) (hn₂ : n₂ ∈ a.alphaCarrier)
    (hm : m ∈ smoothMajorantCarrier a.V) :
    (if Nat.ModEq (q*d) n₁ n₂ ∧ squareRoughInsideKeep a j (q*d) n₁ n₂ m
      then τ d^2 * τ (roughInnerShift a (n₁*m))^4 else 0) ≤
      H^6 * ((if squareRoughInnerRetainedGate a (squareRoughInsideEvents a j) H q d n₁ n₂ m then (1:ℝ) else 0) +
        (if squareRoughInnerRetainedGate a (squareRoughInsideEvents a j) H q d n₂ n₁ m then (1:ℝ) else 0)) +
      (2/H) * (if roughInsideBase a (q*d) n₁ n₂ m then
        roughInsideHighWeight a (n₁*m) + roughInsideHighWeight a (n₂*m) else 0) := by
  have hlow_nonneg : 0 ≤
      H^6 * ((if squareRoughInnerRetainedGate a (squareRoughInsideEvents a j) H q d n₁ n₂ m then (1:ℝ) else 0) +
        (if squareRoughInnerRetainedGate a (squareRoughInsideEvents a j) H q d n₂ n₁ m then (1:ℝ) else 0)) :=
    mul_nonneg (by positivity) (add_nonneg (roughInner_indicator_nonneg _) (roughInner_indicator_nonneg _))
  have hhigh_nonneg : 0 ≤ (2/H) * (if roughInsideBase a (q*d) n₁ n₂ m then
      roughInsideHighWeight a (n₁*m) + roughInsideHighWeight a (n₂*m) else 0) := by
    apply mul_nonneg (by positivity)
    unfold roughInsideHighWeight
    split_ifs <;> positivity
  by_cases hg : Nat.ModEq (q*d) n₁ n₂ ∧ squareRoughInsideKeep a j (q*d) n₁ n₂ m
  · rw [if_pos hg]
    have hb : roughInsideBase a (q*d) n₁ n₂ m := ⟨hg.1,hg.2.1,hg.2.2.1⟩
    have hv₁ := (mem_Ioc.mp (roughInner_product_mem a hU hV hn₁ hm)).1.ne'
    have hv₂ := (mem_Ioc.mp (roughInner_product_mem a hU hV hn₂ hm)).1.ne'
    have hdW : d ∣ roughInnerShift a (n₁*m) := (dvd_mul_left d q).trans hb.2.1.2
    have htd : τ d ≤ τ (roughInnerShift a (n₁*m)) := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hb.2.1.1 hdW)
    have hw : τ d^2 * τ (roughInnerShift a (n₁*m))^4 ≤
        τ (roughInnerShift a (n₁*m))^6 := by
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) htd 2) (by positivity)).trans_eq (by ring)
    by_cases hl₁ : τ (n₁*m) ≤ H ∧ τ (roughInnerShift a (n₁*m)) ≤ H
    · by_cases hl₂ : τ (n₂*m) ≤ H ∧ τ (roughInnerShift a (n₂*m)) ≤ H
      · have hbH := hw.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hl₁.2 6)
        rcases hg.2.2.2 with hrare | hrare
        · have hr : squareRoughInnerRetainedGate a (squareRoughInsideEvents a j) H q d n₁ n₂ m :=
            ⟨hb.2.1.1, hb.2.1.2, hb.1, hrare, hl₁.1, hl₁.2⟩
          rw [if_pos hr]
          have hle : (1 : ℝ) ≤ 1 + (if squareRoughInnerRetainedGate a
              (squareRoughInsideEvents a j) H q d n₂ n₁ m then (1:ℝ) else 0) :=
            le_add_of_nonneg_right (roughInner_indicator_nonneg _)
          refine hbH.trans ((?_: H^6 ≤ H^6 * _).trans (le_add_of_nonneg_right hhigh_nonneg))
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ H^6)
        · have hr : squareRoughInnerRetainedGate a (squareRoughInsideEvents a j) H q d n₂ n₁ m :=
            ⟨hb.2.2.1, hb.2.2.2, hb.1.symm, hrare, hl₂.1, hl₂.2⟩
          rw [if_pos hr]
          have hle : (1 : ℝ) ≤ (if squareRoughInnerRetainedGate a
              (squareRoughInsideEvents a j) H q d n₁ n₂ m then (1:ℝ) else 0) + 1 :=
            le_add_of_nonneg_left (roughInner_indicator_nonneg _)
          refine hbH.trans ((?_: H^6 ≤ H^6 * _).trans (le_add_of_nonneg_right hhigh_nonneg))
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ H^6)
      · have hHigh : H ≤ τ (n₂*m) ∨ H ≤ τ (roughInnerShift a (n₂*m)) := by
          by_cases h : τ (n₂*m) ≤ H
          · exact Or.inr (le_of_not_ge (fun hh => hl₂ ⟨h,hh⟩))
          · exact Or.inl (le_of_not_ge h)
        rw [if_pos hb]
        refine (roughInner_high_product_le a hH hv₁ hv₂ hb.2.2.1 hw hHigh).trans ?_
        have hpos : 0 ≤ roughInsideHighWeight a (n₁*m) + roughInsideHighWeight a (n₂*m) := by
          unfold roughInsideHighWeight
          positivity
        simp only [div_eq_mul_inv]
        nlinarith only [hlow_nonneg, mul_nonneg hpos (inv_nonneg.mpr hH.le)]
    · have hHigh : H ≤ τ (n₁*m) ∨ H ≤ τ (roughInnerShift a (n₁*m)) := by
        by_cases h : τ (n₁*m) ≤ H
        · exact Or.inr (le_of_not_ge (fun hh => hl₁ ⟨h,hh⟩))
        · exact Or.inl (le_of_not_ge h)
      rw [if_pos hb]
      refine (roughInner_high_product_le a hH hv₁ hv₁ hb.2.1.1 hw hHigh).trans ?_
      have hpos : 0 ≤ roughInsideHighWeight a (n₂*m) := by unfold roughInsideHighWeight; positivity
      simp only [div_eq_mul_inv]
      nlinarith only [hlow_nonneg, mul_nonneg hpos (inv_nonneg.mpr hH.le)]
  · rw [if_neg hg]
    exact add_nonneg hlow_nonneg hhigh_nonneg

private theorem roughInner_one_weight_le (a : MediumAtom) (j : ℕ)
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) (hQ : 1 ≤ a.Q1) :
    (∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
      ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
        if roughInsideBase a (q*d) n₁ n₂ m then roughInsideHighWeight a (n₁*m) else 0) ≤
      (4*a.U/(a.Q1*(2:ℝ)^j)+1) *
        ∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v:ℤ) ≠ a.residue),
          τ v^4 * τ (roughInnerShift a v)^16 := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let S := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let Y := a.Q1*(2:ℝ)^j
  let K := 4*a.U/Y+1
  let G (q d n m : ℕ) : ℝ :=
    if roughInnerShift a (n*m) ≠ 0 ∧ q*d ∣ roughInnerShift a (n*m)
      then roughInsideHighWeight a (n*m) * K else 0
  let F (v : ℕ) : ℝ :=
    if roughInnerShift a v ≠ 0 then τ (roughInnerShift a v)^4 * roughInsideHighWeight a v else 0
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hF (v : ℕ) : 0 ≤ F v := by
    unfold F roughInsideHighWeight
    split_ifs <;> positivity
  have hrow (q d n m : ℕ) (hq : q ∈ Q) (hd : d ∈ D) :
      (∑ n₂ ∈ S, if roughInsideBase a (q*d) n n₂ m then roughInsideHighWeight a (n*m) else 0) ≤
        G q d n m := by
    by_cases hw : roughInnerShift a (n*m) ≠ 0 ∧ q*d ∣ roughInnerShift a (n*m)
    · have hqp := (mem_filter.mp hq).1
      have hell := Nat.mul_pos (smoothMajorantCarrier_pos hQ hqp) (dyadicCarrier_pos hd)
      have hgeom : Y/2 ≤ ((q*d : ℕ) : ℝ) :=
        (smoothMajorant_dyadic_product_bounds hQ hqp hd).1
      have hc : ((S.filter (fun n₂ => Nat.ModEq (q*d) n n₂)).card : ℝ) ≤ K := by
        refine (square_restoration_class_card_le a (q*d) n hU hell).trans ?_
        dsimp only [K]
        refine add_le_add ?_ le_rfl
        calc
          _ ≤ 2*a.U/(Y/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hgeom
          _ = _ := by rw [div_div_eq_mul_div]; ring
      have hp : 0 ≤ roughInsideHighWeight a (n*m) := by unfold roughInsideHighWeight; positivity
      simp only [G, if_pos hw]
      calc
        _ ≤ ∑ n₂ ∈ S, if Nat.ModEq (q*d) n n₂ then roughInsideHighWeight a (n*m) else 0 := by
          refine sum_le_sum fun n₂ _ => ?_
          by_cases h : roughInsideBase a (q*d) n n₂ m
          · rw [if_pos h, if_pos h.1]
          · rw [if_neg h]
            split_ifs
            · exact hp
            · exact le_rfl
        _ = roughInsideHighWeight a (n*m) *
            ((S.filter (fun n₂ => Nat.ModEq (q*d) n n₂)).card : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hp
    · have hzero : (∑ n₂ ∈ S, if roughInsideBase a (q*d) n n₂ m
          then roughInsideHighWeight a (n*m) else 0) = 0 :=
        sum_eq_zero fun n₂ _ => if_neg (fun h => hw h.2.1)
      simp only [hzero, G, if_neg hw, le_refl]
  have hcollapse (n m : ℕ) : (∑ q ∈ Q, ∑ d ∈ D, G q d n m) ≤ K * F (n*m) := by
    let W := roughInnerShift a (n*m)
    by_cases hW : W ≠ 0
    · have hp : 0 ≤ roughInsideHighWeight a (n*m) := by unfold roughInsideHighWeight; positivity
      calc
        _ ≤ ∑ q ∈ Q, ∑ d ∈ D,
            if q*d ∣ W then τ d^2 * (roughInsideHighWeight a (n*m) * K) else 0 := by
          refine sum_le_sum fun q _ => sum_le_sum fun d hd => ?_
          by_cases h : q*d ∣ W
          · have hw : roughInnerShift a (n*m) ≠ 0 ∧ q*d ∣ roughInnerShift a (n*m) :=
              ⟨hW,h⟩
            simp only [G, if_pos hw, if_pos h]
            exact le_mul_of_one_le_left (mul_nonneg hp hK)
              (one_le_pow₀ (roughInner_tau_one_le (dyadicCarrier_pos hd).ne'))
          · have hw : ¬ (roughInnerShift a (n*m) ≠ 0 ∧ q*d ∣ roughInnerShift a (n*m)) :=
              fun hg => h hg.2
            simp only [G, if_neg hw, if_neg h, le_refl]
        _ = (∑ q ∈ Q, ∑ d ∈ D, if q*d ∣ W then τ d^2 else 0) *
              (roughInsideHighWeight a (n*m) * K) := by
          simp only [sum_mul]
          refine sum_congr rfl fun q _ => sum_congr rfl fun d _ => ?_
          split_ifs <;> simp
        _ ≤ τ W^4 * (roughInsideHighWeight a (n*m) * K) :=
          mul_le_mul_of_nonneg_right (squareCommon_qd_divisor_sum_le Q D hW) (mul_nonneg hp hK)
        _ = _ := by
          have hw : roughInnerShift a (n*m) ≠ 0 := hW
          simp only [F, if_pos hw, W]
          ring
    · have hz : roughInnerShift a (n*m) = 0 := not_not.mp hW
      simp only [G, F, hz, ne_eq, not_true_eq_false, false_and, if_false, sum_const_zero, mul_zero, le_refl]
  calc
    _ = ∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ S, ∑ m ∈ M, ∑ n₂ ∈ S,
          if roughInsideBase a (q*d) n₁ n₂ m then roughInsideHighWeight a (n₁*m) else 0 := by
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      exact sum_comm
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ n ∈ S, ∑ m ∈ M, G q d n m :=
      sum_le_sum fun q hq => sum_le_sum fun d hd => sum_le_sum fun n _ =>
        sum_le_sum fun m _ => hrow q d n m hq hd
    _ = ∑ t ∈ (Q ×ˢ D) ×ˢ (S ×ˢ M), G t.1.1 t.1.2 t.2.1 t.2.2 := by simp only [sum_product]
    _ = ∑ n ∈ S, ∑ m ∈ M, ∑ q ∈ Q, ∑ d ∈ D, G q d n m := by
      rw [sum_product, sum_comm]
      simp only [sum_product]
    _ ≤ ∑ n ∈ S, ∑ m ∈ M, K * F (n*m) :=
      sum_le_sum fun n _ => sum_le_sum fun m _ => hcollapse n m
    _ ≤ ∑ n ∈ S, ∑ m ∈ M, K * (τ n * F (n*m)) := by
      refine sum_le_sum fun n hn => sum_le_sum fun m hm => ?_
      have hnm := (mem_Ioc.mp (roughInner_product_mem a hU hV hn hm)).1.ne'
      have hn0 : n ≠ 0 := fun h => hnm (by simp only [h, zero_mul])
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hF _) (roughInner_tau_one_le hn0)) hK
    _ = K * ∑ n ∈ S, ∑ m ∈ M, τ n * F (n*m) := by simp only [mul_sum]
    _ ≤ K * ∑ v ∈ Ioc 0 (Nat.floor (5*a.scale)), τ v^2 * F v :=
      mul_le_mul_of_nonneg_left (squareCommon_product_weight_le a hU hV F hF) hK
    _ = _ := by
      congr 1
      rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      have hshift : roughInnerShift a v ≠ 0 ↔ (v:ℤ) ≠ a.residue := by
        simp only [roughInnerShift, Int.natAbs_ne_zero, sub_ne_zero, ne_comm]
      by_cases hv : (v:ℤ) ≠ a.residue
      · simp only [F, if_pos (hshift.mpr hv), if_pos hv, roughInsideHighWeight]
        ring
      · simp only [F, if_neg (fun h => hv (hshift.mp h)), if_neg hv, mul_zero]

private theorem roughInsideBase_comm (a : MediumAtom) (ell n₁ n₂ m : ℕ) :
    roughInsideBase a ell n₁ n₂ m ↔ roughInsideBase a ell n₂ n₁ m := by
  constructor <;> intro h <;> exact ⟨h.1.symm,h.2.2,h.2.1⟩

private theorem roughInner_energy_eq_rows (a : MediumAtom) (j : ℕ) :
    squareRoughInside_shiftedEnergy a j =
      ∑ q ∈ primitiveSmoothMajorantCarrier a, ∑ d ∈ dyadicCarrier j,
        ∑ n₁ ∈ a.alphaCarrier, ∑ n₂ ∈ a.alphaCarrier, ∑ m ∈ smoothMajorantCarrier a.V,
          if Nat.ModEq (q*d) n₁ n₂ ∧ squareRoughInsideKeep a j (q*d) n₁ n₂ m
            then τ d^2 * τ (roughInnerShift a (n₁*m))^4 else 0 := by
  unfold squareRoughInside_shiftedEnergy
  refine sum_congr rfl fun q _ => sum_congr rfl fun d _ => sum_congr rfl fun n₁ _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  dsimp only
  by_cases hw : roughInnerShift a (n₁*m) ≠ 0 ∧ q*d ∣ roughInnerShift a (n₁*m)
  · rw [if_pos hw, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  · rw [if_neg hw]
    symm
    refine sum_eq_zero fun n₂ _ => if_neg ?_
    exact fun h => hw h.2.1

/-- Pay the two sides of the square branch, keeping the exact square
progression count in the retained term and a mixed moment in the tail. -/
theorem squareRoughInside_shiftedEnergy_le (a : MediumAtom) (j : ℕ)
    {H : ℝ} (hU : 1 ≤ a.U) (hV : 1 ≤ a.V) (hQ : 1 ≤ a.Q1) (hH : 0 < H) :
    squareRoughInside_shiftedEnergy a j ≤
      2*(4*a.U/(a.Q1*(2:ℝ)^j)+1)*H^9*(squareRoughInsideEvents a j).card +
      (4*(4*a.U/(a.Q1*(2:ℝ)^j)+1)/H) *
        ∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v:ℤ) ≠ a.residue),
          τ v^4 * τ (roughInnerShift a v)^16 := by
  let Q := primitiveSmoothMajorantCarrier a
  let D := dyadicCarrier j
  let S := a.alphaCarrier
  let M := smoothMajorantCarrier a.V
  let E := squareRoughInsideEvents a j
  let K := 4*a.U/(a.Q1*(2:ℝ)^j)+1
  let low (q d n₁ n₂ m : ℕ) : ℝ :=
    if squareRoughInnerRetainedGate a E H q d n₁ n₂ m then 1 else 0
  let high (q d n₁ n₂ m : ℕ) : ℝ :=
    if roughInsideBase a (q*d) n₁ n₂ m then roughInsideHighWeight a (n₁*m) else 0
  have hsplit (q d n₁ n₂ m : ℕ) :
      (if roughInsideBase a (q*d) n₁ n₂ m then
        roughInsideHighWeight a (n₁*m) + roughInsideHighWeight a (n₂*m) else 0) =
      high q d n₁ n₂ m + high q d n₂ n₁ m := by
    dsimp only [high]
    rw [← roughInsideBase_comm a (q*d) n₁ n₂ m]
    split_ifs <;> simp
  have hswap (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
      (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ m ∈ M, G q d n₂ n₁ m) =
        (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ m ∈ M, G q d n₁ n₂ m) := by
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    exact sum_comm
  rw [roughInner_energy_eq_rows]
  calc
    _ ≤ ∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ m ∈ M,
          (H^6 * (low q d n₁ n₂ m + low q d n₂ n₁ m) +
            (2/H) * (high q d n₁ n₂ m + high q d n₂ n₁ m)) := by
      refine sum_le_sum fun q _ => sum_le_sum fun d _ => sum_le_sum fun n₁ hn₁ =>
        sum_le_sum fun n₂ hn₂ => sum_le_sum fun m hm => ?_
      rw [← hsplit]
      exact roughInner_cell_le a j q d n₁ n₂ m hU hV hH hn₁ hn₂ hm
    _ = H^6 * ((∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ m ∈ M, low q d n₁ n₂ m) +
          (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ m ∈ M, low q d n₁ n₂ m)) +
        (2/H) * ((∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ m ∈ M, high q d n₁ n₂ m) +
          (∑ q ∈ Q, ∑ d ∈ D, ∑ n₁ ∈ S, ∑ n₂ ∈ S, ∑ m ∈ M, high q d n₁ n₂ m)) := by
      simp only [sum_add_distrib, ← mul_sum, hswap low, hswap high]
    _ ≤ H^6 * (K*H^3*E.card + K*H^3*E.card) +
        (2/H) * (K * (∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v:ℤ) ≠ a.residue),
          τ v^4 * τ (roughInnerShift a v)^16) +
        K * (∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v:ℤ) ≠ a.residue),
          τ v^4 * τ (roughInnerShift a v)^16)) := by
      have hlow := squareRoughInnerRetained_count_le a j E hU hV hQ hH.le
      have hhigh := roughInner_one_weight_le a j hU hV hQ
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hlow hlow) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hhigh hhigh) (by positivity))
    _ = _ := by
      dsimp only [K, E]
      ring

/-- The actual inner rough branch has arbitrary logarithmic saving. The
retained square count gives a factor 1/(ceil z-1) before the cutoff tail
is paid by the signed mixed moment. -/
theorem exists_squareRoughInside_shiftedEnergy_log_saving (sigma kappa : ℝ)
    (hsigma : 0 < sigma) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ (B : ℕ) (c0 : ℝ) (a : MediumAtom),
      a.scale = x → MediumAdmissible B sigma kappa c0 a →
      ∀ j k : ℕ, (∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k, actualDispersionLambda a d r ≠ 0) →
        squareRoughInside_shiftedEnergy a j ≤
          C*a.V*a.U^2/(a.Q1*(2:ℝ)^j*(Real.log x)^A) := by
  obtain ⟨C,hC,E,hMoment⟩ :=
    eventually_mixedShiftedDivisorPowers_offDiagonal_le (1+kappa) 4 16
  let P := A+(E+A)*9
  have hSmall : (fun x : ℝ => (Real.log x)^P) =o[atTop] (fun x => x^(sigma/2)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (P:ℝ) (half_pos hsigma)
  refine ⟨100+20*C, by positivity, ?_⟩
  filter_upwards [hMoment, eventually_roughCutoff_ceil_sub_one_ge_log_pow P,
    hSmall.bound (by norm_num : (0:ℝ)<1), eventually_e1SplitScale_reserve hsigma,
    eventually_ge_atTop (2:ℝ)] with x hMom hCut hSmall hReserve hx
  intro B c0 a hax hAdm j k hOcc
  let l := Real.log x
  let H := l^(E+A)
  let L := l^P
  let z := a.scale^(1 / (Real.log (Real.log a.scale))^3)
  let y := a.scale^(1 / Real.log (Real.log a.scale))
  let Y := a.Q1*(2:ℝ)^j
  let K := 4*a.U/Y+1
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hl : 0 < l := Real.log_pos (by linarith)
  have hH : 0 < H := pow_pos hl _
  have hL : 0 < L := pow_pos hl _
  have hU := hAdm.1
  have hV := hAdm.2.1
  have hQ := hAdm.2.2.1
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hUx : a.U ≤ x := by
    rw [← hax, MediumAtom.scale]
    exact le_mul_of_one_le_right (by positivity) hV
  have hD : (2:ℝ)^j ≤ x^(sigma/2) :=
    (actualBlock_scale_bounds a z y j k hAdm.2.2.2.1 hAdm.2.2.2.2.1 hOcc).1.trans
      (by simpa only [y,hax] using hReserve.1)
  have hfirst : a.Q1 ≤ a.U*x^(-sigma) := by
    obtain ⟨_,_,_,_,_,_,_,_,hfirst,_⟩ := hAdm
    simpa only [hax] using hfirst.le
  have hYsmall : Y ≤ a.U*x^(-(sigma/2)) := by
    dsimp only [Y]
    calc
      _ ≤ (a.U*x^(-sigma))*x^(sigma/2) :=
        mul_le_mul hfirst hD (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
  have hYu : Y ≤ a.U := hYsmall.trans (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)))
  have hKbound : K ≤ 5*(a.U/Y) := by
    have hunit : (1:ℝ) ≤ a.U/Y := (le_div_iff₀ hY).mpr (by simpa only [one_mul] using hYu)
    dsimp only [K]
    calc
      _ ≤ 4*a.U/Y+a.U/Y := add_le_add le_rfl hunit
      _ = _ := by ring
  have hLv : L ≤ x^(sigma/2) := by
    simpa only [L,l, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl.le P),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hSmall
  have hYL : Y*L ≤ x := by
    calc
      _ ≤ (a.U*x^(-(sigma/2)))*x^(sigma/2) :=
        mul_le_mul hYsmall hLv hL.le (by positivity)
      _ = a.U := by rw [mul_assoc, ← Real.rpow_add hx0]; simp
      _ ≤ _ := hUx
  have hCut' : L ≤ (Nat.ceil z : ℝ)-1 := by simpa only [z,hax] using hCut
  have hz2 : 2 ≤ Nat.ceil z := by
    have hh : (1 : ℕ) < Nat.ceil z := by
      exact_mod_cast (show (1:ℝ) < (Nat.ceil z : ℝ) by linarith only [hCut',hL])
    exact Nat.succ_le_of_lt hh
  have hEvents : (squareRoughInsideEvents a j).card ≤ 10*x/L := by
    have hN : ((Nat.floor (5*a.scale)) : ℝ) ≤ 5*x := by
      rw [hax]
      exact Nat.floor_le (by positivity)
    have hYf : ((Nat.floor (5*Y)) : ℝ) ≤ 5*Y := Nat.floor_le (by positivity)
    have hYdiv := (le_div_iff₀ hL).mpr hYL
    calc
      _ ≤ ((Nat.floor (5*a.scale)) : ℝ)/((Nat.ceil z:ℝ)-1) + ((Nat.floor (5*Y)) : ℝ) :=
        squareShiftExceptions_card_le _ _ _ _ hz2
      _ ≤ 5*x/L + 5*Y := add_le_add
        ((div_le_div_of_nonneg_right hN (hL.le.trans hCut')).trans
          (div_le_div_of_nonneg_left (by positivity) hL hCut')) hYf
      _ ≤ 5*x/L + 5*(x/L) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hYdiv (by norm_num))
      _ = _ := by ring
  have hres : (a.residue.natAbs : ℝ) ≤ x^(1+kappa) := by
    obtain ⟨_,_,_,_,_,_,_, hres, _⟩ := hAdm
    simpa only [hax] using hres
  have hM :
      (∑ v ∈ (Ioc 0 (Nat.floor (5*a.scale))).filter (fun v : ℕ => (v:ℤ) ≠ a.residue),
        τ v^4 * τ (roughInnerShift a v)^16) ≤ C*x*l^E := by
    simpa only [hax,l] using hMom a.residue hres
  refine (squareRoughInside_shiftedEnergy_le a j hU hV hQ hH).trans ?_
  change 2*K*H^9*(squareRoughInsideEvents a j).card + (4*K/H)*_ ≤ _
  calc
    _ ≤ 2*K*H^9*(10*x/L) + (4*K/H)*(C*x*l^E) :=
      add_le_add (mul_le_mul_of_nonneg_left hEvents (by positivity))
        (mul_le_mul_of_nonneg_left hM (by positivity))
    _ = (20+4*C)*K*x/l^A := by
      dsimp only [L,H,P]
      rw [pow_add l A ((E+A)*9), pow_mul l (E+A) 9, pow_add l E A]
      field_simp [hl.ne']
      ring
    _ ≤ (20+4*C)*(5*(a.U/Y))*x/l^A := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hKbound (by positivity)) hx0.le) (by positivity)
    _ = _ := by
      have hphys : x = a.U*a.V := by simpa only [MediumAtom.scale] using hax.symm
      change _ = (100+20*C)*a.V*a.U^2/(Y*l^A)
      rw [hphys]
      field_simp [hY.ne',hl.ne']
      ring

end
end ImbalancedChen.Part3.M001
