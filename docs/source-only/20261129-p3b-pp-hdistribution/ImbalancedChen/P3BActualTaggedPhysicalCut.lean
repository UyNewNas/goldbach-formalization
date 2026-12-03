import ImbalancedChen.P3BActualTaggedGroupTensor

/-! F043: the physical cuts in the unpaid tagged Medium sum depend
only on the product of its three modulus factors. -/
namespace ImbalancedChen.P3BActualTaggedPhysicalCut

noncomputable section
open Classical Finset Part3
open scoped BigOperators
open P3BActualTaggedUnitSlots P3BActualTaggedGroupTensor
open P5Z.UniqueHalfOpenDyadicFactors
open P4AExactModulusLogCut
open private endAt from ImbalancedChen.P3BActualTaggedUnitSlots

private def paidTest (N : ℕ) (ζ : ℝ) (d : MediumAtom) (q : ℕ) : Prop :=
  (q : ℝ) ≤ (N : ℝ)^(21/100:ℝ) ∨ ∃ j, unitSlotLegal N ζ d j q

/-- The largest paid integer on the common product range of positive
modulus factors at most N. The cut does not depend on the tag or weight. -/
def paidThrough (N : ℕ) (ζ : ℝ) (d : MediumAtom) : ℕ :=
  ((Icc 1 (N^3)).filter (paidTest N ζ d)).sup id

private theorem unitSlot_downward {N q r : ℕ} {ζ : ℝ} {d : MediumAtom} {j : Fin 3}
    (hU : 0 ≤ d.U) (hqr : q ≤ r) (h : unitSlotLegal N ζ d j r) :
    unitSlotLegal N ζ d j q := by
  have hn (i : Fin 3) : 0 ≤ endAt j i q := by
    unfold endAt
    split_ifs <;> positivity
  have hm (i : Fin 3) : endAt j i q ≤ endAt j i r := by
    unfold endAt
    split_ifs <;> first | exact_mod_cast hqr | rfl
  exact numeric_downward hU (hn 0) (hn 1) (hn 2) (hm 0) (hm 1) (hm 2) h

private theorem paidTest_downward {N q r : ℕ} {ζ : ℝ} {d : MediumAtom}
    (hU : 0 ≤ d.U) (hqr : q ≤ r) (h : paidTest N ζ d r) : paidTest N ζ d q := by
  rcases h with hn | ⟨j, hj⟩
  · exact Or.inl ((Nat.cast_le.mpr hqr).trans hn)
  · exact Or.inr ⟨j, unitSlot_downward hU hqr hj⟩

/-- The actual short exclusion and the three single-slot exclusions
are one exact integer lower cut on every positive product in range. -/
theorem physical_residual_iff {N q : ℕ} {ζ : ℝ} {d : MediumAtom}
    (hU : 0 ≤ d.U) (hq : 1 ≤ q) (hNq : q ≤ N^3) :
    ((N : ℝ)^(21/100:ℝ) < (q : ℝ) ∧ ∀ j, ¬unitSlotLegal N ζ d j q) ↔
      paidThrough N ζ d < q := by
  let B := (Icc 1 (N^3)).filter (paidTest N ζ d)
  have heq : paidTest N ζ d q ↔ q ≤ paidThrough N ζ d := by
    constructor
    · intro hp
      exact le_sup (s := B) (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hNq⟩, hp⟩)
    · intro h
      by_cases hb : B.Nonempty
      · obtain ⟨m, hm, he⟩ := exists_mem_eq_sup B hb id
        change q ≤ B.sup id at h
        have hqm : q ≤ m := h.trans_eq he
        exact paidTest_downward hU hqm (mem_filter.mp hm).2
      · have hempty := not_nonempty_iff_eq_empty.mp hb
        change q ≤ B.sup id at h
        rw [hempty, sup_empty] at h
        change q ≤ 0 at h
        exact (by omega : False).elim
  simpa only [paidTest, not_or, not_exists, not_le] using not_congr heq

/-- A common set of unit-modulus phases for each actual Medium owner.
The exact cut is separated between the three factors, and its Fourier
coefficient cost is logarithmic in the moving target. -/
theorem physical_residual_modes (N : ℕ) (hN : 2 ≤ N) (ζ : ℝ)
    (d : MediumAtom) (hU : 0 ≤ d.U) :
    ∃ c : ZMod (period 3 (N^3)) → ℂ,
      (∑ r, ‖c r‖) ≤ 2 + Real.log 8 + 9*Real.log N ∧
      ∃ g : ZMod (period 3 (N^3)) → Fin 3 → ℕ → ℂ,
        (∀ r i q, ‖g r i q‖ = 1) ∧
        ∀ a b e : ℕ, a ∈ Icc 1 N → b ∈ Icc 1 N → e ∈ Icc 1 N →
          (if (N : ℝ)^(21/100:ℝ) < (↑(a*b*e) : ℝ) ∧
            (∀ j, ¬unitSlotLegal N ζ d j (a*b*e)) then (1:ℂ) else 0) =
            ∑ r, c r * (g r 0 a * g r 1 b * g r 2 e) := by
  let T := Fintype.piFinset (fun _ : Fin 3 => Icc 1 N)
  let u (_ : Fin 3) (_ : ℕ) := N
  let v (_ : Fin 3) (q : ℕ) := q
  have hT (p : Fin 3 → ℕ) (hp : p ∈ T) : bounded u v (N^3) p := by
    have hp' := Fintype.mem_piFinset.mp hp
    refine ⟨fun i => mem_Icc.mp (hp' i), ?_⟩
    simp [u, pow_succ]
  have hpos (p : Fin 3 → ℕ) (hp : p ∈ T) : 0 < ∏ i, p i :=
    prod_pos fun i _ => ((hT p hp).1 i).1
  let good (p : Fin 3 → ℕ) := paidThrough N ζ d < ∏ i, p i
  have horder (p : Fin 3 → ℕ) (hp : p ∈ T) (q : Fin 3 → ℕ) (hq : q ∈ T)
      (hg : good p) (hb : ¬ good q) : score u v p < score u v q := by
    have hcmp : (∏ i, q i) < (∏ i, p i) := (not_lt.mp hb).trans_lt hg
    have hqR : 0 < ((∏ i, q i : ℕ) : ℝ) := by exact_mod_cast hpos q hq
    have hcmpR : ((∏ i, q i : ℕ) : ℝ) < ((∏ i, p i : ℕ) : ℝ) := by exact_mod_cast hcmp
    have hl := Real.log_lt_log hqR hcmpR
    rw [score_logs u v (hT p hp), score_logs u v (hT q hq)]
    change Real.log ((∏ _ : Fin 3, N : ℕ) : ℝ) - Real.log ((∏ i, p i : ℕ) : ℝ) <
      Real.log ((∏ _ : Fin 3, N : ℕ) : ℝ) - Real.log ((∏ i, q i : ℕ) : ℝ)
    exact sub_lt_sub_left hl _
  obtain ⟨c, hc, g, hg, hmode⟩ := P4AModulusSlotFourierCut.split_cut u v T hT good horder
  have hlog := P4AModulusSlotFourierCut.log_period 3 3 N (by omega)
  norm_num at hlog
  refine ⟨c, hc.trans hlog, g, hg, ?_⟩
  intro a b e ha hb he
  let p : Fin 3 → ℕ := ![a,b,e]
  have hp : p ∈ T := Fintype.mem_piFinset.mpr fun i => by
    fin_cases i
    · exact ha
    · exact hb
    · exact he
  have hbound : a*b*e ≤ N^3 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hb).2) (mem_Icc.mp he).2
    simpa only [pow_succ, pow_zero, one_mul] using h
  have hcut := physical_residual_iff (ζ := ζ) hU
    (Nat.mul_pos (Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1) (mem_Icc.mp he).1) hbound
  have hm := hmode p hp
  simp only [good, Fin.prod_univ_three, show p 0 = a from rfl, show p 1 = b from rfl,
    show p 2 = e from rfl] at hm
  by_cases h : paidThrough N ζ d < a*b*e
  · simpa only [if_pos (hcut.mpr h)] using (by simpa only [if_pos h] using hm :
      (1:ℂ) = ∑ r, c r * (g r 0 a * g r 1 b * g r 2 e))
  · simpa only [if_neg (fun hp => h (hcut.mp hp))] using (by simpa only [if_neg h] using hm :
      (0:ℂ) = ∑ r, c r * (g r 0 a * g r 1 b * g r 2 e))

/-- The exact physical cutoff can be removed from the coupled kernel
of each grouped tagged owner sum. Only the original history test
remains in that kernel. The original coefficient in each group is
multiplied by the phase of its own physical factor. -/
theorem grouped_residual_cut_modes (N : ℕ) (hN : 2 ≤ N) (ζ : ℝ)
    (d : MediumAtom) (hU : 0 ≤ d.U) :
    ∃ c : ZMod (period 3 (N^3)) → ℂ,
      (∑ r, ‖c r‖) ≤ 2 + Real.log 8 + 9*Real.log N ∧
      ∃ g : ZMod (period 3 (N^3)) → Fin 3 → ℕ → ℂ,
        (∀ r i q, ‖g r i q‖ = 1) ∧
        ∀ (S₁ S₂ S₃ : Finset ℕ) (γ₁ γ₂ γ₃ : ℕ → ℂ) (history : ℕ → Prop),
        (∀ q ∈ S₁, γ₁ q ≠ 0 → q ∈ Icc 1 N) →
        (∀ q ∈ S₂, γ₂ q ≠ 0 → q ∈ Icc 1 N) →
        (∀ q ∈ S₃, γ₃ q ≠ 0 → q ∈ Icc 1 N) →
        (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ e ∈ S₃, γ₁ a * γ₂ b * γ₃ e *
          (if history (a*b*e) ∧ (N : ℝ)^(21/100:ℝ) < (↑(a*b*e):ℝ) ∧
            (∀ j, ¬unitSlotLegal N ζ d j (a*b*e)) then d.discrepancy (a*b*e) else 0)) =
          ∑ r, c r * ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ e ∈ S₃,
            (γ₁ a * g r 0 a) * (γ₂ b * g r 1 b) * (γ₃ e * g r 2 e) *
              (if history (a*b*e) then d.discrepancy (a*b*e) else 0) := by
  obtain ⟨c, hc, g, hg, hm⟩ := physical_residual_modes N hN ζ d hU
  refine ⟨c, hc, g, hg, ?_⟩
  intro S₁ S₂ S₃ γ₁ γ₂ γ₃ history h₁ h₂ h₃
  let H (q : ℕ) := if history q then d.discrepancy q else 0
  let W r a b e :=
    c r * ((γ₁ a * g r 0 a) * (γ₂ b * g r 1 b) * (γ₃ e * g r 2 e) * H (a*b*e))
  calc
    _ = ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ e ∈ S₃, ∑ r, W r a b e := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => sum_congr rfl fun e he => ?_
      by_cases ha₀ : γ₁ a = 0
      · simp [W, ha₀]
      by_cases hb₀ : γ₂ b = 0
      · simp [W, hb₀]
      by_cases he₀ : γ₃ e = 0
      · simp [W, he₀]
      have h : (if history (a*b*e) ∧ (N : ℝ)^(21/100:ℝ) < (↑(a*b*e):ℝ) ∧
            (∀ j, ¬unitSlotLegal N ζ d j (a*b*e)) then d.discrepancy (a*b*e) else 0) =
          H (a*b*e) * (if (N : ℝ)^(21/100:ℝ) < (↑(a*b*e):ℝ) ∧
            (∀ j, ¬unitSlotLegal N ζ d j (a*b*e)) then (1:ℂ) else 0) := by
        by_cases ht : history (a*b*e) <;> simp [H, ht, mul_ite]
      rw [h, hm a b e (h₁ a ha ha₀) (h₂ b hb hb₀) (h₃ e he he₀), ← mul_assoc, mul_sum]
      exact sum_congr rfl (fun r _ => by dsimp [W]; ring)
    _ = ∑ r, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ e ∈ S₃, W r a b e := by
      simp_rw [sum_comm (s := S₃) (t := univ), sum_comm (s := S₂) (t := univ),
        sum_comm (s := S₁) (t := univ)]
    _ = _ := by simp only [W, H, mul_sum]

end
end ImbalancedChen.P3BActualTaggedPhysicalCut
