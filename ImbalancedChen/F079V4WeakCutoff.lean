import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

/-! V4 F079.weak / F082.2.rev1 / F082.2.rev3.
Exact local geometry and finite thin-band identity. The analytic O(eta)
bound for the real marked count is separate; not asserted here. -/
namespace ImbalancedChen.F079V4WeakCutoff
open scoped BigOperators Classical
noncomputable section

theorem strict_trim {L c b eta : ℝ} (_hL : 0 < L)
    (hc : L/6 ≤ c) (hb : c ≤ b) (he : 0 < eta)
    (hehi : eta < L/42) :
    0 < c-eta ∧ c-eta < b ∧ L/(c-eta) < 7 := by
  have hpos : 0 < c-eta := by linarith
  refine ⟨hpos, by linarith, (div_lt_iff₀ hpos).2 ?_⟩
  linarith

theorem moving_pair_cutoff {L u v b : ℝ} (hL : 0 < L)
    (hu : 0 < u) (_huv : u < v) (hgate : v+2*u < 1)
    (hb : L*u ≤ b) :
    let L' := L*(1-u-v)
    let s' := (1-u-v)/u
    0 < L' ∧ 1 < s' ∧ L'/s' = L*u ∧ L'/s' ≤ min b (L*u) := by
  dsimp only
  have hr : 0 < 1-u-v := by linarith
  have hcut : L*(1-u-v)/((1-u-v)/u) = L*u := by
    field_simp [hu.ne', hr.ne']
  refine ⟨mul_pos hL hr, (lt_div_iff₀ hu).2 (by linarith), hcut, ?_⟩
  rw [hcut]
  exact le_min hb le_rfl

theorem fixed_child_cutoff {L t s0 b : ℝ} (hL : 0 < L)
    (ht : t < 1) (hs : 0 < s0) (hb : L/s0 ≤ b) :
    let L' := L*(1-t)
    let s' := s0*(1-t)
    0 < L' ∧ 0 < s' ∧ L'/s' = L/s0 ∧ L'/s' ≤ b := by
  dsimp only
  have hr : 0 < 1-t := by linarith
  have he : L*(1-t)/(s0*(1-t)) = L/s0 := by
    field_simp [hr.ne',hs.ne']
  exact ⟨mul_pos hL hr, mul_pos hs hr, he, he ▸ hb⟩

def sifted (M n : ℕ) (z : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → ¬ p ∣ M → z ≤ (p : ℝ)

theorem sifted_mono {M n : ℕ} {a b : ℝ} (hab : a ≤ b)
    (h : sifted M n b) : sifted M n a := by
  intro p hp hd hm
  exact hab.trans (h p hp hd hm)

theorem band_iff (M n : ℕ) (a b : ℝ) :
    (sifted M n a ∧ ¬ sifted M n b) ↔
      sifted M n a ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ p ∣ M ∧
        a ≤ (p : ℝ) ∧ (p : ℝ) < b := by
  classical
  constructor
  · rintro ⟨ha,hb⟩
    have hex : ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ ¬ p ∣ M ∧ (p : ℝ) < b := by
      by_contra h
      apply hb
      intro p hp hd hm
      exact le_of_not_gt (fun hlt => h ⟨p,hp,hd,hm,hlt⟩)
    obtain ⟨p,hp,hd,hm,hlt⟩ := hex
    exact ⟨ha,p,hp,hd,hm,ha p hp hd hm,hlt⟩
  · rintro ⟨ha,p,hp,hd,hm,_,hlt⟩
    exact ⟨ha,fun hb => (not_lt_of_ge (hb p hp hd hm)) hlt⟩

/-- Retains label multiplicity via the finite index set, not via a set
of distinct quotient values. Exact payment before the analytic bound. -/
theorem weighted_cutoff_split {I : Type} (labels : Finset I) (n M : I → ℕ)
    (w a b : I → ℝ) (hab : ∀ i ∈ labels, a i ≤ b i) :
    (∑ i ∈ labels, if sifted (M i) (n i) (a i) then w i else 0) =
    (∑ i ∈ labels, if sifted (M i) (n i) (b i) then w i else 0) +
    (∑ i ∈ labels, if sifted (M i) (n i) (a i) ∧
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ n i ∧ ¬ p ∣ M i ∧
        a i ≤ (p : ℝ) ∧ (p : ℝ) < b i then w i else 0) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hb : sifted (M i) (n i) (b i)
  · have ha := sifted_mono (hab i hi) hb
    have hn : ¬ (sifted (M i) (n i) (a i) ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ n i ∧ ¬ p ∣ M i ∧ a i ≤ (p : ℝ) ∧ (p : ℝ) < b i) :=
      fun h => ((band_iff (M i) (n i) (a i) (b i)).mpr h).2 hb
    rw [if_pos ha, if_pos hb, if_neg hn, add_zero]
  · by_cases ha : sifted (M i) (n i) (a i)
    · have hp := (band_iff (M i) (n i) (a i) (b i)).mp ⟨ha,hb⟩
      rw [if_pos ha, if_neg hb, if_pos ⟨ha,hp.2⟩, zero_add]
    · rw [if_neg ha, if_neg hb, if_neg (fun h => ha h.1), zero_add]

#print axioms strict_trim
#print axioms moving_pair_cutoff
#print axioms fixed_child_cutoff
#print axioms weighted_cutoff_split
end
end ImbalancedChen.F079V4WeakCutoff
