import Mathlib.Tactic
import ImbalancedChen.P2SeedFeedbackOriginalNumerical

/-! F078.seed.weak: local weak comparison geometry and causal scalar
assembly. The actual ordinary and switched count licenses are explicit
unproved inputs to the assembly theorem, not fields installed as axioms. -/
namespace ImbalancedChen.F078V4WeakSeed
open ImbalancedChen.P2SeedFeedbackOriginalNumerical
open ImbalancedChen.P2EnhancedSeedActualFeedbackAssembly

def S : ℝ := 11/5

/-- At equality the previous weak seed, not a strict ordinary lemma,
must be used on the upper child. -/
theorem nested_comparison {L b u v : ℝ}
    (hL : 0 < L) (_hu : 0 ≤ u) (hu1 : u < 1)
    (hv : 1 ≤ v) (hvS : v ≤ S)
    (hq : L*(1-u)/(v+1) ≤ b) :
    let q := L*(1-u)/(v+1)
    let R := L*(1-u)*v/(v+1)
    0 < R ∧ R/S ≤ q ∧ R/S ≤ b ∧
      q+R = L*(1-u) ∧ 2*q ≤ L*(1-u) := by
  dsimp only
  have hr : 0 < L*(1-u) := mul_pos hL (by linarith)
  have hd : 0 < v+1 := by linarith
  have hS : 0 < S := by norm_num [S]
  have hqp : 0 < L*(1-u)/(v+1) := div_pos hr hd
  have he : L*(1-u)*v/(v+1) = (L*(1-u)/(v+1))*v := by
    ring
  have hcomp : L*(1-u)*v/(v+1)/S ≤ L*(1-u)/(v+1) := by
    rw [he]
    exact (div_le_iff₀ hS).2 (mul_le_mul_of_nonneg_left hvS hqp.le)
  have hsum : L*(1-u)/(v+1)+L*(1-u)*v/(v+1) = L*(1-u) := by
    field_simp [hd.ne']
    ring
  refine ⟨div_pos (mul_pos hr (by linarith)) hd, hcomp, hcomp.trans hq,
    hsum, ?_⟩
  have hqbound : L*(1-u)/(v+1) ≤ L*(1-u)*v/(v+1) := by
    rw [he]
    nlinarith [mul_nonneg hqp.le (show 0 ≤ v-1 by linarith)]
  linarith

theorem fixed_pair_support (u v : ℝ) :
    (227/50 : ℝ)*(1-u-v) ≤ S ↔ 117/227 ≤ u+v := by
  unfold S
  constructor <;> intro h <;> linarith

theorem moving_pair_support {u v : ℝ} (hu : 0 < u) :
    (1-u-v)/u ≤ S ↔ 1-16*u/5 ≤ v := by
  rw [div_le_iff₀ hu]
  unfold S
  constructor <;> intro h <;> linarith

theorem singleton_support (u : ℝ) :
    (227/50 : ℝ)*(1-u) ≤ 1+S ↔ 67/227 ≤ u := by
  unfold S
  constructor <;> intro h <;> linarith

/-- An abstract proof-composition interface only: Weak is the actual
uniform absolute-error upper-count proposition when instantiated later.
The zero-defect W2 base and the causal J->h_J->W2 inference are separate. -/
theorem four_rounds_from_licenses (Weak : ℝ → Prop)
    (weaken : ∀ {a b : ℝ}, a ≤ b → Weak b → Weak a)
    (ordinaryBase : Weak P2SeedOmegaLiteralFunctional.actualJ2omega)
    (causal : ∀ J : ℝ, 0 ≤ J → Weak J →
      Weak (P2SeedOmegaLiteralFunctional.actualJ2omega + actualFeedback J)) :
    Weak (2327/100000) := by
  have h0 : Weak (manuscriptSeedRound 0) := by
    apply weaken _ ordinaryBase
    have h := P2SeedOmegaOriginalNumerical.actualJ2omega_gt_one_fiftieth
    simpa [manuscriptSeedRound] using h.le
  have next (j : Fin 4) (hj : Weak (manuscriptSeedRound j.castSucc)) :
      Weak (manuscriptSeedRound j.succ) := by
    exact weaken (manuscriptSeedRound_paid j).le
      (causal _ (manuscriptSeedRound_step j).1.le hj)
  have h1 := next 0 h0
  have h2 := next 1 h1
  have h3 := next 2 h2
  have h4 := next 3 h3
  exact weaken manuscriptSeedRound_four_gt.le h4

#print axioms nested_comparison
#print axioms fixed_pair_support
#print axioms moving_pair_support
#print axioms singleton_support
#print axioms four_rounds_from_licenses
end ImbalancedChen.F078V4WeakSeed
