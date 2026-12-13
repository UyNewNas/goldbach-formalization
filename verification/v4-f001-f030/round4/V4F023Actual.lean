import ImbalancedChen.P4AUpperTaggedBetaAttachment

/-! V4 F023: actual tagged finite carrier and actual small Rosser attachment.
The fixed retainOdd and tag are still inputs; this is not identification
with the original fourth archive or the final full87 policy. -/
namespace ImbalancedChen.V4F023
open scoped Classical BigOperators
open P4AUpperTaggedParityCompiler

noncomputable def cutoff (N : ℕ) : ℝ := (N : ℝ) ^ (19 / 96 : ℝ)

noncomputable def rho (retainOdd : List ℕ → Bool) (tag : ℕ → List Bool)
    (N cap : ℕ) (w tau L : ℝ) : ℕ → ℝ :=
  P4AUpperTaggedBetaAttachment.rho retainOdd tag N cap w (cutoff N) tau L

noncomputable def support (N cap : ℕ) (w : ℝ) : Finset ℕ :=
  P4AUpperTaggedBetaAttachment.support N cap w (cutoff N)

/-- One actual coefficient serves all integers, with the literal manuscript
cutoff. The raw tree is used only before outer/inner rounding. -/
theorem physical_properties (retainOdd : List ℕ → Bool) (tag : ℕ → List Bool)
    (N cap : ℕ) (w tau L : ℝ)
    (hL : 1 < L) (hwL : w ≤ L) (hwz : w ≤ cutoff N)
    (hzcap : cutoff N ≤ (cap : ℝ)) :
    (∀ n : ℤ, actualSmallRoughIndicator N (cutoff N) n ≤
      physicalDivisorSum (support N cap w) (rho retainOdd tag N cap w tau L) n.natAbs) ∧
    (∀ n : ℤ, 0 ≤ physicalDivisorSum (support N cap w)
      (rho retainOdd tag N cap w tau L) n.natAbs) ∧
    (∀ q, |rho retainOdd tag N cap w tau L q| ≤ 1) ∧
    (∀ q ∈ support N cap w, Squarefree q ∧ q.Coprime N) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact P4AUpperTaggedBetaAttachment.rho_majorant retainOdd tag N cap w
      (cutoff N) tau L hL hwL hwz hzcap n
  · intro n
    exact P4AUpperTaggedBetaAttachment.rho_divisorSum_nonneg retainOdd tag N cap w
      (cutoff N) tau L hL hwL hwz hzcap n
  · intro q
    exact P4AUpperTaggedBetaAttachment.rho_abs_le_one retainOdd tag N cap w
      (cutoff N) tau L q
  · intro q hq
    exact ⟨P4AUpperTaggedBetaAttachment.support_squarefree N cap w (cutoff N) hq,
      P4AUpperTaggedBetaAttachment.support_coprime_target N cap w (cutoff N) hq⟩

/-- An actual modulus belongs to its own nonempty fine tagged lift, and
every member preserves the frozen tag and number of prime slots. -/
theorem actual_lift (tag : ℕ → List Bool) (N cap : ℕ) (w tau : ℝ)
    {d : ℕ} (hd : d ∈ «universe» N cap w (cutoff N)) :
    d ∈ cell tag N cap w (cutoff N) tau d ∧
      ∀ e ∈ cell tag N cap w (cutoff N) tau d,
        tag e = tag d ∧ e.primeFactorsList.length = d.primeFactorsList.length := by
  refine ⟨self_mem_cell tag N cap w (cutoff N) tau hd, ?_⟩
  intro e he
  exact ⟨cell_frozen_tag tag N cap w (cutoff N) tau he,
    cell_rank_preserved tag N cap w (cutoff N) tau he⟩

/-- The coefficient at the unique small/rough physical product uses the
sign of the rounded rough coefficient, not the final attached sign. -/
theorem actual_product (retainOdd : List ℕ → Bool) (tag : ℕ → List Bool)
    (N cap : ℕ) (w tau L : ℝ) {a d : ℕ}
    (ha : a ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w (cutoff N)) :
    rho retainOdd tag N cap w tau L (a * d) =
      coefficient retainOdd tag N cap w (cutoff N) tau d *
      (if 0 ≤ coefficient retainOdd tag N cap w (cutoff N) tau d
       then actualSmallRosserPlus N cap w L a
       else actualSmallRosserMinus N cap w L a) :=
  P4AUpperTaggedBetaAttachment.rho_at_product retainOdd tag N cap w
    (cutoff N) tau L ha hd

theorem actual_product_unique (N cap : ℕ) (w : ℝ) {a d a' d' : ℕ}
    (ha : a ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ «universe» N cap w (cutoff N))
    (ha' : a' ∈ actualSmallRosserSupport N cap w)
    (hd' : d' ∈ «universe» N cap w (cutoff N))
    (h : a * d = a' * d') : a = a' ∧ d = d' :=
  P4AUpperTaggedBetaAttachment.product_unique N cap w (cutoff N) ha hd ha' hd' h

end ImbalancedChen.V4F023
