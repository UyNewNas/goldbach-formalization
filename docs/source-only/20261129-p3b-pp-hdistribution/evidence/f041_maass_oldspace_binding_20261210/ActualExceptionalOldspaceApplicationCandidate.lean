import ActualMaassCommonProbeCandidate
import ImbalancedChen.Part3ActualHolomorphicPacketAssembly
import ImbalancedChen.Part3ActualExceptionalPacketApplication
import Batteries.Tactic.OpenPrivate

/-! S04 single-level actual exceptional family comparison. The original
classical newform-block decomposition and raw ABL data remain explicit.
The same quotient representatives and R are indexed by the existing family,
not replaced by independently chosen coefficients. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Finset Complex
open scoped BigOperators
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b ActualCuspDenominatorClasses20261110
open ActualContinuousPoincarePairing20261110
open OriginalContinuousPoincarePackets20261110
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspCompactQuotientLp20261026b
open ExceptionalWeightExtension
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
open private dephase from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
open private oldspace_divisor_loss from ImbalancedChen.Part3ActualHolomorphicPacketAssembly
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

/-- Literal S04 local hABL inequality, for the original family E supplied
with its classical single-newform oldspace partition. Uniform Xi is fixed
before the level by the original ABL bound. -/
set_option maxHeartbeats 800000 in
theorem actual_exceptional_packet_of_oldspace_partition
    (N : ℕ) [NeZero N] {E B : Type*} [Fintype E] [Fintype B]
    {ι τ : B → Type*} [∀ a, Fintype (ι a)] [∀ a, Fintype (τ a)]
    (idx : (Σ a, ι a) ≃ E)
    (lambda : E → ℝ) (ell : B → ℝ)
    (hEigen : ∀ a i, lambda (idx ⟨a,i⟩) = ell a)
    (U : E → Gamma0OrbitSpace N → ℂ)
    (hU : ∀ i, MemLp (U i) 2 (carrierPushforward N))
    (R : Bool → E → ℤ → ℂ)
    (hFourier : ∀ i (m : ℤ), m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier N (NeZero.pos N) (originalFrame true) (U i) m y =
        orderRadial m (maassOrderAt (lambda i)) y * R true i m)
    (S : B → Submodule ℂ (QuotientL2 N))
    (e : ∀ a, OrthonormalBasis (ι a) ℂ (S a))
    (f : ∀ a, τ a → S a)
    (hf : ∀ a d, ‖f a d‖ = 1)
    (ξ : ∀ a, ι a → τ a → ℂ)
    (hExpand : ∀ a i, e a i = ∑ d, ξ a i d • f a d)
    (hE : ∀ a i, (e a i : QuotientL2 N) = (hU (idx ⟨a,i⟩)).toLp (U (idx ⟨a,i⟩)))
    (F : ∀ a, τ a → Gamma0OrbitSpace N → ℂ)
    (hF : ∀ a d, MemLp (F a d) 2 (carrierPushforward N))
    (hD : ∀ a d, (f a d : QuotientL2 N) = (hF a d).toLp (F a d))
    (RD : ∀ a, τ a → ℤ → ℂ)
    (hRF : ∀ a d (m : ℤ), m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier N (NeZero.pos N) (originalFrame true) (F a d) m y =
        orderRadial m (maassOrderAt (ell a)) y * RD a d m)
    (Xi : ℝ) (hXi : 0 ≤ Xi)
    (hCoeff : ∀ a i d, ‖ξ a i d‖ ≤ Xi)
    (hCardBasis : ∀ a, Fintype.card (ι a) ≤ N.divisors.card)
    (hCardDilations : ∀ a, Fintype.card (τ a) ≤ N.divisors.card)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (A : ℕ) (hA : 0 < A) (_hAN : A.Coprime N)
    (lam : ∀ a, τ a → ℂ)
    (hLam : ∀ a d, ‖lam a d‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
    (hABL : ∀ a d (n : ℕ), 0 < n → n.Coprime A →
      RD a d (s * (A : ℤ) * (n : ℤ)) =
        lam a d * phase ((s : ℝ) * ((A : ℝ)-1) * n / N) * RD a d (s * (n : ℤ)))
    (W : ℝ) (hW : 0 ≤ W) (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) :
    (∑ i : E, W ^ tau (lambda i) *
      ‖∑ n ∈ J, b n * dephase s A N n * R true i (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      ((Xi ^ 2 * (N.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7/32 : ℝ)) *
      (∑ i : E, W ^ tau (lambda i) *
        ‖∑ n ∈ J, b n * dephase s 1 N n * R true i (s * (n : ℤ))‖ ^ 2) := by
  classical
  have hs0 : s ≠ 0 := by rcases hs with h|h <;> rw [h] <;> decide
  let C : ℝ := (Xi ^ 2 * (N.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
    (A : ℝ) ^ (7/32 : ℝ)
  let P (d : ℕ) (i : E) := ‖∑ n ∈ J, b n * dephase s d N n *
    R true i (s * (d : ℤ) * (n : ℤ))‖ ^ 2
  have hphase (n : ℕ) :
      dephase s A N n * phase ((s : ℝ) * ((A : ℝ)-1) * n / N) = dephase s 1 N n := by
    unfold dephase
    rw [← P3Period64NativeReconstructionSourceOnly.e_add]
    congr 1
    push_cast
    ring
  have hlocal (a : B) :
      (∑ i, P A (idx ⟨a,i⟩)) ≤ C * ∑ i, P 1 (idx ⟨a,i⟩) := by
    obtain ⟨ψ,hψ,hc,hp,hProbe⟩ := actual_maass_common_probe_exists (ell a)
    have hR (i : ι a) (m : ℤ) (hm : m ≠ 0) (y : ℝ) (hy : 0 < y) :
        frameFourier N (NeZero.pos N) (originalFrame true) (U (idx ⟨a,i⟩)) m y =
          orderRadial m (maassOrderAt (ell a)) y * R true (idx ⟨a,i⟩) m := by
      rw [← hEigen a i]
      exact hFourier _ _ hm _ hy
    have hRel (d : τ a) (n : ℕ) (hn : n ∈ J) :
        dephase s A N n * RD a d (s * (A : ℤ) * (n : ℤ)) =
          lam a d * (dephase s 1 N n * RD a d (s * (n : ℤ))) := by
      rw [hABL a d n (hJ n hn).1 (hJ n hn).2]
      calc
        _ = lam a d * ((dephase s A N n *
            phase ((s : ℝ) * ((A : ℝ)-1) * n / N)) * RD a d (s * (n : ℤ))) := by ring
        _ = _ := by rw [hphase]
    have hb := actual_maass_oldspace_block_packet N (S a) (e a) (f a)
      (hf a) (ξ a) (hExpand a) (fun i => U (idx ⟨a,i⟩)) (F a)
      (fun i => hU (idx ⟨a,i⟩)) (hF a) (hE a) (hD a) (maassOrderAt (ell a))
      (fun i => R true (idx ⟨a,i⟩)) (RD a) hR (hRF a) ψ hψ hc hp hProbe
      s A hs0 hA J b (fun n hn => (hJ n hn).1) (lam a)
      ((A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ)) (hLam a) hRel
    have hpow : ((A : ℝ) ^ (7/64 : ℝ)) ^ 2 = (A : ℝ) ^ (7/32 : ℝ) := by
      rw [pow_two, ← Real.rpow_add (by exact_mod_cast hA)]
      norm_num
    have hscale : (Fintype.card (τ a) : ℝ) * (∑ i, ∑ d, ‖ξ a i d‖ ^ 2) *
        ((A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ)) ^ 2 ≤ C := by
      rw [mul_pow,hpow]
      calc
        _ = ((Fintype.card (τ a) : ℝ) * (∑ i, ∑ d, ‖ξ a i d‖ ^ 2) *
            (A.divisors.card : ℝ)^2) * (A : ℝ) ^ (7/32 : ℝ) := by ring
        _ ≤ C := mul_le_mul_of_nonneg_right
          (oldspace_divisor_loss Xi hXi N A (ξ a) (hCoeff a) (hCardBasis a) (hCardDilations a))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hb' : (∑ i, P A (idx ⟨a,i⟩)) ≤
        (Fintype.card (τ a) : ℝ) * (∑ i, ∑ d, ‖ξ a i d‖ ^ 2) *
          ((A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ)) ^ 2 *
          ∑ i, P 1 (idx ⟨a,i⟩) := by
      simpa only [P,Nat.cast_one,mul_one] using hb
    exact hb'.trans (mul_le_mul_of_nonneg_right hscale
      (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  have hsum (d : ℕ) :
      (∑ i : E, W ^ tau (lambda i) * P d i) =
        ∑ a : B, W ^ tau (ell a) * ∑ i : ι a, P d (idx ⟨a,i⟩) := by
    calc
      _ = ∑ p : Σ a, ι a, W ^ tau (lambda (idx p)) * P d (idx p) := by
        symm
        exact Equiv.sum_comp idx (fun i => W ^ tau (lambda i) * P d i)
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hEigen a i]
  have htotal : (∑ i : E, W ^ tau (lambda i) * P A i) ≤
      C * ∑ i : E, W ^ tau (lambda i) * P 1 i := by
    rw [hsum A,hsum 1,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    calc
      _ ≤ W ^ tau (ell a) * (C * ∑ i : ι a, P 1 (idx ⟨a,i⟩)) :=
        mul_le_mul_of_nonneg_left (hlocal a) (Real.rpow_nonneg hW _)
      _ = _ := by ring
  simpa only [P,C,Nat.cast_one,mul_one] using htotal

end
end ImbalancedChen.Part3.M001

#print axioms ImbalancedChen.Part3.M001.actual_exceptional_packet_of_oldspace_partition
