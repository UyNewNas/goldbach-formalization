import ActualExceptionalOldspaceApplicationCandidate
import ImbalancedChen.Part3ActualMaassPacketApplication

/-! S03 actual regular Maass family: reuse the accepted finite S04
comparison at W=1, then sum in ENNReal on the original labels. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Finset Complex
open scoped BigOperators ENNReal
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b ActualCuspDenominatorClasses20261110
open ActualContinuousPoincarePairing20261110
open OriginalContinuousPoincarePackets20261110
open NormalizedCuspCompactPoincare20261026b NormalizedCuspCompactFourierFubini20261026b
open NormalizedCuspCompactQuotientLp20261026b
open ExceptionalWeightExtension
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace
open private dephase from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e


open F041Drappeau20261203 (classicalMaassPacketEnergy)
set_option maxHeartbeats 800000 in
theorem actual_regular_packet_of_oldspace_partition
    (z : ℕ+) [NeZero z.val] {E : Type} {B : Type*} [Countable E] [Countable B]
    {ι τ : B → Type*} [∀ a, Fintype (ι a)] [∀ a, Fintype (τ a)]
    (idx : (Σ a, ι a) ≃ E)
    (lambda : E → ℝ) (ell : B → ℝ)
    (hEigen : ∀ a i, lambda (idx ⟨a,i⟩) = ell a)
    (U : E → Gamma0OrbitSpace z.val → ℂ)
    (hU : ∀ i, MemLp (U i) 2 (carrierPushforward z.val))
    (R : Bool → E → ℤ → ℂ)
    (hFourier : ∀ i (m : ℤ), m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z.val (NeZero.pos z.val) (originalFrame true) (U i) m y =
        orderRadial m (maassOrderAt (lambda i)) y * R true i m)
    (S : B → Submodule ℂ (QuotientL2 z.val))
    (e : ∀ a, OrthonormalBasis (ι a) ℂ (S a))
    (f : ∀ a, τ a → S a)
    (hf : ∀ a d, ‖f a d‖ = 1)
    (ξ : ∀ a, ι a → τ a → ℂ)
    (hExpand : ∀ a i, e a i = ∑ d, ξ a i d • f a d)
    (hE : ∀ a i, (e a i : QuotientL2 z.val) = (hU (idx ⟨a,i⟩)).toLp (U (idx ⟨a,i⟩)))
    (F : ∀ a, τ a → Gamma0OrbitSpace z.val → ℂ)
    (hF : ∀ a d, MemLp (F a d) 2 (carrierPushforward z.val))
    (hD : ∀ a d, (f a d : QuotientL2 z.val) = (hF a d).toLp (F a d))
    (RD : ∀ a, τ a → ℤ → ℂ)
    (hRF : ∀ a d (m : ℤ), m ≠ 0 → ∀ y : ℝ, 0 < y →
      frameFourier z.val (NeZero.pos z.val) (originalFrame true) (F a d) m y =
        orderRadial m (maassOrderAt (ell a)) y * RD a d m)
    (Xi : ℝ) (hXi : 0 ≤ Xi)
    (hCoeff : ∀ a i d, ‖ξ a i d‖ ≤ Xi)
    (hCardBasis : ∀ a, Fintype.card (ι a) ≤ z.val.divisors.card)
    (hCardDilations : ∀ a, Fintype.card (τ a) ≤ z.val.divisors.card)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (A : ℕ) (hA : 0 < A) (_hAN : A.Coprime z.val)
    (lam : ∀ a, τ a → ℂ)
    (hLam : ∀ a d, ‖lam a d‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
    (hABL : ∀ a d (n : ℕ), 0 < n → n.Coprime A →
      RD a d (s * (A : ℤ) * (n : ℤ)) =
        lam a d * phase ((s : ℝ) * ((A : ℝ)-1) * n / z.val) * RD a d (s * (n : ℤ)))
    (V : ℝ) (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) :
    classicalMaassPacketEnergy (fun i => Real.sqrt (lambda i - 1/4)) R z s V A J b ≤
      ENNReal.ofReal (((Xi ^ 2 * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
        (A : ℝ) ^ (7/32 : ℝ))) *
      classicalMaassPacketEnergy (fun i => Real.sqrt (lambda i - 1/4)) R z s V 1 J b := by
  classical
  let C : ℝ := (Xi ^ 2 * (z.val.divisors.card : ℝ)^3 * (A.divisors.card : ℝ)^2) *
    (A : ℝ) ^ (7/32 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let P (d : ℕ) (i : E) : ℝ := ‖∑ n ∈ J, b n * dephase s d z.val n *
    R true i (s * (d : ℤ) * (n : ℤ))‖ ^ 2
  have hP (d : ℕ) (i : E) : 0 ≤ P d i := sq_nonneg _
  let w (a : B) : ℝ≥0∞ := if |Real.sqrt (ell a - 1/4)| ≤ V then
    ENNReal.ofReal (1 / Real.cosh (Real.pi * Real.sqrt (ell a - 1/4))) else 0
  have hlocal (a : B) : (∑ i : ι a, P A (idx ⟨a,i⟩)) ≤
      C * ∑ i : ι a, P 1 (idx ⟨a,i⟩) := by
    let I : (Σ _ : Unit, ι a) ≃ ι a :=
      { toFun := fun p => p.2
        invFun := fun i => ⟨(),i⟩
        left_inv := by rintro ⟨⟨⟩,i⟩; rfl
        right_inv := fun _ => rfl }
    have hR (i : ι a) (m : ℤ) (hm : m ≠ 0) (y : ℝ) (hy : 0 < y) :
        frameFourier z.val (NeZero.pos z.val) (originalFrame true) (U (idx ⟨a,i⟩)) m y =
          orderRadial m (maassOrderAt (ell a)) y * R true (idx ⟨a,i⟩) m := by
      rw [← hEigen a i]
      exact hFourier _ _ hm _ hy
    have hb := actual_exceptional_packet_of_oldspace_partition z.val I
      (fun _ => ell a) (fun _ => ell a) (fun _ _ => rfl)
      (fun i => U (idx ⟨a,i⟩)) (fun i => hU (idx ⟨a,i⟩))
      (fun one i => R one (idx ⟨a,i⟩)) hR
      (fun _ => S a) (fun _ => e a) (fun _ => f a)
      (fun _ => hf a) (fun _ => ξ a) (fun _ => hExpand a)
      (fun _ => hE a) (fun _ => F a) (fun _ => hF a) (fun _ => hD a)
      (fun _ => RD a) (fun _ => hRF a) Xi hXi (fun _ => hCoeff a)
      (fun _ => hCardBasis a) (fun _ => hCardDilations a)
      s hs A hA _hAN (fun _ => lam a) (fun _ => hLam a) (fun _ => hABL a)
      1 (by norm_num) J b hJ
    simpa only [Real.one_rpow,one_mul,P,C,Nat.cast_one,mul_one] using hb
  have hfinite (a : B) :
      (∑ i : ι a, ENNReal.ofReal (P A (idx ⟨a,i⟩))) ≤
        ENNReal.ofReal C * ∑ i : ι a, ENNReal.ofReal (P 1 (idx ⟨a,i⟩)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hP A (idx ⟨a,i⟩)),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hP 1 (idx ⟨a,i⟩)),
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hlocal a)
  have hsum (d : ℕ) :
      classicalMaassPacketEnergy (fun i => Real.sqrt (lambda i - 1/4)) R z s V d J b =
        ∑' a : B, w a * ∑ i : ι a, ENNReal.ofReal (P d (idx ⟨a,i⟩)) := by
    let Q (i : E) : ℝ≥0∞ := if |Real.sqrt (lambda i - 1/4)| ≤ V then
      ENNReal.ofReal (1 / Real.cosh (Real.pi * Real.sqrt (lambda i - 1/4))) *
        ‖∑ n ∈ J, b n * dephase s d z.val n * R true i (s * (d : ℤ) * (n : ℤ))‖ₑ ^ (2 : ℕ)
      else 0
    change (∑' i : E, Q i) = _
    rw [← idx.tsum_eq Q]
    have hSigma : (∑' p : Σ a, ι a, Q (idx p)) =
        ∑' a : B, ∑' i : ι a, Q (idx ⟨a,i⟩) :=
      ENNReal.tsum_sigma (fun a i => Q (idx ⟨a,i⟩))
    rw [hSigma]
    apply tsum_congr
    intro a
    rw [tsum_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [Q,w,P]
    rw [hEigen a i]
    by_cases h : |Real.sqrt (ell a - 1/4)| ≤ V
    · rw [if_pos h,if_pos h]
      congr 1
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · rw [if_neg h,if_neg h,zero_mul]
  rw [hsum A,hsum 1,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro a
  calc
    _ ≤ w a * (ENNReal.ofReal C * ∑ i : ι a, ENNReal.ofReal (P 1 (idx ⟨a,i⟩))) :=
      by gcongr; exact hfinite a
    _ = _ := by simp only [C]; ac_rfl

end
end ImbalancedChen.Part3.M001
#print axioms ImbalancedChen.Part3.M001.actual_regular_packet_of_oldspace_partition
