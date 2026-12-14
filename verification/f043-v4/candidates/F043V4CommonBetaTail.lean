import ImbalancedChen.F043V4RectangleTail
import ImbalancedChen.P5NativeFullQHBAtlasTailPayment

/-!
F043.11.rev1. SOURCE CANDIDATE.
Uniform derivative and tail cutoff for the actual common-beta source.
The historical native cutoff formula is reused only as numerical
exponent accounting; its old all-prime coefficient is NOT imported
as an analytic licence for jointPresievedSigma.
-/
namespace ImbalancedChen.P5Z.F043V4CommonBetaTail
noncomputable section
open Classical MeasureTheory
open scoped BigOperators
open ImbalancedChen
open ActualCompleteModulusFourierTail CompleteProductTailDivisorBudgets
open ActualHBPostModulusLogCutoff ActualAllRankOccurrenceFourierBridge
open AllRankMixedOperatorBudget
open AdmissibleAllRankIntegerGeometricFamily
open OrderedFactorTupleRectangleReindex
open HBRightClosedDyadicRoles (Block)
open P4BUpperPairOrderedRowGeometry (blockScales blockScales_pos)
open ActualRoughHeathBrownWords (Role)
open F043V4RectangleTail
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open NativeFullQHBAtlasTailPayment (paymentExponent_mono)

def commonCutoff (K : ℕ) (X : ℝ) (accuracy E : ℕ) : ℝ :=
  selectedCutoff X (accuracy+7*K) E (paymentExponent (6*K) 0)

/-- The derivative and exact-product payment constants are fixed
before N, the physical mask, precision, skeleton and accuracy.
The source coefficient is the literal jointPresievedSigma. -/
theorem exists_commonBeta_rectangle_tail {K : ℕ} (F : Family K) :
    ∃ CD CC : ℝ, ∃ E : ℕ, 0≤CD ∧ 0<CC ∧
      ∀ (n N : ℕ) (eta : ℚ) (nu0 epsilon : ℝ) (mask : ℕ×ℕ → Prop)
        (k : Fin (K+1)) (t : ℕ) (own : Fin t → Fin k.val)
        (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
        (S : Finset (Fin t → ℕ)) (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role)
        (X : ℝ) (accuracy : ℕ),
        1<N → 0<eta → 0<nu0 → 0<epsilon → epsilon<epsilonBudget n eta nu0 →
        t≤6*K → (∀ j,0<R j) → S⊆rectangle bs →
        1≤X → (N:ℝ)≤X → (∀ y∈S,(completeProduct y:ℝ)≤6*X) →
        let w := (N:ℝ)^(nu0*epsilon^2)
        let B := (N:ℝ)^(nu0*epsilon)
        ‖rectTail F N k own R trim bs S Z ys rs
          (jointSupport n N eta w mask) (jointRho n N eta w B mask)
          (commonCutoff K X accuracy E)‖ ≤
          (6*K:ℕ)*CD*(massConstant 0+CC)*X/logScale X^(accuracy+7*K+3) := by
  obtain ⟨CD,E,hCD,Hder⟩ := exists_actual_mixedD_budget F
  obtain ⟨CC,hCC,Hexact⟩ := exists_uniform_exact_product_payment K (153/256) (by norm_num)
  refine ⟨CD,CC,E,hCD,hCC,?_⟩
  intro n N eta nu0 epsilon mask k t own R trim bs S Z ys rs X accuracy
    hN heta hnu he heb ht hR hS hX hNX hp
  dsimp only
  let w := (N:ℝ)^(nu0*epsilon^2)
  let B := (N:ℝ)^(nu0*epsilon)
  let Q := activeQ n N eta w B mask
  let rho := jointRho n N eta w B mask
  let D := ⌊(N:ℝ)^(153/256:ℝ)⌋₊
  obtain ⟨hD,hDθ,hDN,hQ,hsq,hρ⟩ := active_joint_profile hN heta hnu he heb mask
  have hNp : 0<N := by omega
  have hNr : (0:ℝ)<N := by exact_mod_cast hNp
  have hDX : (D:ℝ)≤6*X := by linarith
  have hraw := Hder N k t own (blockScales bs) R trim
    hNr (blockScales_pos bs) hR ht
  have hlog : Real.log ((N:ℝ)+2)≤logScale X := by
    unfold logScale
    have hh := Real.log_le_log (show (0:ℝ)<(N:ℝ)+2 by positivity)
      (show (N:ℝ)+2≤7*X by linarith)
    linarith
  have hd := hraw.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog E) hCD)
  let extra := paymentExponent (6*K) 0-paymentExponent t 0
  have hpay := paymentExponent_mono ht 0
  have heq : selectedCutoff X (accuracy+7*K+extra) E (paymentExponent t 0) =
      commonCutoff K X accuracy E := by
    unfold selectedCutoff commonCutoff
    congr 1
    dsimp [extra]
    omega
  have ht' := rectangle_tail_paid F N k own R trim bs S hS Z ys rs Q rho D 0 1 CD X
    (by norm_num) hCD hX hNp hNX hD hDX hQ hsq
    (fun q hq => by simpa only [pow_zero,mul_one] using hρ q hq) hp
    (accuracy+7*K+extra) E hd
  rw [heq] at ht'
  have hactive : rectTail F N k own R trim bs S Z ys rs
      (jointSupport n N eta w mask) rho (commonCutoff K X accuracy E) =
      rectTail F N k own R trim bs S Z ys rs Q rho (commonCutoff K X accuracy E) := by
    unfold rectTail
    rw [joint_discrepancy_activeQ S n N eta w B mask,
      joint_discrepancy_activeQ S n N eta w B mask]
  rw [hactive]
  have hex := (Hexact t N D ht hNp hDθ).trans
    (mul_le_mul_of_nonneg_left hNX hCC.le)
  have hmass : massConstant 0*X+(D:ℝ)*tau N^t ≤ (massConstant 0+CC)*X := by
    linarith
  have hdim : (t:ℝ)≤((6*K:ℕ):ℝ) := by exact_mod_cast ht
  have hmass0 : 0≤massConstant 0*X+(D:ℝ)*tau N^t := by
    unfold massConstant
    positivity
  have hL := logScale_one_le hX
  have hden : logScale X^(accuracy+7*K+3)≤logScale X^(accuracy+7*K+extra+3) :=
    pow_le_pow_right₀ hL (by omega)
  apply ht'.trans
  simp only [mul_one]
  calc
    _ ≤ (((6*K:ℕ):ℝ)*CD*((massConstant 0+CC)*X))/
        logScale X^(accuracy+7*K+extra+3) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hdim hCD) hmass hmass0 (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact div_le_div_of_nonneg_left (by unfold massConstant; positivity) (by positivity) hden

#print axioms exists_commonBeta_rectangle_tail
end
end ImbalancedChen.P5Z.F043V4CommonBetaTail
