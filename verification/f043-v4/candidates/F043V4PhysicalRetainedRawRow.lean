import ImbalancedChen.P5OriginalGatedSlotsRetainedSupport
import ImbalancedChen.P5OriginalJointPresievedCompiler

/-!
F043.6.roles / F043.word.rev1. Source candidate only.
Reconstruct the retained-squarefree raw row from the actual physical
common-beta coefficient. Keep the original upper gate, residual rank
and original factorial normalization. This is not a byte recovery of
P5ActualAll16UnrestrictedResidualConvolution; no equality on repeated
rough products or owner-word partition is claimed.
-/
namespace ImbalancedChen.P5Z.F043V4RetainedRawRow
noncomputable section
open Classical
open ImbalancedChen
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryPresievedSigma
open OriginalOrdinaryResidualArithmeticFactor OriginalPresievedRoughPrimeSlots
open OriginalPresievedRoughSlotCoefficient OriginalGatedSlotsRetainedSupport
open U1011OriginalSixteenArithmeticProducts

def rankBeta (N cap k : ℕ) (w B : ℝ) (e : ℕ) : ℝ :=
  if Even k then actualSmallRosserPlus N cap w B e
  else actualSmallRosserMinus N cap w B e

def retainedGate (L : ℝ) (d : ℕ) : Prop :=
  (d : ℝ) < L ∧
    MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser.UpperAdmissibleSet L d.primeFactors

def retainedRawRow (N cap k : ℕ) (w Z L B : ℝ) (e d : ℕ) : ℝ :=
  (if retainedGate L d then (-1 : ℝ) ^ k else 0) *
    rankBeta N cap k w B e *
    actualNormalizedPrimeTupleCoefficient
      (actualPrimeSlotBox (fun _ : Unit => roughPrimeFinset N cap w Z)
        (List.replicate k ())) k d

theorem retained_commonSmallWeight_eq_rankBeta {N cap e d : ℕ}
    {w Z L B : ℝ} (hL : 1 < L)
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    commonSmallWeight N cap w Z L B d e =
      rankBeta N cap d.primeFactors.card w B e := by
  have hsign := roughWeight_eq_slot_sign hL hd
  rw [canonicalSlots_length hd] at hsign
  unfold commonSmallWeight rankBeta
  rw [hsign]
  by_cases hk : Even d.primeFactors.card
  · have hk' := hk
    obtain ⟨j, hj⟩ := hk'
    have hcard : d.primeFactors.card = 2 * j := by omega
    have hp : (-1 : ℝ) ^ d.primeFactors.card = 1 := by
      rw [hcard, pow_mul]
      norm_num
    simp [hp, hk]
  · have ho : Odd d.primeFactors.card :=
      (Nat.even_or_odd _).resolve_left hk
    obtain ⟨j, hj⟩ := ho
    have hcard : d.primeFactors.card = 2 * j + 1 := by omega
    have hp : (-1 : ℝ) ^ d.primeFactors.card = -1 := by
      rw [hcard, pow_succ, pow_mul]
      norm_num
    simp [hp, hk]

theorem retained_presieved_eq_rawRow {N cap e d : ℕ} {w Z L B : ℝ}
    (hL : 1 < L) (he : e ∈ actualSmallRosserSupport N cap w)
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd L) N cap w Z) :
    presievedCoefficient N cap w Z L B (e * d) =
      retainedRawRow N cap d.primeFactors.card w Z L B e d := by
  have hg : retainedGate L d :=
    ⟨((retained_rough_iff_divisor_upper hL).mp hd).2.1,
      ((retained_rough_iff_divisor_upper hL).mp hd).2.2⟩
  have hsign := roughWeight_eq_slot_sign hL hd
  rw [canonicalSlots_length hd] at hsign
  rw [presieved_coefficient_value hL he hd, hsign,
    retained_commonSmallWeight_eq_rankBeta hL hd]
  unfold retainedRawRow
  rw [if_pos hg, actual_rough_original_factorial_normalized hd, mul_one]

/-- All ordinary tags, including the distinct W tag, use the same
literal physical row. No ordinary-policy.val<15 or Z<=N premise. -/
theorem physical_joint_row_retained_raw_value {n N e d : ℕ}
    {eta : ℚ} {w B : ℝ} {E : ℕ × ℕ → Prop}
    (hN : 1 < N) (heta : 0 < eta) {t : Four}
    (ht : t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E)
    (he : e ∈ actualSmallRosserSupport N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w)
    (hd : d ∈ fixedRoughSupport
      (ordinaryRetainOdd (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) w
      (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)) :
    rowCoefficient n N eta w B t (e * d) =
      retainedRawRow N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
        d.primeFactors.card w (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
        (U1011OriginalSixteenJointNearCapCompiler.D n N eta t) B e d := by
  exact retained_presieved_eq_rawRow
    (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht).2.1 he hd

#print axioms retained_commonSmallWeight_eq_rankBeta
#print axioms retained_presieved_eq_rawRow
#print axioms physical_joint_row_retained_raw_value
end
end ImbalancedChen.P5Z.F043V4RetainedRawRow
