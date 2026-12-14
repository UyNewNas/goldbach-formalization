import ImbalancedChen.P5OriginalJointPresievedLongBankReceiver

/-! F086 V4: full physical AP test without hard cutoff.
SOURCE ONLY / UNCOMPILED. This consumes the OPEN uniform F043 estimate;
it is not a proof of that estimate. The beta parameter is fixed before N. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open OriginalJointPresievedCompiler OriginalJointPresievedLongAP
open OriginalJointPresievedNativeReduction OriginalJointPresievedCentrePayment
open OriginalCommonBetaActualParameters OriginalPresievedRoughRank
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly All16ComputedMarkedTensorBudget
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

/-- Same signed scalar bound for the actual bank with ANY literal test. -/
theorem actual_bank_abs_le_test
    (R n N m : ℕ) (eta : ℚ) (rho B : ℝ)
    (M : Set (ℝ × ℝ)) (A : ∀ r, Key n m r → ℝ) (F : ℕ → ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (hatom : ∀ r ∈ Finset.range (R+1),
      ∀ k ∈ certifiedKeys n m r eta rho M,
        |tensor n N m r eta rho B (A r k) k F| ≤ D) :
    |∑ r ∈ Finset.range (R+1), ∑ k ∈ certifiedKeys n m r eta rho M,
      scalar n N m r eta 1 (A r k) k *
        tensor n N m r eta rho B (A r k) k F| ≤
      scalarBudget R n m * D := by
  calc
    _ ≤ ∑ r ∈ Finset.range (R+1),
        |∑ k ∈ certifiedKeys n m r eta rho M,
          scalar n N m r eta 1 (A r k) k *
            tensor n N m r eta rho B (A r k) k F| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (R+1),
        ∑ k ∈ certifiedKeys n m r eta rho M,
          |scalar n N m r eta 1 (A r k) k| * D := by
      apply Finset.sum_le_sum
      intro r hr
      calc
        _ ≤ ∑ k ∈ certifiedKeys n m r eta rho M,
            |scalar n N m r eta 1 (A r k) k *
              tensor n N m r eta rho B (A r k) k F| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hatom r hr k hk) (abs_nonneg _)
    _ = (∑ r ∈ Finset.range (R+1), ∑ k ∈ certifiedKeys n m r eta rho M,
          |scalar n N m r eta 1 (A r k) k|) * D := by
      simp only [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hD
      simpa using computed_scalar_mass_le R n N m eta rho 1 M A


/-- Full AP equals its actual full-support sum with the original test. -/
theorem jointAP_eq_uncut_test (n N : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) :
    jointAP n N eta w B E =
      ∑ q ∈ jointSupport n N eta w E,
        jointPresievedSigma n N eta w B E q * part3PrimeAPError N N q := by
  rw [jointAP_eq_active]
  unfold activeSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hz : jointPresievedSigma n N eta w B E q = 0 <;> simp [hz]

/-- Remove only q=0 from the wall test. A nonzero remainder coefficient
has positive physical modulus; no condition on any group factor is used. -/
theorem actual_wall_uncut_eq_zero_cut
    (R n N m : ℕ) (eta : ℚ) (nu epsilon : ℝ) (M : Set (ℝ × ℝ))
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (hb : epsilon < epsilonBudget n eta nu) :
    (∑ q ∈ remainderSupport R n N m eta (nu*epsilon^2) M,
      remainderRho R n N m eta (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) M q *
        part3PrimeAPError N N q) =
    ∑ q ∈ remainderSupport R n N m eta (nu*epsilon^2) M,
      remainderRho R n N m eta (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) M q *
        longTest N 0 q := by
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hz : remainderRho R n N m eta (nu*epsilon^2)
      ((N:ℝ)^(nu*epsilon)) M q = 0
  · simp [hz]
  · have hpos := (active_remainder_profile hN heta hnu he hb hz).1
    simp [longTest, hpos]

/-- Exact full adopted AP tensor split, without any hard cutoff in the
F043 atom. The wall alone can be tested with Q=0. -/
theorem adopted_jointAP_eq_uncut_bank_add_wall
    (R n N m : ℕ) (eta : ℚ) (nu epsilon : ℝ)
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (hb : epsilon < epsilonBudget n eta nu)
    (A : ∀ r, Key n m r → ℝ) :
    jointAP n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon))
      (FullMask.P1E0E1.deletionMask (N:ℝ)) =
      (∑ r ∈ Finset.range (R+1),
        ∑ k ∈ certifiedKeys n m r eta (nu*epsilon^2) FullMask.P1E0E1.pairRegion,
          scalar n N m r eta 1 (A r k) k *
            tensor n N m r eta (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) (A r k) k
              (part3PrimeAPError N N)) +
      ∑ q ∈ remainderSupport R n N m eta (nu*epsilon^2) FullMask.P1E0E1.pairRegion,
        remainderRho R n N m eta (nu*epsilon^2) ((N:ℝ)^(nu*epsilon))
          FullMask.P1E0E1.pairRegion q * longTest N 0 q := by
  rw [jointAP_eq_uncut_test, ← U1011OriginalPairedRowPrimeTests.nativeMask_actual_adopted,
    actual_all16_computed_tensor_plus_remainder R n N m hN eta heta
      (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion A,
    actual_wall_uncut_eq_zero_cut R n N m eta nu epsilon
      FullMask.P1E0E1.pairRegion hN heta hnu he hb]

/-- Precise OPEN internal F043 contract. For a fixed chosen beta epsilon,
one C and one eventual threshold work for all moving keys. A may be
chosen per N and key, before the prime tuple sum. No universal claim
about arbitrary A, or arbitrary Q, is necessary. -/
def UniformUncutAtomEstimate (n : ℕ) (eta : ℚ) (nu epsilon : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∃ A : ∀ r, Key n (logFourMesh N) r → ℝ,
      ∀ r ∈ Finset.range (rankBound nu epsilon+1),
        ∀ k ∈ certifiedKeys n (logFourMesh N) r eta (nu*epsilon^2)
            FullMask.P1E0E1.pairRegion,
          |tensor n N (logFourMesh N) r eta (nu*epsilon^2)
            ((N:ℝ)^(nu*epsilon)) (A r k) k (part3PrimeAPError N N)| ≤
            C*(N:ℝ)/(Real.log (N:ℝ))^(4*(4+rankBound nu epsilon)+4)

/-- Full original AP payment conditional on the explicit uniform atom
obligation, with wall and bank reserves chosen independently. -/
theorem eventually_adopted_jointAP_paid_of_uncut_atoms
    (n : ℕ) (eta : ℚ) (nu epsilon reserve : ℝ)
    (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (hb : epsilon < epsilonBudget n eta nu) (hr : 0 < reserve)
    (hAtoms : UniformUncutAtomEstimate n eta nu epsilon) :
    ∀ᶠ N : ℕ in atTop,
      |jointAP n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon))
        (FullMask.P1E0E1.deletionMask (N:ℝ))| ≤ reserve*singularNormalization N := by
  obtain ⟨C,hC,hAtoms⟩ := hAtoms
  let R := rankBound nu epsilon
  let K : ℝ := ((R+1:ℝ)*(n+1:ℝ)^4*3^(4+R))*C
  have hK : 0 < K := by dsimp [K]; positivity
  have hbank := eventually_constant_N_div_log_four_le_normalization K
    (reserve/2) hK (half_pos hr)
  have hwall := eventually_actual_long_wall_AP_paid n eta nu epsilon (reserve/2)
    heta hnu he hb (half_pos hr)
  filter_upwards [hAtoms,hbank,hwall,eventually_gt_atTop (1:ℕ),
    eventually_one_le_nat_log] with N hA hbank hwall hN hL
  obtain ⟨A,hA⟩ := hA
  let m := logFourMesh N
  let M := FullMask.P1E0E1.pairRegion
  let rho := nu*epsilon^2
  let B := (N:ℝ)^(nu*epsilon)
  let D := C*(N:ℝ)/(Real.log (N:ℝ))^(4*(4+R)+4)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hb1 := actual_bank_abs_le_test R n N m eta rho B M A
    (part3PrimeAPError N N) hD hA
  have hb2 := logFourMesh_bank_payment (R := R) (n := n) hC.le hL
  have hbankPaid := hb1.trans (hb2.trans hbank)
  have hwallPaid := hwall m 0 (logFourMesh_width_and_size hL).1
  rw [adopted_jointAP_eq_uncut_bank_add_wall R n N m eta nu epsilon
    hN heta hnu he hb A]
  exact (abs_add_le _ _).trans (by
    calc
      _ ≤ (reserve/2)*singularNormalization N +
          (reserve/2)*singularNormalization N := add_le_add hbankPaid hwallPaid
      _ = _ := by ring)

/-- Optional long-tail consumer. The full AP estimate plus the genuine
short BV bound is sufficient. No analytic estimate of a cut tensor. -/
theorem longAP_abs_le_full_add_short
    (n N Q : ℕ) (eta : ℚ) (w B : ℝ) (E : ℕ × ℕ → Prop) :
    |longAP n N Q eta w B E| ≤ |jointAP n N eta w B E| +
      |shortAP n N Q eta w B E| := by
  have h := jointAP_eq_short_add_long n N Q eta w B E
  have heq : longAP n N Q eta w B E =
      jointAP n N eta w B E - shortAP n N Q eta w B E := by linarith
  rw [heq, sub_eq_add_neg]
  simpa only [abs_neg] using
    (abs_add_le (jointAP n N eta w B E) (-shortAP n N Q eta w B E))

/-- Connect the paid full AP to the already constructed original count
majorant. The quantifier over epsilon is essential: the count model
chooses epsilon first. This does NOT prove the remaining native density,
fallback or F086 root inequalities. -/
theorem eventually_original_adopted_count_upper_of_uncut_atoms
    (n : ℕ) (eta : ℚ) (nu error : ℝ)
    (heta : 0 < eta) (hnu : 0 < nu) (herr : 0 < error)
    (hAtoms : ∀ epsilon : ℝ, 0 < epsilon →
      epsilon < epsilonBudget n eta nu → UniformUncutAtomEstimate n eta nu epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let E := FullMask.P1E0E1.deletionMask (N:ℝ)
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
          U11Adaptive.weight N t) +
        trueLogarithmicIntegral N * nativeMean n N eta E +
        error * singularNormalization N := by
  obtain ⟨epsilon,he,hb,N0,hN0,hcount⟩ :=
    exists_original_joint_presieved_reduction n eta heta nu (error/2)
      hnu (half_pos herr)
  have hAP := eventually_adopted_jointAP_paid_of_uncut_atoms n eta nu epsilon
    (error/2) heta hnu he hb (half_pos herr) (hAtoms epsilon he hb)
  filter_upwards [hAP,eventually_ge_atTop N0] with N hAP hN
  intro hEven
  dsimp only
  have hc := hcount N hN hEven (FullMask.P1E0E1.deletionMask (N:ℝ))
  dsimp only at hc
  have hp := (le_abs_self _).trans hAP
  linarith

#print axioms actual_bank_abs_le_test
#print axioms jointAP_eq_uncut_test
#print axioms actual_wall_uncut_eq_zero_cut
#print axioms adopted_jointAP_eq_uncut_bank_add_wall
#print axioms eventually_adopted_jointAP_paid_of_uncut_atoms
#print axioms longAP_abs_le_full_add_short
#print axioms eventually_original_adopted_count_upper_of_uncut_atoms
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
