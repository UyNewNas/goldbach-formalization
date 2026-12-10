import ImbalancedChen.P5OriginalJointCommonBetaModel
import ImbalancedChen.P5OriginalAllSixteenPresievedEndpointGates

/-! F086 S1: choose the actual common beta parameter BEFORE the target
and masks, using the original density comparison with a smaller upper
budget. Retain the full original joint count and density statement.
The new conclusion reserves half of the existing endpointTau for the
later fixed finite-rank mesh. No new factorability or analytic premise. -/
namespace ImbalancedChen.P5Z.OriginalJointCommonBetaEndpointBudget

noncomputable section
open scoped BigOperators
open Classical
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenCommonSmallParameters (owner_mem_selected)
open OriginalOrdinaryPresievedSigma OriginalOrdinaryPresievedDensityComparison
open OriginalCommonBetaActualParameters OriginalJointPresievedCompiler
open OriginalJointCommonBetaModel OriginalAllSixteenPresievedEndpointGates
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

theorem exists_original_joint_common_beta_model_with_endpoint_budget (n:ℕ) (eta:ℚ) (heta:0<eta)
    (nu reserve:ℝ) (hnu:0<nu) (hreserve:0<reserve) :
    ∃epsilon:ℝ,0<epsilon ∧ epsilon<epsilonBudget n eta nu ∧
      nu * epsilon < endpointTau n eta / 2 ∧
      ∃N0:ℕ,2≤N0 ∧ ∀N:ℕ,N0≤N → Even N → ∀E:ℕ×ℕ→Prop,
        let w:=(N:ℝ)^(nu*epsilon^2)
        let B:=(N:ℝ)^(nu*epsilon)
        (∀q:ℕ,|jointPresievedSigma n N eta w B E q|≤1) ∧
        (currentChenUpsilon10 N+currentChenUpsilon11 N E≤
          (∑t∈U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,U11Adaptive.weight N t)+
          trueLogarithmicIntegral N*jointDensity n N eta w B E+
            jointAP n N eta w B E-jointCentre n N eta w B E) ∧
        (jointDensity n N eta w B E≤
          (∑t∈U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
            (1/(Nat.totient (fullPrefix t):ℝ))*
              actualSmallRosserPlusDensity N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
                (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
                (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)) +
          (reserve*singularSeries N/Real.log (N:ℝ))*
            ∑t∈U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
              1/(Nat.totient (fullPrefix t):ℝ)) ∧
        ∀t∈U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,nu*epsilon≤
          (U1011OriginalSixteenNearCapBoxProfiles.delta
            (U1011OriginalSixteenStaticNativeCompiler.selectedPolicy n N t)
            (U1011OriginalSixteenStaticNativeCompiler.ownerBox n N t) eta:ℝ)/8 := by
  have hr : 0<(59/250:ℝ)/nu := div_pos (by norm_num) hnu
  have htau : 0 < endpointTau n eta := by
    unfold endpointTau
    exact div_pos (U1011OriginalFifteenMediumNumericGates.analytic_choice_bounds n eta heta).1 (by norm_num)
  have hsmall : 0 < endpointTau n eta / (2 * nu) := div_pos htau (by positivity)
  obtain ⟨epsilon,he,_he8,heMin,_her,N0,hN0,hbound⟩ :=
    exists_common_beta_ordinary_density_comparison nu ((59/250:ℝ)/nu) reserve
      (min (epsilonBudget n eta nu) (endpointTau n eta / (2 * nu)))
      hnu hr hreserve (lt_min (epsilonBudget_pos n eta heta nu hnu) hsmall)
  have heBudget : epsilon < epsilonBudget n eta nu := heMin.trans_le (min_le_left _ _)
  have heEnd := (lt_div_iff₀ (by positivity : 0 < 2 * nu)).mp
    (heMin.trans_le (min_le_right (epsilonBudget n eta nu) _))
  have hEnd : nu * epsilon < endpointTau n eta / 2 := by nlinarith only [heEnd]
  refine ⟨epsilon,he,heBudget,hEnd,N0,hN0,?_⟩
  intro N hN hEven E
  have hN1 : 1<N := by omega
  have hn : (1:ℝ)<N := by exact_mod_cast hN1
  have he8 : epsilon≤1/8 := heBudget.le.trans (min_le_left _ _)
  have heSquare : epsilon^2≤epsilon := by nlinarith
  have hB : 1<(N:ℝ)^(nu*epsilon) := Real.one_lt_rpow hn (mul_pos hnu he)
  have hwB : (N:ℝ)^(nu*epsilon^2)≤(N:ℝ)^(nu*epsilon) :=
    Real.rpow_le_rpow_of_exponent_le hn.le (mul_le_mul_of_nonneg_left heSquare hnu.le)
  have hp (t:Four) (ht:t∈U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E) :=
    parameters_on_joint_row hN1 heta hnu he heBudget ht
  have hscale : nu*((59/250:ℝ)/nu)=59/250 := by field_simp [hnu.ne']
  have hdensity : jointDensity n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E ≤
      (∑t∈U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
        (1/(Nat.totient (fullPrefix t):ℝ))*
          actualSmallRosserPlusDensity N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
            (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
            (U1011OriginalSixteenJointNearCapCompiler.D n N eta t))+
      (reserve*singularSeries N/Real.log (N:ℝ))*
        ∑t∈U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
          1/(Nat.totient (fullPrefix t):ℝ) := by
    rw [joint_density_eq_rows hN1 heta E (fun t ht=>(hp t ht).1)]
    calc
      _ ≤ ∑t∈U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N E,
          (1/(Nat.totient (fullPrefix t):ℝ))*
            (actualSmallRosserPlusDensity N (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t))
              (U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
              (U1011OriginalSixteenJointNearCapCompiler.D n N eta t)+
              reserve*singularSeries N/Real.log (N:ℝ)) := by
        apply Finset.sum_le_sum
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (Nat.cast_nonneg _))
        have hl := U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN1 heta ht
        exact hbound N hN hEven _ ((hp t ht).1.trans (Nat.le_ceil _)) _ (hp t ht).1
          (by simpa only [hscale] using (hp t ht).2.1) _ hl.2.1
      _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib,←Finset.sum_mul]
        ring
  dsimp only
  exact ⟨jointSigma_abs_le_one hN1 heta E (fun t ht=>(hp t ht).1),
    original_joint_source_upper hN1 heta hB hwB E (fun t ht=>(hp t ht).1),
    hdensity,fun t ht=>(hp t ht).2.2⟩

end
end ImbalancedChen.P5Z.OriginalJointCommonBetaEndpointBudget
