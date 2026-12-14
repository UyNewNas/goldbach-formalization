import ImbalancedChen.P5OriginalJointPresievedNativeReduction

/-! F086 V4: choose the same common beta below an additional positive
analytic budget BEFORE N, the mask and the tuple. Exact reuse of the
original density-comparison proof with its existing epsilonMax parameter.
SOURCE ONLY / UNCOMPILED. No analytic capacity or AP estimate inferred. -/
namespace ImbalancedChen.P5Z.OriginalJointCommonBetaModel

noncomputable section
open scoped BigOperators
open Classical
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenCommonSmallParameters (owner_mem_selected)
open OriginalOrdinaryPresievedSigma OriginalOrdinaryPresievedDensityComparison
open OriginalCommonBetaActualParameters OriginalJointPresievedCompiler
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

theorem exists_original_joint_common_beta_model_below (n:ℕ) (eta:ℚ) (heta:0<eta)
    (nu reserve epsilonMax:ℝ) (hnu:0<nu) (hreserve:0<reserve) (hMax:0<epsilonMax) :
    ∃epsilon:ℝ,0<epsilon ∧ epsilon<epsilonBudget n eta nu ∧ epsilon<epsilonMax ∧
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
  obtain ⟨epsilon,he,_he8,heMin,_her,N0,hN0,hbound⟩ :=
    exists_common_beta_ordinary_density_comparison nu ((59/250:ℝ)/nu) reserve
      (min (epsilonBudget n eta nu) epsilonMax) hnu hr hreserve
      (lt_min (epsilonBudget_pos n eta heta nu hnu) hMax)
  have heBudget : epsilon<epsilonBudget n eta nu := heMin.trans_le (min_le_left _ _)
  have heMax : epsilon<epsilonMax := heMin.trans_le (min_le_right _ _)
  refine ⟨epsilon,he,heBudget,heMax,N0,hN0,?_⟩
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

#print axioms exists_original_joint_common_beta_model_below
end
end ImbalancedChen.P5Z.OriginalJointCommonBetaModel

namespace ImbalancedChen.P5Z.OriginalJointPresievedNativeReduction

noncomputable section
open Filter Topology
open scoped BigOperators
open Classical
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalCommonBetaActualParameters OriginalJointPresievedCompiler
open OriginalJointCommonBetaModel OriginalJointPresievedCentrePayment
open U1011AdaptivePrimeError JointNearCapPrimeReserve
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

theorem exists_original_joint_presieved_reduction_below (n:ℕ) (eta:ℚ) (heta:0<eta)
    (nu error epsilonMax:ℝ) (hnu:0<nu) (herror:0<error) (hMax:0<epsilonMax) :
    ∃epsilon:ℝ,0<epsilon ∧ epsilon<epsilonBudget n eta nu ∧ epsilon<epsilonMax ∧
      ∃N0:ℕ,4≤N0 ∧ ∀N:ℕ,N0≤N → Even N → ∀E:ℕ×ℕ→Prop,
        let w:=(N:ℝ)^(nu*epsilon^2)
        let B:=(N:ℝ)^(nu*epsilon)
        currentChenUpsilon10 N+currentChenUpsilon11 N E≤
          (∑t∈U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,U11Adaptive.weight N t)+
          trueLogarithmicIntegral N*nativeMean n N eta E+
            jointAP n N eta w B E+error*singularNormalization N := by
  let C:=originalCubeMassBound
  have hC:0≤C := by dsimp only [C,originalCubeMassBound]; positivity
  have hC1:0<C+1 := by linarith
  let reserve:=error/(4*(C+1))
  have hreserve:0<reserve := by dsimp only [reserve]; positivity
  have hreserveEq:reserve*(4*(C+1))=error := by
    dsimp only [reserve]
    exact div_mul_cancel₀ _ (by positivity)
  have hscalar:2*reserve*C≤error/2 := by nlinarith
  obtain ⟨epsilon,he,heBudget,heMax,Nmodel,hNmodel,hmodel⟩ :=
    exists_original_joint_common_beta_model_below n eta heta nu reserve epsilonMax hnu hreserve hMax
  obtain ⟨Ncentre,hNcentre⟩ := eventually_atTop.mp
    (eventually_original_joint_upper_centre_paid (error/2) (half_pos herror))
  obtain ⟨Nli,hNli⟩ := eventually_atTop.mp (eventually_currentChen_trueLi_le 1 (by norm_num))
  obtain ⟨Nmass,hNmass⟩ := eventually_atTop.mp eventually_originalCube_mass_bounded
  refine ⟨epsilon,he,heBudget,heMax,4+Nmodel+Ncentre+Nli+Nmass,by omega,?_⟩
  intro N hN hEven E
  have hNm:Nmodel≤N := by omega
  have hNc:Ncentre≤N := by omega
  have hNl:Nli≤N := by omega
  have hNp:Nmass≤N := by omega
  have hN4:4≤N := by omega
  have hN1:1<N := by omega
  have hn:(1:ℝ)<N := by exact_mod_cast hN1
  have hn0:(0:ℝ)<N := zero_lt_one.trans hn
  have hlog:0<Real.log (N:ℝ) := Real.log_pos hn
  have hLi:0≤trueLogarithmicIntegral N := by
    change 0≤MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral (2/Real.log 2) (N:ℝ)
    exact MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg _ (by positivity)
      (by exact_mod_cast (show 2≤N by omega))
  have hLiUpper:trueLogarithmicIntegral N≤2*(N:ℝ)/Real.log (N:ℝ) := by
    simpa only [show (1:ℝ)+1=2 by norm_num] using hNli N hNl
  have hmass:prefixMass n N E≤C :=
    prefixMass_le_originalCube hN1 E (Finset.filter_subset _ _) (hNmass N hNp)
  have hnorm : 0 ≤ singularNormalization N :=
    div_nonneg (mul_nonneg (singularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have hrnorm:0≤reserve*singularSeries N/Real.log (N:ℝ) :=
    div_nonneg (mul_nonneg hreserve.le (singularSeries_pos N).le) hlog.le
  have hm:=hmodel N hNm hEven E
  dsimp only at hm
  have hcomparison : jointDensity n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E≤
      nativeMean n N eta E+(reserve*singularSeries N/Real.log (N:ℝ))*prefixMass n N E :=
    hm.2.2.1
  have hbeta : trueLogarithmicIntegral N *
      ((reserve*singularSeries N/Real.log (N:ℝ))*prefixMass n N E)≤
      (error/2)*singularNormalization N := by
    calc
      _ ≤ trueLogarithmicIntegral N *((reserve*singularSeries N/Real.log (N:ℝ))*C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hrnorm) hLi
      _ ≤ (2*(N:ℝ)/Real.log (N:ℝ))*((reserve*singularSeries N/Real.log (N:ℝ))*C) :=
        mul_le_mul_of_nonneg_right hLiUpper (mul_nonneg hrnorm hC)
      _ = (2*reserve*C)*singularNormalization N := by
        unfold singularNormalization
        field_simp [hlog.ne']
      _ ≤ (error/2)*singularNormalization N := mul_le_mul_of_nonneg_right hscalar hnorm
  have hmean : trueLogarithmicIntegral N *
      jointDensity n N eta ((N:ℝ)^(nu*epsilon^2)) ((N:ℝ)^(nu*epsilon)) E≤
      trueLogarithmicIntegral N*nativeMean n N eta E+(error/2)*singularNormalization N := by
    have h:=mul_le_mul_of_nonneg_left hcomparison hLi
    rw [mul_add] at h
    exact h.trans (add_le_add_right hbeta _)
  have hupper:=hNcentre N hNc n eta heta nu epsilon hnu he heBudget E
  dsimp only at hupper ⊢
  linarith

#print axioms exists_original_joint_presieved_reduction_below
end
end ImbalancedChen.P5Z.OriginalJointPresievedNativeReduction
