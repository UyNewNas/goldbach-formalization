import ImbalancedChen.P5OriginalJointCommonBetaModelBelow
import ImbalancedChen.P5OriginalJointPresievedNativeReduction
import ImbalancedChen.P5ZU1011JointNearCapPrimeReserve

/-! SOURCE ONLY: native count consumer of the separated common-beta model. -/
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
