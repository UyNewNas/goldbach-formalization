import ImbalancedChen.P5OriginalJointPresievedAnalyticBetaChoice
import ImbalancedChen.P5OriginalJointPresievedFullAPReceiver
import ImbalancedChen.P5ActualSmallBetaMonomialCost

/-! F086 V4: reserve the actual common-beta exponent before the density
model chooses epsilon. Pay the FULL third endpoint B*c, not only a
single active e*c. SOURCE ONLY / UNCOMPILED. Geometry and F043 analytic
licences are still open. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open OriginalCommonBetaActualParameters OriginalJointPresievedNativeReduction
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment
open U1011OriginalSixteenNearCapCommonSmallParameters (kappaMax kappaMax_pos kappaMax_le_cell cellDelta)
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

/-- The common spectral range is fixed by the actual finite selected
bank, not by a later fine mesh or arithmetic representative. -/
def commonAnalyticKappa (n : ℕ) (eta : ℚ) : ℝ := kappaMax n eta

/-- The *physical* beta exponent is nu*epsilon, not epsilon.
Choose this extra bound before the density construction. -/
def analyticBetaMax (n : ℕ) (eta : ℚ) (nu : ℝ) : ℝ :=
  commonAnalyticKappa n eta / (16*nu)

theorem analyticBetaMax_pos (n : ℕ) (eta : ℚ) (nu : ℝ)
    (heta : 0<eta) (hnu : 0<nu) : 0<analyticBetaMax n eta nu := by
  have hk : 0<commonAnalyticKappa n eta := by
    unfold commonAnalyticKappa
    exact_mod_cast kappaMax_pos n eta heta
  exact div_pos hk (by positivity)

theorem analyticBeta_exponent_le {n : ℕ} {eta : ℚ} {nu epsilon : ℝ}
    (hnu : 0<nu) (he : epsilon<analyticBetaMax n eta nu) :
    nu*epsilon ≤ commonAnalyticKappa n eta / 16 := by
  have h := (lt_div_iff₀ (show 0<16*nu by positivity)).mp he
  linarith

/-- Bind the actual certified WholeCell tag directly to the finite
selected bank. No prime tuple or nonempty arithmetic box is needed. -/
theorem certified_key_common_margin {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (heta : 0<eta) (hk : k ∈ certifiedKeys n m r eta rho M) :
    0<commonAnalyticKappa n eta ∧
      commonAnalyticKappa n eta ≤
        (U1011OriginalSixteenNearCapBoxProfiles.delta
          (ownerPolicy k) (ownerBox k) eta : ℝ)/64 := by
  have hc := (Finset.mem_filter.mp hk).2.1
  have hs : k.1 ∈ selectedCells n := (mem_selectedCells k.1).mpr hc.tag
  constructor
  · unfold commonAnalyticKappa
    exact_mod_cast kappaMax_pos n eta heta
  · unfold commonAnalyticKappa
    have h : (kappaMax n eta:ℝ) ≤ (cellDelta n eta k.1:ℝ)/64 := by
      exact_mod_cast kappaMax_le_cell eta k.1 hs
    simpa only [cellDelta, ownerPolicy, ownerBox] using h

/-- Both ordinary15 and W margins hold for the SAME beta exponent
selected before N. W's delta/4 requirement is weaker. -/
theorem certified_key_beta_margins {n m r : ℕ} {eta : ℚ} {rho nu epsilon : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (heta : 0<eta) (hnu : 0<nu) (he : epsilon<analyticBetaMax n eta nu)
    (hk : k ∈ certifiedKeys n m r eta rho M) :
    let d := (U1011OriginalSixteenNearCapBoxProfiles.delta
      (ownerPolicy k) (ownerBox k) eta : ℝ)
    0<commonAnalyticKappa n eta ∧ commonAnalyticKappa n eta≤d/64 ∧
      nu*epsilon≤commonAnalyticKappa n eta/16 ∧ nu*epsilon≤d/4 := by
  obtain ⟨hκ,hδ⟩ := certified_key_common_margin heta hk
  have hβ := analyticBeta_exponent_le hnu he
  exact ⟨hκ,hδ,hβ,by linarith⟩

/-- Full endpoint payment for the existing ordinary15 monomials.
Taking e=B here is purely algebraic: B need not be an active integer.
It controls the entire attached third factor, rather than just a pointwise
beta term. The prime endpoint monomials themselves still require the
actual WholeCell geometric caller. -/
theorem ordinary_full_beta_envelope {N : ℕ} {nu epsilon kappa A a b c : ℝ}
    (hN : 1<N) (hk : 0<kappa) (hβ : nu*epsilon≤kappa/16)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h1 : A^2*b*c^2≤(N:ℝ)^(1-3*kappa/2))
    (h2 : (N:ℝ)^(7*(1+3*kappa)/32)*A*a*b^5*c^2≤(N:ℝ)^(2-3*kappa/2))
    (h3 : (A*c/b)^(7/16:ℝ)*A*a*b^5*c^2≤(N:ℝ)^(2-kappa)) :
    let C := (N:ℝ)^(nu*epsilon)*c
    A^2*b*C^2≤(N:ℝ)^(1-kappa) ∧
      (N:ℝ)^(7*(1+3*kappa)/32)*A*a*b^5*C^2≤(N:ℝ)^(2-kappa) ∧
      (A*C/b)^(7/16:ℝ)*A*a*b^5*C^2≤(N:ℝ)^(2-kappa/2) := by
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  exact ActualSmallBetaMonomialCost.ordinary_beta_margins hn hk hβ hA ha hb hc
    (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _) le_rfl h1 h2 h3

/-- W's *real whole-word* supplier has 15*d/4 (not 4*d) in
the second monomial. Use the exact general beta cost on these weaker
literal margins, preserving the W success/overflow group choice. -/
theorem W_full_beta_envelope {N : ℕ} {nu epsilon delta kappa A a b c : ℝ}
    (hN : 1<N) (hd : 0<delta) (hβ : nu*epsilon≤delta/4)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h1 : A^2*b*c^2≤(N:ℝ)^(1-4*delta))
    (h2 : (N:ℝ)^(7*(1+3*kappa)/32)*A*a*b^5*c^2≤(N:ℝ)^(2-15*delta/4))
    (h3 : (A*c/b)^(7/16:ℝ)*A*a*b^5*c^2≤(N:ℝ)^(2-39*delta/8)) :
    let C := (N:ℝ)^(nu*epsilon)*c
    A^2*b*C^2≤(N:ℝ)^(1-3*delta) ∧
      (N:ℝ)^(7*(1+3*kappa)/32)*A*a*b^5*C^2≤(N:ℝ)^(2-3*delta) ∧
      (A*C/b)^(7/16:ℝ)*A*a*b^5*C^2≤(N:ℝ)^(2-4*delta) := by
  have hn : (1:ℝ)<N := by exact_mod_cast hN
  obtain ⟨g1,g2,g3⟩ := ActualSmallBetaMonomialCost.third_factor_beta_cost hn
    hA ha hb hc (Real.rpow_pos_of_pos (zero_lt_one.trans hn) (nu*epsilon))
    le_rfl h1 h2 h3
  exact ⟨g1.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)),
    g2.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)),
    g3.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith))⟩

/-- Refine the previous conditional count consumer to the smaller analytic
beta range, without re-choosing epsilon after the count model is fixed. -/
theorem eventually_original_adopted_count_upper_of_small_uncut_atoms
    (n : ℕ) (eta : ℚ) (nu error : ℝ)
    (heta : 0<eta) (hnu : 0<nu) (herr : 0<error)
    (hAtoms : ∀ epsilon : ℝ, 0<epsilon →
      epsilon<epsilonBudget n eta nu →
      epsilon<analyticBetaMax n eta nu →
      UniformUncutAtomEstimate n eta nu epsilon) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let E := FullMask.P1E0E1.deletionMask (N:ℝ)
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
          U11Adaptive.weight N t) +
        trueLogarithmicIntegral N * nativeMean n N eta E +
        error * singularNormalization N := by
  obtain ⟨epsilon,he,hb,ha,N0,hN0,hcount⟩ :=
    exists_original_joint_presieved_reduction_below n eta heta nu (error/2)
      (analyticBetaMax n eta nu) hnu (half_pos herr) (analyticBetaMax_pos n eta nu heta hnu)
  have hAP := eventually_adopted_jointAP_paid_of_uncut_atoms n eta nu epsilon
    (error/2) heta hnu he hb (half_pos herr) (hAtoms epsilon he hb ha)
  filter_upwards [hAP,eventually_ge_atTop N0] with N hAP hN
  intro hEven
  dsimp only
  have hc := hcount N hN hEven (FullMask.P1E0E1.deletionMask (N:ℝ))
  dsimp only at hc
  have hp := (le_abs_self _).trans hAP
  linarith

#print axioms analyticBetaMax_pos
#print axioms analyticBeta_exponent_le
#print axioms certified_key_common_margin
#print axioms certified_key_beta_margins
#print axioms ordinary_full_beta_envelope
#print axioms W_full_beta_envelope
#print axioms eventually_original_adopted_count_upper_of_small_uncut_atoms
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
