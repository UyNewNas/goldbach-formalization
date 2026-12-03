import ImbalancedChen.P3BAll16ComputedWFourier
import ImbalancedChen.P3BActualSmoothProjectedBudget

/-! The original paired smooth prime discrepancy on a certified W cell.
See `coef:prime-product-insertion` and `eq:current-PP` of the 1106 manuscript. -/

namespace ImbalancedChen.P5Z.ActualComputedWLocalScale

open Filter MeasureTheory ImbalancedChen.Part3 P4B
open U1011OriginalFifteenMediumNumericGates
open All16MarkedCommonFineSource All16ComputedWholeWordAssignment
open OriginalJointPresievedCompiler OriginalCommonBetaActualParameters
open OriginalJointPresievedArithmeticSupport U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenNearCapBoxProfiles
open ImbalancedChen.P3BActualSmoothProjectedBudget
open ImbalancedChen.Part3.M001.F041Drappeau20261203
set_option autoImplicit false

/-- Sum the nine projected Heath–Brown orders and subtract the actual
proper powers over the original dyadic bank. The same marked moduli and
signed coefficient occur in the physical prime count and the coprime mean. -/
theorem eventually_whole_cell_W_actual_smooth_signedPP_logCube
    (n R K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {b trim width kap alpha a : ℝ} (hb : 0 < b) (hwidth : 0 < width)
    (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta / 200)
    (htrim : 0 < trim + width) (hreserve : trim + width < kap / (4 * (1 + kap)))
    (hshort : 18 * zeta n eta < a) (hgapExponent : a < alpha)
    (hgap : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - alpha)
    (J₀ : ℕ) (hJ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) (((sigma n eta / 280) / 8) / (44 * (kap + 120))))) :
    ∃ C : ℝ, 0 < C ∧ ∃ m0 : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ {m r : ℕ},
      m0 ≤ m → r ≤ R → ∀ {M : Set (ℝ × ℝ)} (key : Key n m r),
      WholeCell eta (nu * eps ^ 2) M key.1 key.2.1 key.2.2 →
      nu * eps ^ 2 ≤ cellZeta n eta key.1 →
      U1011OriginalSixteenStaticNativeCompiler.boxPolicy
        (U1011OriginalFifteenNativeGridCells.gridBox n key.1) = wPolicy →
      nu * eps ≤ (delta wPolicy (U1011OriginalFifteenNativeGridCells.gridBox n key.1) eta : ℝ) / 4 →
      let ω := nu * eps ^ 2
      let βLevel := nu * eps
      let Q := wholeCellModuli N eta ω key.1 key.2.1 key.2.2
      let ρ := jointPresievedSigma n N eta ((N : ℝ) ^ ω) ((N : ℝ) ^ βLevel) (nativeMask M N)
      |primeProductSignedError 2 N N Q ρ
        (smoothPhysicalPairOuterRamp b N (manuscriptHalfProductCutoff trim N) width)| ≤
          C * N / Real.log N ^ 3 := by
  have hz := (analytic_choice_bounds n eta heta).1
  have ha : 0 < a := by linarith
  have hgapA : 2 * width ≤ P4BOuterRampRoughness.baseline b trim - a := by linarith
  obtain ⟨C, hC, m0, hOrders⟩ := eventually_whole_cell_W_projected_order_logFifth
    n R K hK eta heta hnu heps he hb hwidth hkap hsmall htrim hreserve
    hshort hgapExponent hgap J₀ hJ t khol RM RH lambda RE hClassical
  obtain ⟨C', hC', hReturn⟩ :=
    eventually_actual_smooth_signedPP_logCube_of_projectedOrders_for_moduli
      K hb ha hwidth hgapA (K := 1) (theta := 153 / 256)
      zero_lt_one (by norm_num) (by norm_num) hC
  refine ⟨C', hC', m0, ?_⟩
  filter_upwards [hReturn, hOrders, eventually_gt_atTop (1 : ℕ)] with N hReturnN hOrdersN hN
  intro m r hm hr M key hcell hω hW hβ ω βLevel Q ρ
  have hq (q : ℕ) (hActive : ρ q ≠ 0) :=
    actual_joint_arithmetic_support hN heta hnu heps he (nativeMask M N) hActive
  exact hReturnN Q ρ
    (fun q _ hActive => ⟨(hq q hActive).1, by simpa only [one_mul] using (hq q hActive).2.2.2.2.le⟩)
    (fun q _ hActive => (hq q hActive).2.2.2.1)
    (fun j _ order => hOrdersN j order hm hr key hcell hω hW hβ)

end ImbalancedChen.P5Z.ActualComputedWLocalScale
