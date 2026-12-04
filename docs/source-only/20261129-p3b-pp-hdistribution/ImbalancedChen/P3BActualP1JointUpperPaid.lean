import ImbalancedChen.P3BActualP1SignedSingletonPP
import ImbalancedChen.P5OriginalJointPresievedCentrePayment

/-! Return the already verified full P1 signed singleton estimate to the
literal joint U10/U11 consumer. Work on the whole original modulus set
instead of trying to identify independently existential BV cutoffs. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler

noncomputable section
open Classical Filter Finset Part3 MeasureTheory
open scoped BigOperators Topology
open OriginalCommonBetaActualParameters OriginalJointPresievedArithmeticSupport
open U1011OriginalFifteenMediumNumericGates Part3.M001.F041Drappeau20261203
open ImbalancedChen.Certificates.PairedV2.FullMask
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)
set_option autoImplicit false

/-- The actual P1-masked joint upper source with its original ALL16
presieved density, switched fallback, and one arbitrary positive error
reserve. All AP and centre errors use exactly the same coefficient.
The original classical F041 inputs remain explicit. -/
theorem eventually_actual_p1_original_joint_upper_paid
    (n K : ℕ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
    {nu eps : ℝ} (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {trim kap : ℝ} (hkap : 0 < kap) (hsmall : kap ≤ sigma n eta/200)
    (htrim : 0 < trim) (hreserve : trim < kap/(4*(1+kap)))
    (J₀ : ℕ) (hJ₀ : 2 ≤ J₀)
    {Mₛ Hₛ Eₛ : ℕ+ → Type} [∀ z, Countable (Mₛ z)] [∀ z, Countable (Hₛ z)]
    [∀ z, MeasurableSpace (Mₛ z)] [∀ z, MeasurableSingletonClass (Mₛ z)]
    [∀ z, MeasurableSpace (Hₛ z)] [∀ z, MeasurableSingletonClass (Hₛ z)]
    [∀ z, Fintype (Eₛ z)]
    (t : ∀ z, Mₛ z → ℝ) (khol : ∀ z, Hₛ z → ℕ)
    (RM : ∀ z, Bool → Mₛ z → ℤ → ℂ) (RH : ∀ z, Bool → Hₛ z → ℕ → ℂ)
    (lambda : ∀ z, Eₛ z → ℝ) (RE : ∀ z, Bool → Eₛ z → ℤ → ℂ)
    (hClassical : ClassicalInputs Mₛ Hₛ Eₛ t khol RM RH lambda RE J₀
      (min (1/4 : ℝ) (((sigma n eta/280)/8)/(44*(kap+120)))))
    (reserve : ℝ) (hr : 0 < reserve) :
    ∀ᶠ N : ℕ in atTop, Even N →
      let E := P1E0E1.deletionMask (N : ℝ)
      let w := (N : ℝ)^(nu*eps^2)
      let B := (N : ℝ)^(nu*eps)
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ a ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E, U11Adaptive.weight N a) +
        trueLogarithmicIntegral N * jointDensity n N eta w B E +
        reserve * singularNormalization N := by
  obtain ⟨D,hD,hPP⟩ := eventually_actual_p1_signed_smooth_singleton_PP
    n K 3 hK eta heta hnu heps he hkap hsmall htrim hreserve J₀ hJ₀
      t khol RM RH lambda RE hClassical
  obtain ⟨C,hC,hTransfer⟩ := eventually_joint_highAP_sub_smoothSingleton_logAccuracy 3 htrim
  filter_upwards [hPP,hTransfer,
    OriginalJointPresievedCentrePayment.eventually_original_joint_upper_centre_paid
      (reserve/2) (half_pos hr),
    p5z_eventually_logCube_le_singularNormalization (C+D) (reserve/2) (half_pos hr),
    eventually_ge_atTop (2 : ℕ)] with N hPPN hTrN hUpper hPay hN
  intro hEven E w B
  let Q := jointSupport n N eta w E
  let rho := jointPresievedSigma n N eta w B E
  let S := Q.filter (fun q => 0 < q)
  let W := jointSingletonSmoothWeight 3 N trim
  let err (q : ℕ) := chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q
  have hMod (q : ℕ) (hq : rho q ≠ 0) : 0 < q :=
    (actual_joint_arithmetic_support (by omega : 1 < N) heta hnu heps he E hq).1
  have hZero (q : ℕ) (hq : q ∈ Q) (hn : q ∉ S) : rho q = 0 := by
    by_contra hne
    exact hn (mem_filter.mpr ⟨hq,hMod q hne⟩)
  have hSharp : (∑ q∈S, rho q*err q) = jointAP n N eta w B E := by
    unfold jointAP
    change _ = ∑ q∈Q, rho q*err q
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    rw [hZero q hq hn,zero_mul]
  have hSmooth : primeProductSignedError 1 N N S rho W =
      primeProductSignedError 1 N N Q rho W := by
    unfold primeProductSignedError
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    rw [hZero q hq hn,zero_mul]
  have hTr := hTrN hEven n eta heta nu eps hnu heps he E 0
  change |(∑ q∈S, rho q*err q) - primeProductSignedError 1 N N S rho W| ≤
    C*(N:ℝ)/Real.log (N:ℝ)^3 at hTr
  rw [hSharp,hSmooth] at hTr
  have hFull : |primeProductSignedError 1 N N Q rho W| ≤
      D*(N:ℝ)/Real.log (N:ℝ)^3 := by
    simpa only [Real.rpow_ofNat] using hPPN
  have hAP : |jointAP n N eta w B E| ≤ (C+D)*(N:ℝ)/Real.log (N:ℝ)^3 := by
    calc
      _ ≤ |jointAP n N eta w B E - primeProductSignedError 1 N N Q rho W| +
        |primeProductSignedError 1 N N Q rho W| := by
          have hh := abs_add_le (jointAP n N eta w B E - primeProductSignedError 1 N N Q rho W)
            (primeProductSignedError 1 N N Q rho W)
          rwa [sub_add_cancel] at hh
      _ ≤ C*(N:ℝ)/Real.log (N:ℝ)^3 + D*(N:ℝ)/Real.log (N:ℝ)^3 :=
        add_le_add hTr hFull
      _ = _ := by ring
  have hPay' : jointAP n N eta w B E ≤ (reserve/2)*singularNormalization N :=
    (le_abs_self _).trans (hAP.trans hPay)
  have h := hUpper n eta heta nu eps hnu heps he E
  dsimp only at h
  linarith only [h,hPay']

end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
