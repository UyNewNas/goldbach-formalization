import ImbalancedChen.P3BActualSingletonPrimeReturn
import ImbalancedChen.P3BActualMarkedBoundaryHarmonic

/-! The original C marked smooth singleton in frozen F043. The
covered HB chart bank, prime-power subtraction, and original boundary
complement use one physical signed modulus family. -/

namespace ImbalancedChen.P5Z.OriginalJointPresievedCompiler
noncomputable section
open Classical Filter Finset Part3 MeasureTheory
open scoped BigOperators Topology
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open All16MarkedCommonFineSource OriginalCommonBetaActualParameters
open OriginalJointPresievedArithmeticSupport Part3.ProperPowerChartSum
open U1011OriginalFifteenMediumNumericGates Part3.M001.F041Drappeau20261203
open ImbalancedChen.Certificates.PairedV2.FullMask
open private signed_zero_filter from ImbalancedChen.P3BActualJointSingleton
set_option autoImplicit false
set_option maxRecDepth 8000

/-- Arbitrary logarithmic accuracy for the exact smooth singleton on
the full adopted P1 E0/E1 marked family used by the line C upper count. -/
theorem eventually_actual_p1_signed_smooth_singleton_PP
    (n K : ℕ) (A : ℝ) (hK : 2 ≤ K) (eta : ℚ) (heta : 0 < eta)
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
      (min (1/4 : ℝ) (((sigma n eta/280)/8)/(44*(kap+120))))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop,
      let E := P1E0E1.deletionMask (N : ℝ)
      let w := (N : ℝ)^(nu*eps^2)
      let Q := jointSupport n N eta w E
      let rho := jointPresievedSigma n N eta w ((N : ℝ)^(nu*eps)) E
      |primeProductSignedError 1 N N Q rho (jointSingletonSmoothWeight 3 N trim)| ≤
        D*(N : ℝ)/Real.log (N : ℝ)^A := by
  let P := ⌈A⌉₊
  let R := ⌊(5/8 : ℝ)/(nu*eps^2)⌋₊
  have hTrim1 : trim < 1 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 4*(1+kap))).mp hreserve
    nlinarith
  obtain ⟨J,hJ,D₀,hD₀,hBoundary⟩ :=
    eventually_actual_joint_singleton_boundary_log_saving n P eta heta hnu heps he
  obtain ⟨D₁,hD₁,hBank⟩ := eventually_actual_singleton_marked_chart_bank_log_saving
    n R K J P hK hJ eta heta hnu heps he hkap hsmall htrim hreserve
    J₀ hJ₀ t khol RM RH lambda RE hClassical
  obtain ⟨D₂,hD₂,hPrime⟩ := eventually_actual_singleton_prime_chart_bank_return K P hTrim1
  refine ⟨D₂+D₁+D₀,by positivity,?_⟩
  filter_upwards [hBoundary,hBank,hPrime,eventually_ge_atTop (2:ℕ),eventually_one_le_nat_log]
    with N hBdN hBkN hPN hN hLog
  intro E w Q rho
  let M := P1E0E1.pairRegion
  let m := ⌈Real.log (N : ℝ)^J⌉₊
  let omega := nu*eps^2
  let cover := (certifiedWholeKeys n m R eta omega M).biUnion (rankedWholeModuli N eta omega)
  let U := Q.filter (fun q => q ∈ cover)
  let V := Q \ cover
  let S := U.filter (fun q => rho q ≠ 0)
  let W := jointSingletonSmoothWeight 3 N trim
  let B := Icc 1 (64*N)
  let H := originalChartHeight (N : ℝ)
  let r (q : ℕ) := (rho q : ℂ)
  let L := Real.log (N : ℝ)
  let X := ∑ j ∈ range H, ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
    finiteProductSignedError B U N r (singletonFourierBlockMass K N trim j o row)
  have hN' : 1 < N := by omega
  have hData (q : ℕ) (hq : q ∈ S) := actual_joint_arithmetic_support hN' heta hnu heps he
    (nativeMask M N) (mem_filter.mp hq).2
  have hMod (q : ℕ) (hq : q ∈ S) :
      0 < q ∧ (q : ℝ) ≤ (N : ℝ)^(153/256:ℝ) ∧ |rho q| ≤ 1 :=
    ⟨(hData q hq).1,(hData q hq).2.2.2.2.le,(hData q hq).2.2.2.1⟩
  have hAct (c : ℕ → ℂ) :
      finiteProductSignedError B S N r c = finiteProductSignedError B U N r c := by
    unfold finiteProductSignedError
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    have hz : rho q = 0 := not_ne_iff.mp (fun hh => hn (mem_filter.mpr ⟨hq,hh⟩))
    simp only [r,hz,Complex.ofReal_zero,zero_mul]
  have hPrimeKeep : primeProductSignedError 1 N N S rho W = primeProductSignedError 1 N N U rho W :=
    signed_zero_filter U rho _
  have hPr := hPN S rho hMod
  change ‖(primeProductSignedError 1 N N S rho W : ℂ) -
    ∑ j ∈ range H, ∑ o : Fin 3, ∑ row ∈ blockWords N (2*(o.val+1)),
      finiteProductSignedError B S N r (singletonFourierBlockMass K N trim j o row)‖ ≤
    D₂*(N : ℝ)/L^P at hPr
  simp_rw [hPrimeKeep,hAct] at hPr
  change ‖(primeProductSignedError 1 N N U rho W : ℂ)-X‖ ≤ _ at hPr
  have hBank' : ‖X‖ ≤ D₁*(N : ℝ)/L^P := hBkN
  have hBd : |primeProductSignedError 1 N N V rho W| ≤ D₀*(N : ℝ)/L^P := by
    have h := hBdN trim (fun _ => True) inferInstance
    simp only [filter_true] at h
    exact h
  have hCov : |primeProductSignedError 1 N N U rho W| ≤
      D₂*(N : ℝ)/L^P + D₁*(N : ℝ)/L^P := by
    have h := norm_add_le ((primeProductSignedError 1 N N U rho W : ℂ)-X) X
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (add_le_add hPr hBank')
  have hRest : Q.filter (fun q => q ∉ cover) = V := by
    ext q
    simp only [V,Finset.mem_filter,Finset.mem_sdiff]
  have hSplit : primeProductSignedError 1 N N Q rho W =
      primeProductSignedError 1 N N U rho W + primeProductSignedError 1 N N V rho W := by
    unfold primeProductSignedError
    rw [← hRest]
    exact (sum_filter_add_sum_filter_not Q (fun q => q ∈ cover) _).symm
  rw [hSplit]
  calc
    _ ≤ |primeProductSignedError 1 N N U rho W|+|primeProductSignedError 1 N N V rho W| := abs_add_le _ _
    _ ≤ (D₂*(N : ℝ)/L^P+D₁*(N : ℝ)/L^P)+D₀*(N : ℝ)/L^P := add_le_add hCov hBd
    _ = (D₂+D₁+D₀)*(N : ℝ)/L^P := by ring
    _ ≤ _ := by
      have hCeil : A ≤ (P : ℝ) := Nat.le_ceil A
      have hPow := Real.rpow_le_rpow_of_exponent_le hLog hCeil
      rw [Real.rpow_natCast] at hPow
      exact div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hLog) A) hPow

open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

/-- The original above-BV-cutoff term of the C singleton consumer.
The below-cutoff AP pool and sharp-to-smooth transfer are the existing
verified suppliers at the same physical moduli. -/
theorem eventually_actual_p1_signed_smooth_singleton_above_BV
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
      (min (1/4 : ℝ) (((sigma n eta/280)/8)/(44*(kap+120))))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, Even N →
      let E := P1E0E1.deletionMask (N : ℝ)
      let w := (N : ℝ)^(nu*eps^2)
      let Q := (jointSupport n N eta w E).filter (fun q => panModulusCutoff N L < q)
      let rho := jointPresievedSigma n N eta w ((N : ℝ)^(nu*eps)) E
      |primeProductSignedError 1 N N Q rho (jointSingletonSmoothWeight 3 N trim)| ≤
        D*(N : ℝ)/Real.log (N : ℝ)^3 := by
  obtain ⟨D,hD,hPP⟩ := eventually_actual_p1_signed_smooth_singleton_PP
    n K 3 hK eta heta hnu heps he hkap hsmall htrim hreserve J₀ hJ₀ t khol RM RH lambda RE hClassical
  obtain ⟨C,hC,hTransfer⟩ := eventually_joint_highAP_sub_smoothSingleton_logAccuracy 3 htrim
  obtain ⟨L,hL,D₀,hD₀,hBV⟩ := part3_chenQuotientPrimeAPError_pool_log_saving 3 (by norm_num)
  refine ⟨L,hL,D+C+D₀+C,by positivity,?_⟩
  filter_upwards [hPP,hTransfer,hBV,eventually_ge_atTop (2:ℕ)] with N hPPN hTrN hBVN hN
  intro hEven E w Q rho
  let F := jointSupport n N eta w E
  let cutoff := panModulusCutoff N L
  let W := jointSingletonSmoothWeight 3 N trim
  let Kq (q : ℕ) := chenQuotientPrimeAPError N (trueLogarithmicIntegral N) q
  let sharp (S : Finset ℕ) := ∑ q ∈ S, rho q*Kq q
  let smooth (S : Finset ℕ) := primeProductSignedError 1 N N S rho W
  let l := Real.log (N : ℝ)
  let V := F.filter (fun q => q ≤ cutoff)
  have hN' : 1 < N := by omega
  have hMod (q : ℕ) (hq : rho q ≠ 0) := actual_joint_arithmetic_support hN' heta hnu heps he E hq
  have hTransferHigh : |sharp Q - smooth Q| ≤ C*(N : ℝ)/l^3 :=
    hTrN hEven n eta heta nu eps hnu heps he E cutoff
  have hTransferFull : |sharp F - smooth F| ≤ C*(N : ℝ)/l^3 := by
    have hr := hTrN hEven n eta heta nu eps hnu heps he E 0
    let U := F.filter (fun q => 0 < q)
    change |sharp U - smooth U| ≤ _ at hr
    have hSharp : sharp U = sharp F := by
      apply sum_subset (filter_subset _ _)
      intro q hq hnot
      have hz : rho q = 0 := not_ne_iff.mp
        (fun h => hnot (mem_filter.mpr ⟨hq,(hMod q h).1⟩))
      rw [hz,zero_mul]
    have hSmooth : smooth U = smooth F := by
      unfold smooth primeProductSignedError
      apply sum_subset (filter_subset _ _)
      intro q hq hnot
      have hz : rho q = 0 := not_ne_iff.mp
        (fun h => hnot (mem_filter.mpr ⟨hq,(hMod q h).1⟩))
      rw [hz,zero_mul]
    rwa [hSharp,hSmooth] at hr
  have hBVLow : |sharp V| ≤ D₀*(N : ℝ)/l^3 := by
    let S := V.filter (fun q => rho q ≠ 0)
    let pool := (Icc 1 cutoff).filter (fun q => Nat.Coprime q N)
    have hSame : sharp S = sharp V := signed_zero_filter V rho Kq
    have hPool : S ⊆ pool := by
      intro q hq
      obtain ⟨hqV, hρ⟩ := mem_filter.mp hq
      have h := hMod q hρ
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,(mem_filter.mp hqV).2⟩,h.2.2.1⟩
    rw [← hSame]
    calc
      _ ≤ ∑ q ∈ S, |rho q*Kq q| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ S, |Kq q| := sum_le_sum fun q hq => by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hMod q (mem_filter.mp hq).2).2.2.2.1
      _ ≤ ∑ q ∈ pool, |Kq q| := sum_le_sum_of_subset_of_nonneg hPool (fun _ _ _ => by positivity)
      _ ≤ _ := by simpa only [pool,Kq,l,Real.rpow_ofNat] using hBVN cutoff le_rfl
  have hSplit : sharp V + sharp Q = sharp F := by
    simpa only [sharp,V,Q,F,E,cutoff,not_le] using
      sum_filter_add_sum_filter_not F (fun q => q ≤ cutoff) (fun q => rho q*Kq q)
  have hFull : |smooth F| ≤ D*(N : ℝ)/l^3 := by
    simpa only [Real.rpow_ofNat] using hPPN
  change |smooth Q| ≤ _
  calc
    _ ≤ |sharp Q - smooth Q| + |sharp Q| := by
      have h := abs_add_le (smooth Q-sharp Q) (sharp Q)
      rw [sub_add_cancel,abs_sub_comm (smooth Q) (sharp Q)] at h
      exact h
    _ ≤ C*(N : ℝ)/l^3 + (|sharp F-smooth F| + |smooth F| + |sharp V|) := by
      apply add_le_add hTransferHigh
      have h : sharp Q = (sharp F-smooth F)+smooth F-sharp V := by linarith only [hSplit]
      rw [h]
      have htri := abs_sub_le ((sharp F-smooth F)+smooth F) 0 (sharp V)
      simp only [sub_zero,zero_sub,abs_neg] at htri
      exact htri.trans (add_le_add (abs_add_le (sharp F-smooth F) (smooth F)) le_rfl)
    _ ≤ C*(N : ℝ)/l^3 + (C*(N : ℝ)/l^3+D*(N:ℝ)/l^3+D₀*(N:ℝ)/l^3) :=
      add_le_add le_rfl (add_le_add (add_le_add hTransferFull hFull) hBVLow)
    _ = _ := by
      change _ = (D+C+D₀+C)*(N:ℝ)/l^3
      ring


end
end ImbalancedChen.P5Z.OriginalJointPresievedCompiler
