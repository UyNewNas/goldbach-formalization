import ImbalancedChen.P3BM001ActualSquareE2W4FullCuspPrice

/-! Apply the two exact classical prices at ε/8 to the existing physical
return with its own Poisson cutoff, packet mass, and common interval. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier OriginalSmoothPoissonTail
open ActualPoissonNormalizedFSourceOnly OriginalNonzeroCuspOneSource20261102
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualWeightedSpectralBudgetSourceOnly
open P3ActualSampledLatticeSourceOnly (testWeight)
open SpectralReturn25
open scoped BigOperators
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

set_option maxHeartbeats 1200000 in
theorem f041ActualBeta_signedPoissonBlock_return_of_classical_prices
    (J₀ : ℕ) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hεcut : ε/4 ≤ (budgetOrder J₀ : ℝ))
    (Creg Cexc Greg Gexc : ℝ) (hGreg : 0 ≤ Greg) (hGexc : 0 ≤ Gexc) :
    let M := κ+120
    let K := 2*((2*256^2*1540^2:ℝ)*Creg^2*Greg*(1+28*M/(ε/8))^2 +
      256*Cexc^2*Gexc*(2*(1+28*M/(ε/16))^2)*(2+Real.log 5+9/(ε/32))^2)
    ∃ Kc x₀ : ℝ, 0 < Kc ∧ 1 ≤ x₀ ∧
      ∀ {B : ℕ} {σ c₀ : ℝ} (a : MediumAtom)
      (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ)
      (J k d R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
      (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a))
      (p : F041W4Block) (Y Z : ℝ) (j : ℕ) (negativeU negativeM : Bool)
      (_hj : J ∈ dyadicIndexCarrier (actualProductCap a))
      (_hk : k ∈ dyadicIndexCarrier (actualProductCap a))
      (_hd : 0 < d) (_hR1 : 0 < R1) (_hR2 : 0 < R2) (_hS1 : 0 < S1) (_hS2 : 0 < S2)
      (_hR1c : (R1:ℝ) ≤ 2*a.Q3) (_hR2c : (R2:ℝ) ≤ 2*a.Q3)
      (_hS1c : (S1:ℝ) ≤ 2*a.Q2) (_hS2c : (S2:ℝ) ≤ 2*a.Q2)
      (_hp : p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i)
      (_hRes : a.residue ≠ 0) (_hY : 0 < Y) (_hZ : 1 ≤ Z)
      (_hx : x₀ ≤ a.scale),
      let H := actualSquareE2Cutoff a J k
      let η := (ε/4) / (budgetOrder J₀ : ℝ)
      let X := a.scale ^ η
      let T := f041SignedDyadicBetaCarrier a k S1 i y H p Y Z negativeU
      let β := f041ActualBeta a k S1 i y p₁ t₀ H p
      let D : ℝ := 2^p.1
      let C : ℝ := 2^p.2.1
      let P : ℝ := 2^j
      let A : ℝ := a.residue.natAbs
      let I := commonBlock (f041CommonPoissonCutoff D C X) j
      let Y₀ := spectralScale A P Y Z C
      let T₀ := A*P*Y/C^2
      let P₀ := P*C^4*Z/(A*P*Y+C^2*Z)
      let Bν := fun ν => Real.sqrt (∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2)
      let Ball := Real.sqrt (∑ q ∈ T, ‖β q‖^2)
      let E := f041CoprimePacketIndices a T
      let improve := (C^2*Z)^(7/32:ℝ)*(Y+Z)^(1-7/32:ℝ)*(P+Z)^(1-2*(7/32:ℝ))
      let cost := eq24Cost A Y C P Z (7/32) E Bν Ball
      let row (l : D4 → ℤ) (q : F041BetaKey) := ∑ n ∈ I,
        let u : ℝ := q.1.natAbs
        let z : ℝ := q.2
        let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
        (β q * phase ((l 2 : ℝ) / 64 * (u / Y) + (l 3 : ℝ) / 64 * (z / Z)) *
          phase (-(h : ℝ) / z)) *
          phase ((l 1 : ℝ) / 64 * ((n : ℝ) / P)) *
          ∑' c : ℕ, if hgate : 0 < c ∧ q.2.Coprime c then
            letI : NeZero c := ⟨hgate.1.ne'⟩
            ((1 / ((c : ℝ) * Real.sqrt z) : ℝ) : ℂ) *
              spectralTest l Y₀ (spectralArgument 1 n h.natAbs z c) *
              cuspOneMatrixSum q.2 c hgate.2 (n : ℤ) h
          else 0
      let U (l : D4 → ℤ) (ν : ℕ) := ((C*Real.sqrt Z : ℝ):ℂ) *
        ∑ q ∈ f041CoprimePacketFibre a T ν, row l q
      let W := ∑ q ∈ T, β q * f041BetaKernelSignedPoissonBlock a p q X j negativeM
      I.Nonempty →
      (∀ l ν, ν ∈ E →
        ∃ Ctest KABL KN KM CE KEA KEN KEM : ℝ,
          let regScale := (4*KABL*KN)*KM
          let excScale := (6*KEA*KEN)*KEM
          let regPrice := (2*256^2*1540^2:ℝ)*Ctest^2*(4*KABL*KN)*KM*
            (1+28*M/(ε/8))^2*a.scale^(ε/8)
          let excPrice := 256*CE^2*(6*KEA*KEN)*KEM*
            (1+|Real.log Y₀|)^2*(2+Real.log (period j))^2
          0 ≤ Ctest ∧ 0 ≤ CE ∧ 0 ≤ regScale ∧ 0 ≤ excScale ∧
          Ctest ≤ Creg*testWeight J₀ (l 0) ∧ CE ≤ Cexc*testWeight J₀ (l 0) ∧
          regScale ≤ Greg*a.scale^(ε/8) ∧ excScale ≤ Gexc*a.scale^(ε/8) ∧
          ‖U l ν‖^2 ≤ 2*(regPrice+excPrice)*
            (P₀*(ordinary24 A Y P Z T₀ (7/32) ν+improve))*
              (∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2)) →
      ‖(C/D : ℝ) • W‖^2 ≤ (Kc*K*a.scale^ε) * cost ∧
      ‖W‖^2 ≤ (Kc*K*a.scale^ε) *
        eq25Cost A Y C D Z (7/32) E Bν Ball := by
  intro M K
  obtain ⟨Kc,x₀,hKc,hx₀,hphysical⟩ :=
    f041ActualBeta_signedPoissonBlock_return_physical J₀ hκ hε
  refine ⟨Kc,x₀,hKc,hx₀,?_⟩
  intro B σ c₀ a ha hσ J k d R1 R2 S1 S2 i y p₁ t₀ p Y Z j negativeU negativeM
    hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hY hZ hx
    H η X T β D C P A I Y₀ T₀ P₀ Bν Ball E improve cost row U W hOcc hClassical
  have horder : 0 < (budgetOrder J₀ : ℝ) := by
    exact_mod_cast (show 0 < budgetOrder J₀ by unfold budgetOrder; omega)
  have hη : 0 ≤ η := div_nonneg (by positivity) horder.le
  have hη' : η ≤ 1 := (div_le_iff₀ horder).2 (by simpa only [one_mul] using hεcut)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  apply hphysical a ha hσ J k d R1 R2 S1 S2 i y p₁ t₀ p Y Z K j negativeU negativeM
    hj hk hd hS1 hS1c hp hRes hY (zero_lt_one.trans_le hZ) hx hK hOcc
  intro l ν hν
  obtain ⟨Ctest,KABL,KN,KM,CE,KEA,KEN,KEM,
    hCtest,hCE,hReg,hExc,htReg,htExc,hmReg,hmExc,hRaw⟩ := hClassical l ν hν
  have hPay := (f041ActualFullCusp_price_uniform a ha hσ hκ hε
    J₀ J k d R1 R2 S1 S2 i y p₁ t₀ p Y Z η j ν negativeU (l 0)
    hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη' hZ
    Ctest KABL KN KM CE KEA KEN KEM Creg Cexc Greg Gexc
    hCtest hCE hReg hExc hGreg hGexc htReg htExc hmReg hmExc).2 hOcc
  have hBν : (Bν ν)^2 = ∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  change ‖U l ν‖^2 ≤ (K*a.scale^(ε/4))*(testWeight J₀ (l 0))^2*
    (P₀*(ordinary24 A Y P Z T₀ (7/32) ν+improve)*(Bν ν)^2)
  rw [hBν]
  exact hRaw.trans hPay

end
end ImbalancedChen.Part3.M001
