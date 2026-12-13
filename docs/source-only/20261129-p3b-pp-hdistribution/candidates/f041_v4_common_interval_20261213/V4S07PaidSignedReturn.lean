import V4S07PaidFullCuspReturn
import V4S07PaidFullCuspPrice
import ImbalancedChen.P3BM001ActualSquareE2W4ClassicalPhysicalReturn
import ImbalancedChen.P3BM001ActualSquareE2W4SameExceptionalTest
import ImbalancedChen.P3BM001ActualSquareE2W4SignedPacketNormalization

/-! Supply the exceptional coefficient of the literal signed full-cusp
trace and discharge its test bound in the existing (24) consumer. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset MeasureTheory
open P3ActualSampledLatticeSourceOnly (testWeight)
open ActualPrescribedPositiveJ20261112 (exceptionalWeight)
open ActualOppositeBesselTransform20261112 (kTransform)
open scoped BigOperators ComplexConjugate ENNReal
open RegularPositiveMeasureExhaustion20261102 RegularCumulativeShellPayment20261102
open P3NativePeriod64SamplingSourceOnly (D4)
open ActualPoissonNormalizedFSourceOnly OriginalNonzeroCuspOneSource20261102
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open CommonIntervalFourier SpectralReturn25
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

set_option maxHeartbeats 1200000 in
theorem f041ActualFullCusp_packet_estimate_of_signed_trace_v4_paid_energy
    (J₀ : ℕ) (hJ : 2 ≤ J₀) :
    ∃ Cexc : ℝ, 0 < Cexc ∧
    ∀ {α : ℕ+ → Type*} [∀ z, MeasurableSpace (α z)]
    {ι : Type*} [Fintype ι]
    {B : ℕ} {σ κ c₀ ε : ℝ} (a : MediumAtom)
    (_ha : MediumAdmissible B σ κ c₀ a) (_hσ : 0 < σ) (_hκ : 0 ≤ κ) (_hε : 0 < ε)
    (j k d R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (p : F041W4Block)
    (Y Z η : ℝ) (r ν : ℕ) (negativeU negativeM : Bool) (l : D4 → ℤ)
    (_hj : j ∈ dyadicIndexCarrier (actualProductCap a))
    (_hk : k ∈ dyadicIndexCarrier (actualProductCap a))
    (_hd : 0 < d) (_hR1 : 0 < R1) (_hR2 : 0 < R2) (_hS1 : 0 < S1) (_hS2 : 0 < S2)
    (_hR1c : (R1:ℝ) ≤ 2*a.Q3) (_hR2c : (R2:ℝ) ≤ 2*a.Q3)
    (_hS1c : (S1:ℝ) ≤ 2*a.Q2) (_hS2c : (S2:ℝ) ≤ 2*a.Q2)
    (_hp : p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i)
    (_hRes : a.residue ≠ 0) (_hη : 0 ≤ η) (_hη' : η ≤ 1) (_hν : 0 < ν)
    (_hY : 0 < Y) (hZ : 0 < Z) (_hZ1 : 1 ≤ Z)
    (μ : ∀ z : ℕ+, Measure (α z)) (height : ∀ z : ℕ+, α z → ℝ)
    (Rone : ∀ z : ℕ+, α z → ℤ → ℂ)
    (Rinf : ∀ z : ℕ+, α z → ℕ → ℂ) (F : ∀ z : ℕ+, α z → ℂ)
    (Ctest KABL KN KM : ℝ) (_hCtest : 0 ≤ Ctest) (_hKABL : 0 ≤ KABL)
    (_hKN : 0 ≤ KN) (_hKM : 0 ≤ KM)
    (level : ι → ℕ+) (lambda : ι → ℝ)
    (_hlam : ∀ v, (975:ℝ)/4096 ≤ lambda v ∧ lambda v < 1/4)
    (REone : ι → ℤ → ℂ) (REinf : ι → ℕ → ℂ)
    (KEA KEN KEM : ℝ) (_hKEA : 0 ≤ KEA)
    (_hKEN : 0 ≤ KEN) (_hKEM : 0 ≤ KEM)
    (Creg Greg Gexc : ℝ) (_hGreg : 0 ≤ Greg) (_hGexc : 0 ≤ Gexc)
    (_htReg : Ctest ≤ Creg*testWeight J₀ (l 0))
    (_hmReg : (4*KABL*KN)*KM ≤ Greg*a.scale^(ε/8))
    (_hmExc : (6*KEA*KEN)*KEM ≤ Gexc*a.scale^(ε/8)),
    let M := κ+120
    let δ := min (1/4 : ℝ) ((ε/8)/(44*M))
    let H := actualSquareE2Cutoff a j k
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^r
    let A : ℝ := a.residue.natAbs
    let L := Y/(ν:ℝ)
    let Y₀ := ActualPoissonNormalizedFSourceOnly.spectralScale A P Y Z C
    let T₀ := A*P*Y/C^2
    let P₀ := P*C^4*Z/(A*P*Y+C^2*Z)
    let T := f041SignedDyadicBetaCarrier a k S1 i y H p Y Z negativeU
    let β := f041ActualBeta a k S1 i y p₁ t₀ H p
    let levels : Finset ℕ+ := T.attach.image (fun q => (⟨q.1.2, Nat.cast_pos.mp
      (hZ.trans_le (mem_filter.mp q.property).2.2.2.2.2.1)⟩ : ℕ+))

    let Lc := (⌈L⌉₊:ℝ)-1/2
    let Pc := P-1/2
    let markScale := a.residue.natAbs*ν
    let E := f041CoprimePacketFibre a T ν
    let Ez (z : ℕ+) := E.filter (fun q => q.2=z.val)
    let I := commonBlock (f041CommonPoissonCutoff D C (a.scale^η)) r
    let sgn : ℤ := (if negativeM then -1 else 1)*a.residue.sign*(if negativeU then -1 else 1)
    let mark (q : F041BetaKey) := if negativeM then -(a.residue*q.1) else a.residue*q.1
    let w (n : ℕ) := star (phase ((l 1:ℝ)/64*((n:ℝ)/P)))
    let Nrow (z : ℕ+) (v : α z) := ∑ q ∈ Ez z,
      β q * phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z)) *
        phase (-(mark q:ℝ)/(q.2:ℝ)) * Rone z v (mark q)
    let Mrow (z : ℕ+) (v : α z) := ∑ n ∈ I, w n*Rinf z v n

    let X₀ := 1+Z/L
    let geom (q : F041BetaKey) (n : ℕ) := ∑' c : ℕ,
      if hgate : 0 < c ∧ q.2.Coprime c then
        letI : NeZero c := ⟨hgate.1.ne'⟩
        ((1/((c:ℝ)*Real.sqrt (q.2:ℝ)):ℝ):ℂ) *
          spectralTest l Y₀ (spectralArgument 1 n (mark q).natAbs q.2 c) *
          cuspOneMatrixSum q.2 c hgate.2 (n:ℤ) (mark q)
      else 0
    let R (z : ℕ+) (q : F041BetaKey) (n : ℕ) (v : α z) :=
      F z v * Rone z v (mark q) * conj (Rinf z v n)
    let signedFE (opposite : Bool) (v : ι) :=
      if opposite then (8:ℂ)*kTransform ((tau (lambda v):ℂ)/2) (spectralTest l Y₀)
      else exceptionalWeight (spectralTest l Y₀) (tau (lambda v)/2)/
        (Real.cos (Real.pi*(tau (lambda v)/2)):ℂ)
    let Q (q : F041BetaKey) (n : ℕ) (v : ι) :=
      signedFE (decide (mark q < 0)) v * REone v (mark q) * conj (REinf v n)
    let improve := (C^2*Z)^((7:ℝ)/32)*(Y+Z)^(1-(7:ℝ)/32)*(P+Z)^(1-2*((7:ℝ)/32))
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
    let U (l : D4 → ℤ) := ((C*Real.sqrt Z : ℝ):ℂ) *
      ∑ q ∈ E, row l q
    let K := 2*((2*256^2*1540^2:ℝ)*Creg^2*Greg*(1+28*M/(ε/8))^2 +
      8*Cexc^2*Gexc*(2*(1+28*M/(ε/16))^2))
    ν ∈ f041CoprimePacketIndices a T →
    I.Nonempty →
    (∀ z ∈ levels,
      Measurable (height z) ∧
      AEStronglyMeasurable (fun v => F z v*Nrow z v*conj (Mrow z v)) (μ z) ∧
      (∀ V : ℝ, 1 ≤ V → MemLp (Nrow z) 2 ((μ z).restrict (spectralCut (height z) V))) ∧
      (∀ V : ℝ, 1 ≤ V → MemLp (Mrow z) 2 ((μ z).restrict (spectralCut (height z) V))) ∧
      (∀ V : ℝ, 1 ≤ V → ∀ J : Finset ℕ, ∀ b : ℕ → ℂ,
        markScale.Coprime z.val →
        (∀ n ∈ J, 0 < n ∧ n.Coprime markScale ∧ L ≤ (n:ℝ) ∧ (n:ℝ) < 2*L) →
        (∫ v in spectralCut (height z) V, ‖∑ n ∈ J,
          b n * phase (-((sgn*(markScale:ℤ)*(n:ℤ):ℤ):ℝ)/(z.val:ℝ)) *
            Rone z v (sgn*(markScale:ℤ)*(n:ℤ))‖^2 ∂μ z) ≤
        KABL*(markScale:ℝ)^((7:ℝ)/32) *
          (∫ v in spectralCut (height z) V, ‖∑ n ∈ J,
            b n * phase (-((sgn*(n:ℤ):ℤ):ℝ)/(z.val:ℝ)) *
              Rone z v (sgn*(n:ℤ))‖^2 ∂μ z)) ∧
      (∀ V : ℝ, 1 ≤ V → ∀ J : Finset ℕ, ∀ b : ℕ → ℂ,
        1/2 ≤ Lc → (∀ n ∈ J, (n:ℝ) ∈ Set.Ioc Lc (2*Lc)) →
        (∫ v in spectralCut (height z) V, ‖∑ n ∈ J, b n*Rone z v (sgn*(n:ℤ))‖^2 ∂μ z) ≤
          ((z.val:ℝ)*Lc*V)^δ*((V^2+Lc/(z.val:ℝ))*(KN*∑ n ∈ J, ‖b n‖^2))) ∧
      (∀ V : ℝ, 1 ≤ V → ∀ J : Finset ℕ, ∀ b : ℕ → ℂ,
        1/2 ≤ Pc → (∀ n ∈ J, (n:ℝ) ∈ Set.Ioc Pc (2*Pc)) →
        (∫ v in spectralCut (height z) V, ‖∑ n ∈ J, b n*Rinf z v n‖^2 ∂μ z) ≤
          ((z.val:ℝ)*Pc*V)^δ*((V^2+Pc/(z.val:ℝ))*(KM*∑ n ∈ J, ‖b n‖^2))) ∧
      (∀ v ∈ spectralCut (height z) (regularBase Y₀),
        ‖F z v‖ ≤ Ctest*(1+|Real.log Y₀|)/(1+Y₀)) ∧
      (∀ v, regularBase Y₀ ≤ |height z v| →
        ‖F z v‖ ≤ Ctest*(1/(|height z v|^2*Real.sqrt |height z v|)+Y₀/|height z v|^3))) →
    (∀ v, level v ∈ levels) →
    (∀ z ∈ (univ : Finset ι).image (fun v => (level v).val), ∀ I : Finset ℕ, ∀ b : ℕ → ℂ,
      markScale.Coprime z →
      (∀ n ∈ I, 0 < n ∧ n.Coprime markScale ∧ L ≤ (n:ℝ) ∧ (n:ℝ) < 2*L) →
      (∑ v ∈ univ.filter (fun v => (level v).val=z), X₀^(tau (lambda v)) *
        ‖∑ n ∈ I, b n * phase (-((sgn*(markScale:ℤ)*(n:ℤ):ℤ):ℝ)/(z:ℝ)) *
          REone v (sgn*(markScale:ℤ)*(n:ℤ))‖^2) ≤
      KEA*(markScale:ℝ)^((7:ℝ)/32) *
        (∑ v ∈ univ.filter (fun v => (level v).val=z), X₀^(tau (lambda v)) *
          ‖∑ n ∈ I, b n * phase (-((sgn*(n:ℤ):ℤ):ℝ)/(z:ℝ)) *
            REone v (sgn*(n:ℤ))‖^2)) →
    -- Pascadi Theorem A, endpoint-corrected classical interval, with
    -- the threshold max(1,z/Lc); its subpower constant is explicit.
    (∀ z ∈ (univ : Finset ι).image (fun v => (level v).val), ∀ I : Finset ℕ, ∀ b : ℕ → ℂ,
      1/2 ≤ Lc →
      (∀ n ∈ I, (n:ℝ) ∈ Set.Ioc Lc (2*Lc)) →
      (∑ v ∈ univ.filter (fun v => (level v).val=z),
        (max 1 ((z:ℝ)/Lc))^(tau (lambda v)) *
          ‖∑ n ∈ I, b n * REone v (sgn*(n:ℤ))‖^2) ≤
        KEN*(1+Lc/(z:ℝ))*(∑ n ∈ I, ‖b n‖^2)) →
    (weightedEnergy I (-(l 1:ℝ)/(64*P)) (spectralWeight A P Y Z C L)
      (fun v => tau (lambda v)) REinf ≤
        KEM*P*(P+Z)*(1+(P*(spectralWeight A P Y Z C L)/(P+Z)^2)^((7:ℝ)/32))) →
    -- Drappeau Lemmas 4.3, 4.5 at r=z, s=1 and trivial character,
    -- in the frozen manuscript's regular measure and exceptional convention.
    -- The local equality, rather than any packet estimate, is the input.
    (∀ z ∈ levels, ∀ q ∈ Ez z, ∀ n ∈ I,
      Integrable (R z q n) (μ z) ∧
        geom q n = (∫ v, R z q n v ∂μ z) +
          ∑ v ∈ univ.filter (fun v => level v=z), Q q n v) →
    ‖U l‖^2 ≤ (K*a.scale^(ε/4))*(testWeight J₀ (l 0))^2 *
      (P₀*(ordinary24 A Y P Z T₀ (7/32) ν+improve)*
        (Real.sqrt (∑ q ∈ E, ‖β q‖^2))^2) := by
  obtain ⟨Cexc,hCexc,hTest⟩ := f041ActualSignedExceptional_test_bound
  refine ⟨Cexc,hCexc,?_⟩
  intro α instα ι instι B σ κ c₀ ε a ha hσ hκ hε j k d R1 R2 S1 S2 i y p₁ t₀ p
    Y Z η r ν negativeU negativeM l hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp
    hRes hη hη' hν hY hZ hZ1 μ height Rone Rinf F Ctest KABL KN KM hCtest hKABL hKN hKM
    level lambda hlam REone REinf KEA KEN KEM hKEA hKEN hKEM Creg Greg Gexc hGreg hGexc
    htReg hmReg hmExc M δ H D C P A L Y₀ T₀ P₀ T β levels Lc Pc markScale E Ez I sgn mark w Nrow Mrow
    X₀ geom R signedFE Q improve row U K
    hνmem hOcc hInput hlev hEABL hEA hEJ hTrace
  let FE := signedFE (decide (sgn < 0))
  let CE := Cexc*testWeight J₀ (l 0)
  have hCE : 0 ≤ CE := by dsimp [CE,testWeight]; positivity
  have hY₀ : 0 < Y₀ := by
    dsimp only [Y₀,A,P,C,ActualPoissonNormalizedFSourceOnly.spectralScale]
    have hA : 0 < (a.residue.natAbs:ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr hRes
    positivity
  have hFE (v : ι) : ‖FE v‖ ≤ CE*(1+|Real.log Y₀|)/(1+Y₀)*(1+1/Y₀)^(tau (lambda v)) :=
    hTest J₀ hJ (decide (sgn < 0)) l hY₀ (hlam v).1
  have hTrace' (z : ℕ+) (hz : z ∈ levels) (q : F041BetaKey) (hq : q ∈ Ez z)
      (n : ℕ) (hn : n ∈ I) :
      Integrable (R z q n) (μ z) ∧
        geom q n = (∫ v, R z q n v ∂μ z) +
          ∑ v ∈ univ.filter (fun v => level v=z), FE v * REone v (mark q) * conj (REinf v n) := by
    have hnorm := f041ActualBeta_signedPacketNormalization a k S1 i y p₁ t₀ H p Y Z
      negativeU negativeM l hRes ν q hνmem (mem_filter.mp hq).1
    have hSign : (mark q).sign = sgn := hnorm.2.2.2.1
    have hneg : (mark q < 0) = (sgn < 0) := propext (by
      simp only [lt_iff_not_ge, ← hSign, Int.sign_nonneg_iff])
    have h := hTrace z hz q hq n hn
    simp only [Q, hneg] at h
    exact h
  let regPrice := (2*256^2*1540^2:ℝ)*Ctest^2*(4*KABL*KN)*KM*(1+28*M/(ε/8))^2*a.scale^(ε/8)
  let excPrice := 8*CE^2*(6*KEA*KEN)*KEM*(1+|Real.log Y₀|)^2
  have hRaw : ‖U l‖^2 ≤ 2*(regPrice+excPrice)*P₀*
      (ordinary24 A Y P Z T₀ (7/32) ν+improve)*(∑ q ∈ E, ‖β q‖^2) :=
    f041ActualFullCusp_packet_estimate_of_classical_inputs_v4_paid_energy a ha hσ hκ
      (show 0 < ε/8 by positivity) j k d R1 R2 S1 S2 i y p₁ t₀ p Y Z η r ν negativeU negativeM l
      hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη' hν hY hZ hZ1
      μ height Rone Rinf F Ctest KABL KN KM hCtest hKABL hKN hKM
      level lambda hlam REone REinf FE CE KEA KEN KEM hCE hKEA hKEN hKEM
      hνmem hOcc hInput hlev hFE hEABL hEA hEJ hTrace'
  have hPay := (f041ActualFullCusp_price_uniform_v4_paid_energy a ha hσ hκ hε
    J₀ j k d R1 R2 S1 S2 i y p₁ t₀ p Y Z η r ν negativeU (l 0)
    hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη' hZ1
    Ctest KABL KN KM CE KEA KEN KEM Creg Cexc Greg Gexc
    hCtest hCE (by positivity) (by positivity) hGreg hGexc htReg (le_refl _) hmReg hmExc).2 hOcc
  rw [mul_assoc (2*(regPrice+excPrice)) P₀] at hRaw
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  exact hRaw.trans hPay

#print axioms f041ActualFullCusp_packet_estimate_of_signed_trace_v4_paid_energy

end
end ImbalancedChen.Part3.M001
