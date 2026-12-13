import V4S07PaidSignedReturn
import ImbalancedChen.P3BM001ActualSquareE2W4RegularFiniteLoss

/-! V4 S07: CJ is the already-paid uniform exceptional constant, not the raw
Theorem J constant. All three original native scale caps and δ are unchanged.
 Pay the native classical scale factors on the nonzero support of the same signed full-cusp packet. -/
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

set_option maxHeartbeats 1800000 in
theorem f041ActualFullCusp_packet_estimate_of_native_classical_losses_v4_paid_energy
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
    (Ctest : ℝ) (_hCtest : 0 ≤ Ctest)
    (level : ι → ℕ+) (lambda : ι → ℝ)
    (_hlam : ∀ v, (975:ℝ)/4096 ≤ lambda v ∧ lambda v < 1/4)
    (REone : ι → ℤ → ℂ) (REinf : ι → ℕ → ℂ)
    (Creg CR CE CA CJ DN DM : ℝ)
    (_hCR : 0 ≤ CR) (_hCE : 0 ≤ CE) (_hCA : 0 ≤ CA) (_hCJ : 0 ≤ CJ)
    (_hDN : 0 ≤ DN) (_hDM : 0 ≤ DM)
    (_htReg : Ctest ≤ Creg*testWeight J₀ (l 0)),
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
    -- Native squared prices. Every actual level is below 2*Z.
    let KABL := CR*(2*Z*(markScale:ℝ))^δ
    let KEA := CE*(2*Z*(markScale:ℝ))^δ
    let KEN := CA*(2*Z*Lc)^δ
    let KEM := CJ*(Z*P)^δ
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
    let Greg := (4*CR*DN)*DM
    let Gexc := (6*CE*CA)*CJ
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
          ((z.val:ℝ)*Lc*V)^δ*((V^2+Lc/(z.val:ℝ))*(DN*∑ n ∈ J, ‖b n‖^2))) ∧
      (∀ V : ℝ, 1 ≤ V → ∀ J : Finset ℕ, ∀ b : ℕ → ℂ,
        1/2 ≤ Pc → (∀ n ∈ J, (n:ℝ) ∈ Set.Ioc Pc (2*Pc)) →
        (∫ v in spectralCut (height z) V, ‖∑ n ∈ J, b n*Rinf z v n‖^2 ∂μ z) ≤
          ((z.val:ℝ)*Pc*V)^δ*((V^2+Pc/(z.val:ℝ))*(DM*∑ n ∈ J, ‖b n‖^2))) ∧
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
  obtain ⟨Cexc,hCexc,hPacket⟩ := f041ActualFullCusp_packet_estimate_of_signed_trace_v4_paid_energy J₀ hJ
  refine ⟨Cexc,hCexc,?_⟩
  intro α instα ι instι B σ κ c₀ ε a ha hσ hκ hε j k d R1 R2 S1 S2 i y p₁ t₀ p
    Y Z η r ν negativeU negativeM l hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp
    hRes hη hη' hν hY hZ hZ1 μ height Rone Rinf F Ctest hCtest
    level lambda hlam REone REinf Creg CR CE CA CJ DN DM
    hCR hCE hCA hCJ hDN hDM htReg M δ H D C P A L Y₀ T₀ P₀ T β levels Lc Pc markScale
    KABL KEA KEN KEM E Ez I sgn mark w Nrow Mrow X₀ geom R signedFE Q improve row U
    Greg Gexc K hνmem hOcc
    hInput hlev hEABL hEA hEJ hTrace
  by_cases hActive : ∃ q ∈ E, β q ≠ 0
  · obtain ⟨q,hq,hβ⟩ := hActive
    have hqT : q ∈ T := (mem_filter.mp hq).1
    obtain ⟨hx2,hA,hAc,hP,hC,hYlo,hZlo,hYc,hZc,hPc,hCc⟩ :=
      f041ActualSpectralBlock_native_scale_caps a ha hσ j k d R1 R2 S1 S2 i y p₁ t₀ p
        Y Z η r negativeU hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη'
        hOcc q hqT hβ
    let x := a.scale
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hM0 : 0 < M := by dsimp only [M]; linarith
    have hδ0 : 0 ≤ δ := le_min (by norm_num) (by positivity)
    have hδbudget : 3*M*δ ≤ ε/8 := by
      have h := (le_div_iff₀ (show 0 < 44*M by positivity)).mp
        (min_le_right (1/4:ℝ) ((ε/8)/(44*M)))
      have h' : 0 ≤ M*δ := mul_nonneg hM0.le hδ0
      change _ ≤ ε/8
      nlinarith only [h,h']
    have hνq : (ν:ℝ) ≤ (q.1.natAbs:ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (mem_filter.mp hqT).2.1)
        (mem_filter.mp hq).2.1
    have hνc : (ν:ℝ) ≤ x^32 := by
      calc
        _ ≤ (q.1.natAbs:ℝ) := hνq
        _ ≤ 2*Y := (mem_filter.mp hqT).2.2.2.2.1.le
        _ ≤ x*x^31 := mul_le_mul hx2 hYc hY.le hx0.le
        _ = _ := by ring
    have hZ2 : 2*Z ≤ x^7 := by
      calc
        _ ≤ x*x^6 := mul_le_mul hx2 hZc hZ.le hx0.le
        _ = _ := by ring
    have hL0 : 0 ≤ L := div_nonneg hY.le (Nat.cast_nonneg _)
    have hLcap : L ≤ Y := div_le_self hY.le (by exact_mod_cast hν)
    have hLc0 : 0 ≤ Lc := by
      have h := Nat.le_ceil L
      have hLpos : 0 < L := div_pos hY (by exact_mod_cast hν)
      have hceil : (1:ℝ) ≤ (⌈L⌉₊:ℝ) := by
        exact_mod_cast (Nat.ceil_pos.mpr hLpos)
      dsimp only [Lc]
      linarith
    have hLcc : Lc ≤ x^32 := by
      have hceil := Nat.ceil_lt_add_one hL0
      have h1 : 1 ≤ x^31 := one_le_pow₀ hx1
      calc
        Lc ≤ Y+1 := by dsimp only [Lc]; linarith
        _ ≤ x^31+x^31 := add_le_add hYc h1
        _ = 2*x^31 := by ring
        _ ≤ x*x^31 := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hx0.le 31)
        _ = _ := by ring
    have hablScale : 2*Z*(markScale:ℝ) ≤ x^M := by
      calc
        _ = (2*Z)*(A*(ν:ℝ)) := by dsimp only [markScale,A]; norm_cast
        _ ≤ x^7*(x^(1+κ)*x^32) := mul_le_mul hZ2
          (mul_le_mul hAc hνc (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _))
          (by positivity) (by positivity)
        _ = x^(κ+40) := by
          rw [← Real.rpow_natCast x 7, ← Real.rpow_natCast x 32,
            ← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 1
          push_cast
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [M]; linarith)
    have haScale : 2*Z*Lc ≤ x^M := by
      calc
        _ ≤ x^7*x^32 := mul_le_mul hZ2 hLcc hLc0 (by positivity)
        _ = x^39 := by ring
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [M]; linarith)
    have hjScale : Z*P ≤ x^M := by
      calc
        _ ≤ x^6*x^9 := mul_le_mul hZc hPc (by linarith) (by positivity)
        _ = x^15 := by ring
        _ ≤ _ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [M]; linarith)
    let Qx := x^(M*δ)
    have hQ (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ x^M) : u^δ ≤ Qx := by
      dsimp only [Qx]
      rw [Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow hu0 hu hδ0
    have hQ0 : 0 ≤ Qx := Real.rpow_nonneg hx0.le _
    have hQ1 : 1 ≤ Qx := Real.one_le_rpow hx1 (by positivity)
    have hQ3 : Qx^3 ≤ x^(ε/8) := by
      dsimp only [Qx]
      rw [← Real.rpow_mul_natCast hx0.le]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      push_cast
      linarith only [hδbudget]
    have hKABL : 0 ≤ KABL := by dsimp only [KABL]; positivity
    have hKEA : 0 ≤ KEA := by dsimp only [KEA]; positivity
    have hKEN : 0 ≤ KEN := by dsimp only [KEN]; positivity
    have hKEM : 0 ≤ KEM := by dsimp only [KEM]; positivity
    have hR' : KABL ≤ CR*Qx :=
      mul_le_mul_of_nonneg_left (hQ _ (by positivity) hablScale) hCR
    have hE' : KEA ≤ CE*Qx :=
      mul_le_mul_of_nonneg_left (hQ _ (by positivity) hablScale) hCE
    have hA' : KEN ≤ CA*Qx :=
      mul_le_mul_of_nonneg_left (hQ _ (by positivity) haScale) hCA
    have hJ' : KEM ≤ CJ*Qx :=
      mul_le_mul_of_nonneg_left (hQ _ (by positivity) hjScale) hCJ
    have hGreg : 0 ≤ Greg := by dsimp only [Greg]; positivity
    have hGexc : 0 ≤ Gexc := by dsimp only [Gexc]; positivity
    have hmReg : (4*KABL*DN)*DM ≤ Greg*x^(ε/8) := by
      calc
        _ ≤ (4*(CR*Qx)*DN)*DM :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR' (by norm_num)) hDN) hDM
        _ = Greg*Qx := by dsimp only [Greg]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((le_self_pow₀ hQ1 (by decide : 3 ≠ 0)).trans hQ3) hGreg
    have hmExc : (6*KEA*KEN)*KEM ≤ Gexc*x^(ε/8) := by
      calc
        _ ≤ (6*(CE*Qx)*(CA*Qx))*(CJ*Qx) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hE' (by norm_num))
            hA' hKEN (by positivity)) hJ' hKEM (by positivity)
        _ = Gexc*Qx^3 := by dsimp only [Gexc]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQ3 hGexc
    exact hPacket a ha hσ hκ hε j k d R1 R2 S1 S2 i y p₁ t₀ p Y Z η r ν negativeU negativeM l
      hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη' hν hY hZ hZ1
      μ height Rone Rinf F Ctest KABL DN DM hCtest hKABL hDN hDM
      level lambda hlam REone REinf KEA KEN KEM hKEA hKEN hKEM Creg Greg Gexc hGreg hGexc
      htReg hmReg hmExc hνmem hOcc hInput hlev hEABL hEA hEJ hTrace
  · have hzero (q : F041BetaKey) (hq : q ∈ E) : β q = 0 := by
      by_contra h
      exact hActive ⟨q,hq,h⟩
    have hU : U l = 0 := by
      dsimp only [U,row]
      rw [sum_eq_zero (fun q hq => sum_eq_zero (fun n _ => by simp [hzero q hq])), mul_zero]
    have hB : (∑ q ∈ E, ‖β q‖^2) = 0 :=
      sum_eq_zero fun q hq => by simp [hzero q hq]
    simp [hU,hB]

#print axioms f041ActualFullCusp_packet_estimate_of_native_classical_losses_v4_paid_energy

end
end ImbalancedChen.Part3.M001
