import ImbalancedChen.P3BM001ActualSquareE2W4MarkedRegularLevelReturn
import V4S07PaidABLReturn
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullCusp

/-! F041 V4 S07: the full-cusp trace assembly consumes the already-paid
actual common Poisson window; regular and signed trace terms are unchanged.
Exact application of the signed local classical trace identity to
the actual full-cusp packet. The existing regular and exceptional bounds
are consumed, not restated as new estimate assumptions. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open RegularPositiveMeasureExhaustion20261102 RegularCumulativeShellPayment20261102
open P3NativePeriod64SamplingSourceOnly (D4)
open ActualPoissonNormalizedFSourceOnly OriginalNonzeroCuspOneSource20261102
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open CommonIntervalFourier SpectralReturn25
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

set_option maxHeartbeats 2000000 in
theorem f041ActualFullCusp_packet_estimate_of_classical_inputs_v4_paid_energy
    {α : ℕ+ → Type*} [∀ z, MeasurableSpace (α z)]
    {ι : Type*} [Fintype ι]
    {B : ℕ} {σ κ c₀ ε : ℝ} (a : MediumAtom)
    (ha : MediumAdmissible B σ κ c₀ a) (hσ : 0 < σ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (j k d R1 R2 S1 S2 : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ)
    (p₁ : ℕ × ℕ) (t₀ : ZMod (f041FourierPeriod a)) (p : F041W4Block)
    (Y Z η : ℝ) (r ν : ℕ) (negativeU negativeM : Bool) (l : D4 → ℤ)
    (hj : j ∈ dyadicIndexCarrier (actualProductCap a))
    (hk : k ∈ dyadicIndexCarrier (actualProductCap a))
    (hd : 0 < d) (hR1 : 0 < R1) (hR2 : 0 < R2) (hS1 : 0 < S1) (hS2 : 0 < S2)
    (hR1c : (R1:ℝ) ≤ 2*a.Q3) (hR2c : (R2:ℝ) ≤ 2*a.Q3)
    (hS1c : (S1:ℝ) ≤ 2*a.Q2) (hS2c : (S2:ℝ) ≤ 2*a.Q2)
    (hp : p ∈ f041W4RectangularOccupiedBlocks a d R1 R2 S2 i)
    (hRes : a.residue ≠ 0) (hη : 0 ≤ η) (hη' : η ≤ 1) (hν : 0 < ν)
    (hY : 0 < Y) (hZ : 0 < Z) (hZ1 : 1 ≤ Z)
    (μ : ∀ z : ℕ+, Measure (α z)) (height : ∀ z : ℕ+, α z → ℝ)
    (Rone : ∀ z : ℕ+, α z → ℤ → ℂ)
    (Rinf : ∀ z : ℕ+, α z → ℕ → ℂ) (F : ∀ z : ℕ+, α z → ℂ)
    (Ctest KABL KN KM : ℝ) (hCtest : 0 ≤ Ctest) (hKABL : 0 ≤ KABL)
    (hKN : 0 ≤ KN) (hKM : 0 ≤ KM)
    (level : ι → ℕ+) (lambda : ι → ℝ)
    (hlam : ∀ v, (975:ℝ)/4096 ≤ lambda v ∧ lambda v < 1/4)
    (REone : ι → ℤ → ℂ) (REinf : ι → ℕ → ℂ) (FE : ι → ℂ)
    (CE KEA KEN KEM : ℝ) (hCE : 0 ≤ CE) (hKEA : 0 ≤ KEA)
    (hKEN : 0 ≤ KEN) (hKEM : 0 ≤ KEM) :
    let M := κ+120
    let δ := min (1/4 : ℝ) (ε/(44*M))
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

    let _G (z : ℕ+) := ∫ v, F z v*Nrow z v*conj (Mrow z v) ∂μ z
    let X₀ := 1+Z/L
    let ω := -(l 1:ℝ)/(64*P)
    let _NE (v : ι) := ∑ q ∈ Ez (level v),
      β q * phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z)) *
        phase (-(mark q:ℝ)/(q.2:ℝ)) * REone v (mark q)
    let _ME (v : ι) := ∑ n ∈ I, phaseAt ω n*REinf v n
    let amp (q : F041BetaKey) := β q *
      phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z)) *
        phase (-(mark q:ℝ)/(q.2:ℝ))
    let mphase (n : ℕ) := phase ((l 1:ℝ)/64*((n:ℝ)/P))
    let geom (q : F041BetaKey) (n : ℕ) := ∑' c : ℕ,
      if hgate : 0 < c ∧ q.2.Coprime c then
        letI : NeZero c := ⟨hgate.1.ne'⟩
        ((1/((c:ℝ)*Real.sqrt (q.2:ℝ)):ℝ):ℂ) *
          spectralTest l Y₀ (spectralArgument 1 n (mark q).natAbs q.2 c) *
          cuspOneMatrixSum q.2 c hgate.2 (n:ℤ) (mark q)
      else 0
    let R (z : ℕ+) (q : F041BetaKey) (n : ℕ) (v : α z) :=
      F z v * Rone z v (mark q) * conj (Rinf z v n)
    let Q (q : F041BetaKey) (n : ℕ) (v : ι) :=
      FE v * REone v (mark q) * conj (REinf v n)
    let regPrice := (2*256^2*1540^2:ℝ)*Ctest^2*(4*KABL*KN)*KM*(1+28*M/ε)^2*a.scale^ε
    let excPrice := 8*CE^2*(6*KEA*KEN)*KEM*(1+|Real.log Y₀|)^2
    let improve := (C^2*Z)^((7:ℝ)/32)*(Y+Z)^(1-(7:ℝ)/32)*(P+Z)^(1-2*((7:ℝ)/32))
    let U := ((C*Real.sqrt Z:ℝ):ℂ)*
      ∑ q ∈ E, ∑ n ∈ I, amp q*mphase n*geom q n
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
    (∀ v, ‖FE v‖ ≤ CE*(1+|Real.log Y₀|)/(1+Y₀)*(1+1/Y₀)^(tau (lambda v))) →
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
    (weightedEnergy I ω (spectralWeight A P Y Z C L)
      (fun v => tau (lambda v)) REinf ≤
        KEM*P*(P+Z)*(1+(P*(spectralWeight A P Y Z C L)/(P+Z)^2)^((7:ℝ)/32))) →
    -- Drappeau Lemmas 4.3, 4.5 at r=z, s=1 and trivial character,
    -- in the frozen manuscript's regular measure and exceptional convention.
    -- The local equality, rather than any packet estimate, is the input.
    (∀ z ∈ levels, ∀ q ∈ Ez z, ∀ n ∈ I,
      Integrable (R z q n) (μ z) ∧
        geom q n = (∫ v, R z q n v ∂μ z) +
          ∑ v ∈ univ.filter (fun v => level v=z), Q q n v) →
    ‖U‖^2 ≤ 2*(regPrice+excPrice)*P₀*
      (ordinary24 A Y P Z T₀ (7/32) ν+improve)*(∑ q ∈ E, ‖β q‖^2) := by
  intro M δ H D C P A L Y₀ T₀ P₀ T β levels Lc Pc markScale E Ez I sgn mark w Nrow Mrow G
    X₀ ω NE ME amp mphase geom R Q regPrice excPrice improve U
    hνmem hOcc hInput hlev hFE hEABL hEA hEJ hTrace
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hL : 0 ≤ L := div_nonneg hY.le (Nat.cast_nonneg _)
  have hT₀ : 0 ≤ T₀ := div_nonneg (mul_nonneg (mul_nonneg hA hP.le) hY.le) (sq_nonneg _)
  have hP₀ : 0 ≤ P₀ := by dsimp [P₀]; positivity
  have hOrd : 0 ≤ ordinary24 A Y P Z T₀ (7/32) ν := by
    unfold ordinary24
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) _)
      (add_nonneg (add_nonneg hL hZ.le) hT₀)) (add_nonneg (add_nonneg hP.le hZ.le) hT₀)
  have hImp : 0 ≤ improve := by dsimp [improve]; positivity
  have hmass : 0 ≤ ∑ q ∈ E, ‖β q‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hregPrice : 0 ≤ regPrice := by
    have hx0 : 0 ≤ a.scale := mul_nonneg (zero_le_one.trans ha.1) (zero_le_one.trans ha.2.1)
    dsimp [regPrice]
    positivity
  have hexcPrice : 0 ≤ excPrice := by dsimp [excPrice]; positivity
  have hreg := (f041ActualMarkedRegular_level_return_of_ABL_LS
    a ha hσ hκ hε j k d R1 R2 S1 S2 i y p₁ t₀ p Y Z η r ν negativeU negativeM l
    hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη' hν hY hZ
    μ height Rone Rinf F Ctest KABL KN KM hCtest hKABL hKN hKM hνmem hOcc hInput).2
  change ‖((C*Real.sqrt Z:ℝ):ℂ)*(∑ z ∈ levels, G z)‖^2 ≤
    regPrice*P₀*ordinary24 A Y P Z T₀ (7/32) ν*(∑ q ∈ E, ‖β q‖^2) at hreg
  have hlevel (z : ℕ+) (hz : z ∈ levels) : Z ≤ (z.val:ℝ) ∧ (z.val:ℝ)<2*Z := by
    obtain ⟨q,hq,hzq⟩ := mem_image.mp hz
    have hval : q.1.2 = z.val := congrArg PNat.val hzq
    have hq' := (mem_filter.mp q.property).2
    rw [← hval]
    exact ⟨hq'.2.2.2.2.1,hq'.2.2.2.2.2.1⟩
  have hEL (v : ι) : ((level v).val:ℝ) ∈ Set.Icc Z (2*Z) :=
    ⟨(hlevel _ (hlev v)).1,(hlevel _ (hlev v)).2.le⟩
  have hexc := f041ActualExceptional_packet_return_of_ABL_A_v4_paid_energy
    a k S1 i y p₁ t₀ H p Y Z (a.scale^η) r ν negativeU negativeM l
    hRes hY hZ1 hν (fun v => (level v).val) lambda hEL hlam
    REone REinf FE CE KEA KEN KEM hCE hKEA hKEN hKEM
    hνmem hFE hEABL hEA hEJ
  change ‖((C*Real.sqrt Z:ℝ):ℂ)*(∑ v, FE v*NE v*conj (ME v))‖^2 ≤
    excPrice*P₀*(ordinary24 A Y P Z T₀ (7/32) ν+improve)*(∑ q ∈ E, ‖β q‖^2) at hexc
  have hw (n : ℕ) : conj (w n) = mphase n := by simp [w,mphase]
  have hwE (n : ℕ) : conj (phaseAt ω n) = mphase n := by
    dsimp only [ω,mphase,phaseAt,P3Period64NativeReconstructionSourceOnly.e]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    push_cast
    ring
  have hN (z : ℕ+) (v : α z) : Nrow z v = ∑ q ∈ Ez z, amp q*Rone z v (mark q) := rfl
  have hNE (v : ι) : NE v = ∑ q ∈ Ez (level v), amp q*REone v (mark q) := rfl
  have hG (z : ℕ+) (hz : z ∈ levels) :
      ∑ q ∈ Ez z, ∑ n ∈ I, amp q*mphase n*(∫ v, R z q n v ∂μ z) = G z := by
    have hi (q : F041BetaKey) (hq : q ∈ Ez z) (n : ℕ) (hn : n ∈ I) :
      Integrable (fun v => (amp q*mphase n)*R z q n v) (μ z) :=
      (hTrace z hz q hq n hn).1.const_mul _
    calc
      _ = ∑ q ∈ Ez z, ∫ v, ∑ n ∈ I, (amp q*mphase n)*R z q n v ∂μ z := by
        apply sum_congr rfl
        intro q hq
        rw [integral_finsetSum I (hi q hq)]
        simp only [integral_const_mul]
      _ = ∫ v, ∑ q ∈ Ez z, ∑ n ∈ I, (amp q*mphase n)*R z q n v ∂μ z :=
        (integral_finsetSum (Ez z) (fun q hq => integrable_finsetSum I (hi q hq))).symm
      _ = G z := by
        dsimp only [G]
        apply integral_congr_ae
        filter_upwards [] with v
        rw [hN]
        simp only [Mrow,map_sum,map_mul,hw,R,mul_sum,sum_mul]
        rw [sum_comm (s := Ez z) (t := I)]
        apply sum_congr rfl
        intro q hq
        apply sum_congr rfl
        intro n hn
        ring
  have hElevel (z : ℕ+) :
      ∑ q ∈ Ez z, ∑ n ∈ I, amp q*mphase n*(∑ v ∈ univ.filter (fun v => level v=z), Q q n v) =
      ∑ v ∈ univ.filter (fun v => level v=z), FE v*NE v*conj (ME v) := by
    calc
      _ = ∑ q ∈ Ez z, ∑ v ∈ univ.filter (fun v => level v=z),
          ∑ n ∈ I, amp q*mphase n*Q q n v := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro q _
        exact sum_comm
      _ = ∑ v ∈ univ.filter (fun v => level v=z), ∑ q ∈ Ez z,
          ∑ n ∈ I, amp q*mphase n*Q q n v := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro v hv
        have hvz := (mem_filter.mp hv).2
        rw [hNE,hvz]
        simp only [ME,map_sum,map_mul,hwE,mul_sum,sum_mul,Q]
        rw [sum_comm (s := Ez z) (t := I)]
        apply sum_congr rfl
        intro q hq
        apply sum_congr rfl
        intro n hn
        ring
  have hAt (z : ℕ+) (hz : z ∈ levels) :
      (∑ q ∈ Ez z, ∑ n ∈ I, amp q*mphase n*geom q n) =
      G z + ∑ v ∈ univ.filter (fun v => level v=z), FE v*NE v*conj (ME v) := by
    calc
      _ = ∑ q ∈ Ez z, ∑ n ∈ I,
        (amp q*mphase n*(∫ v, R z q n v ∂μ z)+
        amp q*mphase n*(∑ v ∈ univ.filter (fun v => level v=z), Q q n v)) := by
          apply sum_congr rfl
          intro q hq
          apply sum_congr rfl
          intro n hn
          rw [(hTrace z hz q hq n hn).2,mul_add]
      _ = _ := by simp only [sum_add_distrib,hG z hz,hElevel z]
  have hPartition :
      (∑ z ∈ levels, ∑ q ∈ Ez z, ∑ n ∈ I, amp q*mphase n*geom q n) =
      ∑ q ∈ E, ∑ n ∈ I, amp q*mphase n*geom q n := by
    simp only [Ez,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    have hqt := (mem_filter.mp hq).1
    let z : ℕ+ := ⟨q.2,Nat.cast_pos.mp (hZ.trans_le (mem_filter.mp hqt).2.2.2.2.2.1)⟩
    have hz : z ∈ levels := mem_image.mpr ⟨⟨q,hqt⟩,mem_attach _ _,Subtype.ext rfl⟩
    rw [sum_eq_single_of_mem z hz]
    · simp [z]
    · intro v hv hne
      exact if_neg (fun h => hne (Subtype.ext h.symm))
  have hESum :
      (∑ z ∈ levels, ∑ v ∈ univ.filter (fun v => level v=z), FE v*NE v*conj (ME v)) =
      ∑ v, FE v*NE v*conj (ME v) := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    rw [sum_eq_single_of_mem (level v) (hlev v)]
    · simp
    · intro z hz hne
      exact if_neg (fun h => hne h.symm)
  have hIdentity :
      U = ((C*Real.sqrt Z:ℝ):ℂ)*(∑ z ∈ levels,G z) +
        ((C*Real.sqrt Z:ℝ):ℂ)*(∑ v, FE v*NE v*conj (ME v)) := by
    dsimp only [U]
    rw [← hPartition]
    rw [sum_congr rfl hAt,sum_add_distrib,hESum,mul_add]
  let Bsq := ∑ q ∈ E, ‖β q‖^2
  let O := ordinary24 A Y P Z T₀ (7/32) ν
  let Areg := ((C*Real.sqrt Z:ℝ):ℂ)*(∑ z ∈ levels,G z)
  let Aexc := ((C*Real.sqrt Z:ℝ):ℂ)*(∑ v, FE v*NE v*conj (ME v))
  have hreg' : ‖Areg‖^2 ≤ regPrice*P₀*(O+improve)*Bsq := by
    exact hreg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hImp) (mul_nonneg hregPrice hP₀)) hmass)
  change ‖Aexc‖^2 ≤ excPrice*P₀*(O+improve)*Bsq at hexc
  rw [hIdentity]
  change ‖Areg+Aexc‖^2 ≤ _
  calc
    _ ≤ (‖Areg‖+‖Aexc‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2*(‖Areg‖^2+‖Aexc‖^2) := by nlinarith [sq_nonneg (‖Areg‖-‖Aexc‖)]
    _ ≤ 2*(regPrice*P₀*(O+improve)*Bsq+excPrice*P₀*(O+improve)*Bsq) :=
      mul_le_mul_of_nonneg_left (add_le_add hreg' hexc) (by norm_num)
    _ = _ := by dsimp [Bsq,O]; ring

#print axioms f041ActualFullCusp_packet_estimate_of_classical_inputs_v4_paid_energy

end
end ImbalancedChen.Part3.M001
