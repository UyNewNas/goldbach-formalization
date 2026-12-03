import ImbalancedChen.P3BM001ActualSquareE2W4MarkedRegular
import ImbalancedChen.P3BM001ActualSquareE2W4RegularLevelReturn
import Batteries.Tactic.OpenPrivate

/-! F041: apply the verified marked fixed-level estimate at every
actual level of the coprime packet, using the existing physical loss
and regular return scale. The conclusion bounds the complex summed
spectral contribution with exactly ordinary24, before geometric return.
The same classical complete spectral measure is required in all inputs. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open RegularPositiveMeasureExhaustion20261102
open RegularCumulativeShellPayment20261102
open P3NativePeriod64SamplingSourceOnly (D4)
open ActualPoissonNormalizedFSourceOnly (spectralScale)
open CommonIntervalFourier SpectralReturn25
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e
open private regular_level_scale from ImbalancedChen.P3BM001ActualSquareE2W4RegularLevelReturn

set_option maxHeartbeats 1600000 in
theorem f041ActualMarkedRegular_level_return_of_ABL_LS
    {α : ℕ+ → Type*} [∀ z, MeasurableSpace (α z)]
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
    (hY : 0 < Y) (hZ : 0 < Z)
    (μ : ∀ z : ℕ+, Measure (α z)) (height : ∀ z : ℕ+, α z → ℝ)
    (Rone : ∀ z : ℕ+, α z → ℤ → ℂ)
    (Rinf : ∀ z : ℕ+, α z → ℕ → ℂ) (F : ∀ z : ℕ+, α z → ℂ)
    (Ctest KABL KN KM : ℝ) (hCtest : 0 ≤ Ctest) (hKABL : 0 ≤ KABL)
    (hKN : 0 ≤ KN) (hKM : 0 ≤ KM) :
    let M := κ+120
    let δ := min (1/4 : ℝ) (ε/(44*M))
    let H := actualSquareE2Cutoff a j k
    let D : ℝ := 2^p.1
    let C : ℝ := 2^p.2.1
    let P : ℝ := 2^r
    let A : ℝ := a.residue.natAbs
    let L := Y/(ν:ℝ)
    let Y₀ := spectralScale A P Y Z C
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
    let _mass (z : ℕ+) := ∑ q ∈ Ez z, ‖β q‖^2
    let _J (z : ℕ+) := ∫ v, ‖F z v*Nrow z v*conj (Mrow z v)‖ ∂μ z
    let G (z : ℕ+) := ∫ v, F z v*Nrow z v*conj (Mrow z v) ∂μ z
    let _markCost := (A*(ν:ℝ))^((7:ℝ)/32)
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
    (∀ z ∈ levels, Integrable (fun v => F z v*Nrow z v*conj (Mrow z v)) (μ z)) ∧
    ‖((C*Real.sqrt Z:ℝ):ℂ)*(∑ z ∈ levels, G z)‖^2 ≤
      (2*256^2*1540^2:ℝ)*Ctest^2*(4*KABL*KN)*KM*(1+28*M/ε)^2*a.scale^ε*
        P₀*ordinary24 A Y P Z T₀ (7/32) ν*(∑ q ∈ E, ‖β q‖^2) := by
  intro M δ H D C P A L Y₀ T₀ P₀ T β levels Lc Pc markScale E Ez I sgn mark w Nrow Mrow mass J G markCost hνmem hOcc hInput
  obtain ⟨hδ,hδ',hloss⟩ := f041ActualRegularFiniteLoss_rectangular hκ hε
  have hA : 0 < A := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hRes)
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 ≤ L := div_nonneg hY.le (Nat.cast_nonneg _)
  have hY₀ : 0 < Y₀ := by dsimp [Y₀,spectralScale]; positivity
  let fee := (1+28*M/ε)^2*a.scale^ε
  have hx0 : 0 ≤ a.scale := mul_nonneg (zero_le_one.trans ha.1) (zero_le_one.trans ha.2.1)
  have hfee : 0 ≤ fee := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0 _)
  have hmarkCost : 0 ≤ markCost :=
    Real.rpow_nonneg (mul_nonneg hA.le (Nat.cast_nonneg _)) _
  let core := 1540^2*Ctest^2*(4*KABL*KN)*KM*markCost*fee
  have hcore : 0 ≤ core := by dsimp [core]; positivity
  let price := core*P*((1+Y₀^2+L/Z)*(1+Y₀^2+P/Z))/(1+Y₀)^2
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have hlevel (z : ℕ+) (hz : z ∈ levels) : Z ≤ (z.val:ℝ) ∧ (z.val:ℝ) < 2*Z := by
    obtain ⟨q,hq,hzq⟩ := mem_image.mp hz
    have hval : q.1.2 = z.val := congrArg PNat.val hzq
    have hq' := (mem_filter.mp q.property).2
    rw [← hval]
    exact ⟨hq'.2.2.2.2.1, hq'.2.2.2.2.2.1⟩
  have hMass (z : ℕ+) : 0 ≤ mass z := sum_nonneg (fun _ _ => sq_nonneg _)
  have hLocal (z : ℕ+) (hz : z ∈ levels) :
      Integrable (fun c => F z c*Nrow z c*conj (Mrow z c)) (μ z) ∧
      (J z)^2 ≤ price*mass z := by

    obtain ⟨ht,hF,hN,hM,hABL,hCN,hCM,hlow,hdecay⟩ := hInput z hz
    have hz0 : 0 < (z.val:ℝ) := Nat.cast_pos.mpr z.property
    have hh := f041ActualMarkedRegular_fixed_level_of_ABL_LS
      a k S1 i y p₁ t₀ H p Y Z (a.scale^η) r ν z.val
      negativeU negativeM l hRes hY hZ hν z.property
      (μ z) (height z) ht (Rone z) (Rinf z) (F z)
      Ctest KABL KN KM δ hδ.le hδ' hCtest hKABL hKN hKM
      hνmem hF hN hM hABL hCN hCM hlow hdecay
    refine ⟨hh.1,?_⟩
    have hJ : 0 ≤ J z := integral_nonneg (fun _ => norm_nonneg _)
    let loss := (regularBase Y₀)^(2*δ)*((z.val:ℝ)*L)^δ*((z.val:ℝ)*P)^δ*(1+|Real.log Y₀|)^2
    have hRaw : (J z)^2 ≤
        1540^2*Ctest^2*(4*KABL*KN)*KM*markCost*loss*P*
          ((1+Y₀^2+L/(z.val:ℝ))*(1+Y₀^2+P/(z.val:ℝ)))/(1+Y₀)^2*mass z := by
      have hsq := pow_le_pow_left₀ hJ hh.2 2
      refine hsq.trans_eq ?_
      change (1540*Ctest*(regularBase Y₀)^δ*(1+|Real.log Y₀|)/(1+Y₀)*
        Real.sqrt (((1+Y₀^2+L/(z.val:ℝ))*(((z.val:ℝ)*L)^δ*(4*KABL*KN)*markCost*mass z))*
          ((1+Y₀^2+P/(z.val:ℝ))*(((z.val:ℝ)*P)^δ*KM*P))))^2 = _
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤
        ((1+Y₀^2+L/(z.val:ℝ))*(((z.val:ℝ)*L)^δ*(4*KABL*KN)*markCost*mass z))*
          ((1+Y₀^2+P/(z.val:ℝ))*(((z.val:ℝ)*P)^δ*KM*P)))]
      dsimp only [loss]
      rw [div_pow,mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast
        (show 0 ≤ regularBase Y₀ from zero_le_one.trans (le_max_left _ _))]
      norm_num only [Nat.cast_ofNat]
      rw [show δ*2 = 2*δ by ring]
      ring
    by_cases hm0 : mass z = 0
    · simpa only [hm0,mul_zero] using hRaw
    have hmassne : (∑ q ∈ Ez z, ‖β q‖^2) ≠ 0 := hm0
    obtain ⟨q,hq,hqn⟩ := exists_ne_zero_of_sum_ne_zero hmassne
    have hqt := mem_filter.mp hq
    have hqT : q ∈ T := (mem_filter.mp hqt.1).1
    have hqne : β q ≠ 0 := by
      intro hzero
      exact hqn (by simp [hzero])
    have hpay : loss ≤ fee := by
      have hb := hloss a ha hσ j k d R1 R2 S1 S2 i y p₁ t₀ p Y Z η r ν negativeU
        hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη' hν hOcc q hqT hqne
      simpa only [loss, fee, hqt.2] using hb
    have hzZ := (hlevel z hz).1
    have hNle : 1+Y₀^2+L/(z.val:ℝ) ≤ 1+Y₀^2+L/Z :=
      add_le_add le_rfl (div_le_div_of_nonneg_left hL hZ hzZ)
    have hMle : 1+Y₀^2+P/(z.val:ℝ) ≤ 1+Y₀^2+P/Z :=
      add_le_add le_rfl (div_le_div_of_nonneg_left hP.le hZ hzZ)
    refine hRaw.trans ?_
    dsimp only [price,core]
    apply mul_le_mul_of_nonneg_right _ (hMass z)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpay (by positivity : 0 ≤ (1540:ℝ)^2*Ctest^2*(4*KABL*KN)*KM*markCost))
        hP.le)
      (mul_le_mul hNle hMle (by positivity) (by positivity))
      (by positivity) (by positivity)
  refine ⟨fun z hz => (hLocal z hz).1,?_⟩
  have hCard : (levels.card:ℝ) ≤ 2*Z := by
    have hEq : (levels.image PNat.val).card = levels.card :=
      Finset.card_image_of_injOn (s := levels) (f := PNat.val) (fun _ _ _ _ h => Subtype.ext h)
    have hsub : levels.image PNat.val ⊆ Icc 1 ⌊2*Z⌋₊ := by
      intro n hn
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨z.property, Nat.le_floor (hlevel z hz).2.le⟩
    have hc := card_le_card hsub
    rw [hEq,Nat.card_Icc] at hc
    simp only [Nat.add_sub_cancel] at hc
    exact (show (levels.card:ℝ) ≤ (⌊2*Z⌋₊:ℝ) by exact_mod_cast hc).trans (Nat.floor_le (by positivity))

  have hmass_eq (z : ℕ+) : mass z = ∑ q ∈ E.filter (fun q => q.2=z.val), ‖β q‖^2 := rfl
  have hmass_sum : (∑ z ∈ levels, mass z) = ∑ q ∈ E, ‖β q‖^2 := by
    simp_rw [hmass_eq,sum_filter]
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
  have hCauchy : (∑ z ∈ levels, J z)^2 ≤ (levels.card:ℝ)*∑ z ∈ levels, (J z)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq levels (fun _ => (1:ℝ)) J
  have hsum : (∑ z ∈ levels, (J z)^2) ≤ price*(∑ q ∈ E, ‖β q‖^2) := by
    calc
      _ ≤ ∑ z ∈ levels, price*mass z := sum_le_sum (fun z hz => (hLocal z hz).2)
      _ = _ := by rw [← mul_sum,hmass_sum]
  have hE : 0 ≤ ∑ q ∈ E, ‖β q‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hS : (∑ z ∈ levels, J z)^2 ≤ 2*Z*(price*(∑ q ∈ E, ‖β q‖^2)) :=
    hCauchy.trans (mul_le_mul hCard hsum (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  have hgeom := regular_level_scale hA hP hY hZ hC hL

  have hnorm : ‖((C*Real.sqrt Z:ℝ):ℂ)*(∑ z ∈ levels, G z)‖ ≤
      C*Real.sqrt Z*(∑ z ∈ levels, J z) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.sqrt_nonneg _))
    calc
      _ ≤ ∑ z ∈ levels, ‖G z‖ := norm_sum_le _ _
      _ ≤ _ := sum_le_sum fun z _ => norm_integral_le_integral_norm _
  calc
    _ ≤ (C*Real.sqrt Z*(∑ z ∈ levels, J z))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = C^2*Z*(∑ z ∈ levels, J z)^2 := by rw [mul_pow,mul_pow,Real.sq_sqrt hZ.le]
    _ ≤ C^2*Z*(2*Z*(price*(∑ q ∈ E, ‖β q‖^2))) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = core*(∑ q ∈ E, ‖β q‖^2)*
        (C^2*Z*(2*Z)*P*((1+Y₀^2+L/Z)*(1+Y₀^2+P/Z))/(1+Y₀)^2) := by dsimp only [price]; ring
    _ ≤ core*(∑ q ∈ E, ‖β q‖^2)*((2*256^2:ℝ)*P₀*(L+Z+T₀)*(P+Z+T₀)) :=
      mul_le_mul_of_nonneg_left hgeom (mul_nonneg hcore hE)
    _ = _ := by
      dsimp only [core,fee,markCost,ordinary24]
      ring


end
end ImbalancedChen.Part3.M001
