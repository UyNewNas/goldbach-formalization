import ImbalancedChen.P3BM001ActualSquareE2W4RegularFiniteLoss
import ImbalancedChen.Part3SpectralReturn25

/-! F041, regular continuous contribution to (24): combine the already
verified actual fixed-level estimate and finite-scale payment by the
original level Cauchy step. No new spectral identity or sieve is assumed. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
open ActualCuspDenominatorClasses20261110 GeometricCriticalEisenstein20261123
open OriginalPositiveMaassCentralTransform20261110
open RegularPositiveMeasureExhaustion20261102
open RegularCumulativeShellPayment20261102
open P3NativePeriod64SamplingSourceOnly (D4)
open ActualPoissonNormalizedFSourceOnly (spectralScale spectralScale_sq)
open CommonIntervalFourier SpectralReturn25
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e
local instance cuspAggregateMeasurable (z : ℕ) : MeasurableSpace (Parameters z) := ⊤
local instance cuspAggregateSingleton (z : ℕ) : MeasurableSingletonClass (Parameters z) :=
  ⟨fun _ => trivial⟩
local instance positiveLevel (z : ℕ+) : NeZero z.val := ⟨z.property.ne'⟩

private theorem regular_level_scale
    {A P Y Z C L : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hY : 0 < Y)
    (hZ : 0 < Z) (hC : 0 < C) (hL : 0 ≤ L) :
    let Y₀ := spectralScale A P Y Z C
    let T₀ := A*P*Y/C^2
    let P₀ := P*C^4*Z/(A*P*Y+C^2*Z)
    C^2*Z*(2*Z)*P*((1+Y₀^2+L/Z)*(1+Y₀^2+P/Z))/(1+Y₀)^2 ≤
      (2*256^2 : ℝ)*P₀*(L+Z+T₀)*(P+Z+T₀) := by
  intro Y₀ T₀ P₀
  have hT : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hY₀ : 0 ≤ Y₀ := by dsimp [Y₀, spectralScale]; positivity
  have hsq : Y₀^2 = 16*Real.pi^2*T₀/Z := by
    dsimp only [Y₀,T₀]
    rw [spectralScale_sq hA hP hY hZ hC]
    ring
  have hpi_lo : (1:ℝ) ≤ 16*Real.pi^2 := by
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi-3)]
  have hpi_hi : 16*Real.pi^2 ≤ (256:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0 ≤ 4+Real.pi by positivity)]
  have hZY : Z*Y₀^2 = 16*Real.pi^2*T₀ := by
    rw [hsq]
    field_simp
  have hLo : Z+T₀ ≤ Z*(1+Y₀)^2 := by
    have h := mul_le_mul_of_nonneg_right hpi_lo hT
    have hnn := mul_nonneg hZ.le hY₀
    nlinarith only [h,hZY,hnn]
  have hUp : Z*Y₀^2 ≤ 256*T₀ := by rw [hZY]; exact mul_le_mul_of_nonneg_right hpi_hi hT
  have hN (v : ℝ) (hv : 0 ≤ v) :
      Z*(1+Y₀^2+v/Z) ≤ 256*(v+Z+T₀) := by
    have hzv : Z*(v/Z)=v := by field_simp
    nlinarith only [hUp,hzv,hZ.le,hv,hT]
  have hProd : (Z*(1+Y₀^2+L/Z))*(Z*(1+Y₀^2+P/Z)) ≤
      (256*(L+Z+T₀))*(256*(P+Z+T₀)) :=
    mul_le_mul (hN L hL) (hN P hP.le) (by positivity) (by positivity)
  have hDiv : (C^2*P)/(1+Y₀)^2 ≤ P₀ := by
    have hid : P₀ = C^2*P*Z/(Z+T₀) := by
      dsimp [P₀,T₀]
      field_simp
      ring
    rw [hid]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hLo (show 0 ≤ C^2*P by positivity)]
  calc
    _ = 2*(C^2*P/(1+Y₀)^2)*((Z*(1+Y₀^2+L/Z))*(Z*(1+Y₀^2+P/Z))) := by ring
    _ ≤ 2*P₀*((256*(L+Z+T₀))*(256*(P+Z+T₀))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hDiv (by norm_num)) hProd (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem f041ActualRegularContinuous_level_return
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
    (Ctest KN KM : ℝ) (hCtest : 0 ≤ Ctest) (hKN : 0 ≤ KN) (hKM : 0 ≤ KM) :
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
    let Tz (z : ℕ+) := T.filter (fun q => q.2 = z.val)
    let Q (z : ℕ+) := f041CoprimePacketQuotientCarrier a (Tz z) ν
    let I := commonBlock (f041CommonPoissonCutoff D C (a.scale^η)) r
    let sgn : ℤ := (if negativeM then -1 else 1)*a.residue.sign*(if negativeU then -1 else 1)
    let b (z : ℕ+) (q : F041BetaKey) :=
      phase ((1-(sgn:ℝ))*(q.1.natAbs:ℝ)/(z.val:ℝ)) *
        f041ActualCoprimePacketBeta a k S1 i y p₁ t₀ H p (Tz z) ν (16*Y) (16*Z) (l 2) (l 3) q
    let w (n : ℕ) := star (phase ((l 1:ℝ)/64*((n:ℝ)/P)))
    let Nrow (z : ℕ+) (c : Parameters z.val × ℝ) := ∑ q ∈ Q z,
      b z q * printedR c.1 true (sgn*(q.1.natAbs:ℤ)) c.2
    let Mrow (z : ℕ+) (c : Parameters z.val × ℝ) := ∑ n ∈ I,
      w n * printedR c.1 false (n:ℤ) c.2
    let F (z : ℕ+) (c : Parameters z.val × ℝ) :=
      signedRegularTransform (decide (sgn < 0)) l Y₀ c.2
    let μ (z : ℕ+) := f041ContinuousMeasure z.val
    let height (z : ℕ+) (c : Parameters z.val × ℝ) := c.2
    let _mass (z : ℕ+) := ∑ q ∈ f041CoprimePacketFibre a (Tz z) ν, ‖β q‖^2
    let J (z : ℕ+) := ∫ c, ‖F z c*Nrow z c*conj (Mrow z c)‖ ∂μ z
    I.Nonempty →
    (∀ z ∈ levels,
      AEStronglyMeasurable (fun c => F z c*Nrow z c*conj (Mrow z c)) (μ z) ∧
      (∀ V : ℝ, 1 ≤ V → MemLp (Nrow z) 2 ((μ z).restrict (spectralCut (height z) V))) ∧
      (∀ V : ℝ, 1 ≤ V → MemLp (Mrow z) 2 ((μ z).restrict (spectralCut (height z) V))) ∧
      (∀ V : ℝ, 1 ≤ V →
        (∫ c in spectralCut (height z) V, ‖Nrow z c‖^2 ∂μ z) ≤
          ((z.val:ℝ)*L*V)^δ*((V^2+L/(z.val:ℝ))*(KN*∑ q ∈ Q z, ‖b z q‖^2))) ∧
      (∀ V : ℝ, 1 ≤ V →
        (∫ c in spectralCut (height z) V, ‖Mrow z c‖^2 ∂μ z) ≤
          ((z.val:ℝ)*P*V)^δ*((V^2+P/(z.val:ℝ))*(KM*∑ n ∈ I, ‖w n‖^2))) ∧
      (∀ c ∈ spectralCut (height z) (regularBase Y₀),
        ‖F z c‖ ≤ Ctest*(1+|Real.log Y₀|)/(1+Y₀)) ∧
      (∀ c, regularBase Y₀ ≤ |height z c| →
        ‖F z c‖ ≤ Ctest*(1/(|height z c|^2*Real.sqrt |height z c|)+Y₀/|height z c|^3))) →
    (∀ z ∈ levels, Integrable (fun c => F z c*Nrow z c*conj (Mrow z c)) (μ z)) ∧
    (C*Real.sqrt Z * ∑ z ∈ levels, J z)^2 ≤
      (2*256^2*1540^2:ℝ)*Ctest^2*KN*KM*(1+28*M/ε)^2*a.scale^ε*
        P₀*(L+Z+T₀)*(P+Z+T₀)*(∑ q ∈ f041CoprimePacketFibre a T ν, ‖β q‖^2) := by
  intro M δ H D C P A L Y₀ T₀ P₀ T β levels Tz Q I sgn b w Nrow Mrow F μ height mass J hOcc hInput
  obtain ⟨hδ,hδ',hloss⟩ := f041ActualRegularFiniteLoss_rectangular hκ hε
  have hA : 0 < A := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hRes)
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 ≤ L := div_nonneg hY.le (Nat.cast_nonneg _)
  have hY₀ : 0 < Y₀ := by dsimp [Y₀,spectralScale]; positivity
  let fee := (1+28*M/ε)^2*a.scale^ε
  have hx0 : 0 ≤ a.scale := mul_nonneg (zero_le_one.trans ha.1) (zero_le_one.trans ha.2.1)
  have hfee : 0 ≤ fee := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0 _)
  let core := 1540^2*Ctest^2*KN*KM*fee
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
    obtain ⟨hF,hN,hM,hCN,hCM,hlow,hdecay⟩ := hInput z hz
    have hz0 : 0 < (z.val:ℝ) := Nat.cast_pos.mpr z.property
    have hh := f041ActualCoprimePacket_regular_continuous_subpower
      a k S1 i y p₁ t₀ H p Y Z (a.scale^η) r negativeU negativeM l z.val ν hν
      hRes hY hZ Ctest KN KM δ hδ.le hδ' hCtest hKN hKM hF hN hM hCN hCM hlow hdecay
    refine ⟨hh.1,?_⟩
    have hJ : 0 ≤ J z := integral_nonneg (fun _ => norm_nonneg _)
    let loss := (regularBase Y₀)^(2*δ)*((z.val:ℝ)*L)^δ*((z.val:ℝ)*P)^δ*(1+|Real.log Y₀|)^2
    have hRaw : (J z)^2 ≤
        1540^2*Ctest^2*KN*KM*loss*P*
          ((1+Y₀^2+L/(z.val:ℝ))*(1+Y₀^2+P/(z.val:ℝ)))/(1+Y₀)^2*mass z := by
      have hsq := pow_le_pow_left₀ hJ hh.2 2
      refine hsq.trans_eq ?_
      change (1540*Ctest*(regularBase Y₀)^δ*(1+|Real.log Y₀|)/(1+Y₀)*
        Real.sqrt (((1+Y₀^2+L/(z.val:ℝ))*(((z.val:ℝ)*L)^δ*KN*mass z))*
          ((1+Y₀^2+P/(z.val:ℝ))*(((z.val:ℝ)*P)^δ*KM*P))))^2 = _
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤
        ((1+Y₀^2+L/(z.val:ℝ))*(((z.val:ℝ)*L)^δ*KN*mass z))*
          ((1+Y₀^2+P/(z.val:ℝ))*(((z.val:ℝ)*P)^δ*KM*P)))]
      dsimp only [loss]
      rw [div_pow,mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast
        (show 0 ≤ regularBase Y₀ from zero_le_one.trans (le_max_left _ _))]
      norm_num only [Nat.cast_ofNat]
      rw [show δ*2 = 2*δ by ring]
      ring
    by_cases hm0 : mass z = 0
    · simpa only [hm0,mul_zero] using hRaw
    have hmassne : (∑ q ∈ f041CoprimePacketFibre a (Tz z) ν, ‖β q‖^2) ≠ 0 := hm0
    obtain ⟨q,hq,hqn⟩ := exists_ne_zero_of_sum_ne_zero hmassne
    have hqt := (mem_filter.mp (mem_filter.mp hq).1)
    have hqne : β q ≠ 0 := by
      intro hzero
      exact hqn (by simp [hzero])
    have hpay : loss ≤ fee := by
      have hb := hloss a ha hσ j k d R1 R2 S1 S2 i y p₁ t₀ p Y Z η r ν negativeU
        hj hk hd hR1 hR2 hS1 hS2 hR1c hR2c hS1c hS2c hp hRes hη hη' hν hOcc q hqt.1 hqne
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
        (mul_le_mul_of_nonneg_left hpay (by positivity : 0 ≤ (1540:ℝ)^2*Ctest^2*KN*KM))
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
  let E := f041CoprimePacketFibre a T ν
  have hmass_eq (z : ℕ+) : mass z = ∑ q ∈ E.filter (fun q => q.2=z.val), ‖β q‖^2 := by
    have hset : f041CoprimePacketFibre a (Tz z) ν = E.filter (fun q => q.2=z.val) := by
      ext q
      simp only [Tz,E,f041CoprimePacketFibre,mem_filter]
      tauto
    simp only [mass,hset]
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
  calc
    _ = C^2*Z*(∑ z ∈ levels, J z)^2 := by rw [mul_pow,mul_pow,Real.sq_sqrt hZ.le]
    _ ≤ C^2*Z*(2*Z*(price*(∑ q ∈ E, ‖β q‖^2))) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = core*(∑ q ∈ E, ‖β q‖^2)*
        (C^2*Z*(2*Z)*P*((1+Y₀^2+L/Z)*(1+Y₀^2+P/Z))/(1+Y₀)^2) := by dsimp only [price]; ring
    _ ≤ core*(∑ q ∈ E, ‖β q‖^2)*((2*256^2:ℝ)*P₀*(L+Z+T₀)*(P+Z+T₀)) :=
      mul_le_mul_of_nonneg_left hgeom (mul_nonneg hcore hE)
    _ = _ := by dsimp only [core,fee,E]; ring

end
end ImbalancedChen.Part3.M001
