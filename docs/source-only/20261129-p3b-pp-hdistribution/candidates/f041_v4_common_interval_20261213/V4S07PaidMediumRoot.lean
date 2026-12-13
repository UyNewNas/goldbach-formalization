import ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
import V4S07PaidNativeLosses
import V4S07PaidProductBudget
import Batteries.Tactic.OpenPrivate

/-! F041 V4 S07: replace only the actual exceptional average consumer
in the frozen Medium root. The same ClassicalInputs object and the
explicit half-exponent Theorem J use identical E, lambda and RE. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Classical Finset MeasureTheory
open scoped BigOperators ComplexConjugate NNReal
open P3NativePeriod64SamplingSourceOnly (D4)
open P3ActualSampledLatticeSourceOnly (testWeight)
open P3ActualWeightedSpectralBudgetSourceOnly (budgetOrder)
open ActualPoissonNormalizedFSourceOnly (spectralScale)
open CommonIntervalFourier RegularPositiveMeasureExhaustion20261102
open RegularCumulativeShellPayment20261102 SpectralReturn25
open ExceptionalWeightGeometry ExceptionalWeightExtension
open ActualIntervalGeometricSumSourceOnly
open private f041SmoothPairs from ImbalancedChen.P3BM001ActualSquareE2Factors
open private regularHeight signedRow dephase owner_bound from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
open ActualCuspDenominatorClasses20261110 (Parameters)
local notation "phase" => P3Period64NativeReconstructionSourceOnly.e
local instance v4MediumCuspMeasurable (z : ℕ) : MeasurableSpace (Parameters z) := ⊤

set_option maxHeartbeats 2000000 in
/-- The frozen Medium estimate relative to its explicitly stated classical
spectral inputs, with the signed block bound derived at its original cutoff. -/
theorem f041RestrictedMedium_of_classical_spectral_inputs_v4_paid_energy
    {ι : Type*} (F : ι → MediumAtom) (B C₀ J₀ : ℕ) {σ κ c₀ : ℝ}
    (hJ : 2 ≤ J₀) (hσ : 0 < σ) (hσmax : σ < 1 / 100) (hκ : 0 ≤ κ)
    (hκmax : κ ≤ σ / 100) (hc₀ : 0 < c₀)
    (hAdm : ∀ i, MediumAdmissible B σ κ c₀ (F i)) (hSW : UniformAuxiliarySW F C₀)
    {M H E : ℕ+ → Type} [∀ z, Countable (M z)] [∀ z, Countable (H z)]
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSingletonClass (M z)]
    [∀ z, MeasurableSpace (H z)] [∀ z, MeasurableSingletonClass (H z)]
    [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (khol : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (hClassical : ClassicalInputs M H E t khol RM RH lambda RE J₀
      (min (1 / 4 : ℝ) (((σ / 280) / 8) / (44 * (κ + 120)))))
    (CJhalf : ℝ≥0)
    (hJhalf : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
          ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJhalf * (Q*N)^((min (1/4:ℝ) (((σ/280)/8)/(44*(κ+120))))/2))*N*(N+Q)) :
    RestrictedMediumTarget F := by
  let ε := σ / 280
  let η := (ε / 4) / (budgetOrder J₀ : ℝ)
  let δ := min (1 / 4 : ℝ) ((ε / 8) / (44 * (κ + 120)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hδp : 0 < δ := by dsimp [δ, ε]; positivity
  have hδ : 0 ≤ δ := hδp.le
  have horder : 0 < (budgetOrder J₀ : ℝ) := by
    exact_mod_cast (show 0 < budgetOrder J₀ by simp [budgetOrder])
  have hη : 0 < η := div_pos (by positivity) horder
  have hη' : η ≤ 1 := by
    have hb : (1 : ℝ) ≤ budgetOrder J₀ := by
      exact_mod_cast (Nat.cast_pos.mp horder : 0 < budgetOrder J₀)
    dsimp only [η]
    apply (div_le_iff₀ horder).mpr
    dsimp [ε] at *
    linarith only [hb, hσmax]
  obtain ⟨Cx, hCx, hPacket⟩ := f041ActualFullCusp_packet_estimate_of_native_classical_losses_v4_paid_energy J₀ hJ
  let Creg : ℝ := hClassical.Creg
  let CR : ℝ := hClassical.CR
  let CE : ℝ := hClassical.CE
  let CA : ℝ := hClassical.CA
  let CJ : ℝ := v4_s07_paidCJ CJhalf δ
  have hCJ : 0 ≤ CJ := v4_s07_paidCJ_nonneg CJhalf δ
  let DN : ℝ := hClassical.DN
  let DM : ℝ := hClassical.DM
  let K := 2*((2*256^2*1540^2:ℝ)*Creg^2*((4*CR*DN)*DM)*(1+28*(κ+120)/(ε/8))^2 +
    8*Cx^2*((6*CE*CA)*CJ)*(2*(1+28*(κ+120)/(ε/16))^2))
  have hK : 0 ≤ K := by dsimp [K,CR,CE,CA,DN,DM]; positivity
  obtain ⟨Kc, xb, hKc, _, hPhysical⟩ :=
    f041ActualBeta_signedPoissonBlock_return_physical J₀ hκ hε
  apply f041RestrictedMedium_of_actual_signed_Eq25 F B C₀ hη hσ hσmax hκ hκmax hc₀ hAdm hSW
    (xb := xb) (mul_nonneg hKc.le hK)
  intro i hxi j k a hj hk H₀ X P O d hd _ cell lo hi y _ b₁ b₂ _ _ r₀ u₂ hu₂ u₁ hu₁
    _ _ p₁ _ p hp u v r negativeU negativeM hOcc S β T Bν Ball
  have ha := hAdm i
  have hx0 : 0 < a.scale := mul_pos (zero_lt_one.trans_le ha.1) (zero_lt_one.trans_le ha.2.1)
  have hRes : a.residue ≠ 0 := by
    intro hz
    have hlow := ha.2.2.2.2.2.2.1
    change c₀ * a.scale ≤ (a.residue.natAbs : ℝ) at hlow
    rw [hz, Int.natAbs_zero, Nat.cast_zero] at hlow
    exact (not_le_of_gt (mul_pos hc₀ hx0)) hlow
  have hd0 := dyadicCarrier_pos hd
  have hS : 0 < S := by dsimp [S]; positivity
  have hR1 : 0 < (2 : ℕ) ^ u₁.2 := by positivity
  have hR2 : 0 < (2 : ℕ) ^ u₂.2 := by positivity
  have hS2 : 0 < (2 : ℕ) ^ u₂.1 := by positivity
  obtain ⟨hu₁s, hu₁r⟩ := mem_product.mp hu₁
  obtain ⟨hu₂s, hu₂r⟩ := mem_product.mp hu₂
  have hS1c : (S : ℝ) ≤ 2 * a.Q2 := by
    simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using owner_bound ha.2.2.2.1 hu₁s
  have hS2c : (((2 : ℕ)^u₂.1) : ℝ) ≤ 2 * a.Q2 := owner_bound ha.2.2.2.1 hu₂s
  have hR1c : (((2 : ℕ)^u₁.2) : ℝ) ≤ 2 * a.Q3 := owner_bound ha.2.2.2.2.1 hu₁r
  have hR2c : (((2 : ℕ)^u₂.2) : ℝ) ≤ 2 * a.Q3 := owner_bound ha.2.2.2.2.1 hu₂r
  let Y : ℝ := 2^u
  let Z : ℝ := 2^v
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hZ1 : 1 ≤ Z := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hZ : 0 < Z := zero_lt_one.trans_le hZ1
  refine (hPhysical a ha hσ j k d (2^u₁.2) (2^u₂.2) S (2^u₂.1) cell y p₁ r₀ p
    Y Z K r negativeU negativeM hj hk hd0 hS hS1c hp hRes hY hZ hxi hK hOcc ?_).2
  intro l ν hν
  have hν0 : 0 < ν := by
    obtain ⟨q, _, hdiv⟩ := mem_biUnion.mp (mem_filter.mp hν).1
    obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hdiv
    exact Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)
  let levels : Finset ℕ+ := T.attach.image (fun q => (⟨q.1.2, Nat.cast_pos.mp
    (hZ.trans_le (mem_filter.mp q.property).2.2.2.2.2.1)⟩ : ℕ+))
  let VE := ExceptionalOn E levels
  let lev (w : VE) : ℕ+ := w.1.val
  let eig (w : VE) : ℝ := lambda (lev w) w.2
  let excR (one : Bool) (w : VE) (m : ℤ) : ℂ := RE (lev w) one w.2 m
  let sgn : ℤ := (if negativeM then -1 else 1) * a.residue.sign * (if negativeU then -1 else 1)
  let opp := decide (sgn < 0)
  let mu (z : ℕ+) := regularMeasure (z := z.val) (H := H z) (t z)
  let ht (z : ℕ+) := regularHeight (z := z.val) (t z) (khol z)
  let R (z : ℕ+) := signedRow z (RM z) (RH z)
  let C : ℝ := 2^p.2.1
  let D : ℝ := 2^p.1
  let P₀ : ℝ := 2^r
  let Y₀ := ActualPoissonNormalizedFSourceOnly.spectralScale (a.residue.natAbs : ℝ) P₀ Y Z C
  let TF (z : ℕ+) := multiplier (z := z.val) (t z) (khol z) opp l Y₀
  let Ctest := Creg * testWeight J₀ (l 0)
  have hCt : 0 ≤ Ctest := by dsimp [Ctest,Creg,testWeight]; positivity
  have hY₀ : 0 < Y₀ := by
    have ha0 : 0 < (a.residue.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hRes)
    dsimp [Y₀,ActualPoissonNormalizedFSourceOnly.spectralScale,C,P₀]
    positivity
  have hs : sgn = 1 ∨ sgn = -1 := by
    have haSign : a.residue.sign = 1 ∨ a.residue.sign = -1 := by
      rcases lt_or_gt_of_ne hRes with h | h
      · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
      · exact Or.inl (Int.sign_eq_one_of_pos h)
    rcases haSign with h | h <;> cases negativeM <;> cases negativeU <;> simp [sgn,h]
  have hzCap (z : ℕ+) (hz : z ∈ levels) : (z.val : ℝ) ≤ 2 * Z := by
    obtain ⟨q, _, hq⟩ := mem_image.mp hz
    have hqz : q.val.2 = z.val := congrArg PNat.val hq
    rw [← hqz]
    exact (mem_filter.mp q.property).2.2.2.2.2.2.1.le
  have hTrace := actual_packet_trace t khol RM RH lev eig excR a k S cell y p₁ r₀ H₀ p
    Y Z X r ν negativeU negativeM l hRes levels hν
    (fun z hz q _ n _ hm hn => hClassical.trace levels z hz l hY₀ _ hm n hn)
  refine hPacket a ha hσ hκ hε j k d (2^u₁.2) (2^u₂.2) S (2^u₂.1) cell y p₁ r₀
    p Y Z η r ν negativeU negativeM l hj hk hd0 hR1 hR2 hS hS2 (by exact_mod_cast hR1c) (by exact_mod_cast hR2c) hS1c
    (by exact_mod_cast hS2c) hp hRes hη.le hη' hν0 hY hZ hZ1 mu ht (fun z => R z true)
    (fun z w n => R z false w (n : ℤ)) TF Ctest hCt lev eig
    (fun v => hClassical.gap (lev v) v.2) (excR true) (fun v n => excR false v (n : ℤ))
    Creg CR CE CA CJ DN DM hClassical.CR.coe_nonneg hClassical.CE.coe_nonneg
    hClassical.CA.coe_nonneg hCJ hClassical.DN.coe_nonneg
    hClassical.DM.coe_nonneg le_rfl hν hOcc ?_ (fun v => v.1.property) ?_ ?_ ?_ ?_
  · intro z hz
    let I := commonBlock (f041CommonPoissonCutoff D C X) r
    let Ez := (f041CoprimePacketFibre a T ν).filter (fun q => q.2 = z.val)
    let mark (q : F041BetaKey) := if negativeM then -(a.residue*q.1) else a.residue*q.1
    let w (n : ℕ) := conj (phase ((l 1 : ℝ)/64*((n:ℝ)/P₀)))
    let b (q : F041BetaKey) := β q *
      phase ((l 2:ℝ)/64*((q.1.natAbs:ℝ)/Y)+(l 3:ℝ)/64*((q.2:ℝ)/Z)) *
        phase (-(mark q:ℝ)/(q.2:ℝ))
    have hn0 (n : ℕ) (hn : n ∈ I) : 0 < n :=
      (pow_pos (by decide : 0 < (2 : ℕ)) r).trans_le (mem_Ico.mp hn).1
    have hm0 (q : F041BetaKey) (hq : q ∈ Ez) : mark q ≠ 0 := by
      have hqT : q ∈ T := (mem_filter.mp (mem_filter.mp hq).1).1
      have hq0 : q.1 ≠ 0 := (mem_filter.mp hqT).2.1
      cases negativeM <;> simp [mark, mul_ne_zero hRes hq0]
    have hmeas : Measurable (ht z) :=
      (measurable_of_countable (t z)).sumElim
        ((measurable_of_countable (fun v : H z => (khol z v : ℝ) - 1)).sumElim measurable_snd)
    have hAtom (q : F041BetaKey) (hq : q ∈ Ez) (n : ℕ) (hn : n ∈ I) :
        Integrable (fun v => TF z v * R z true v (mark q) * conj (R z false v (n : ℤ))) (mu z) :=
      (hTrace z hz q hq n hn).1
    have localLp (one : Bool) (V : ℝ) (hV : 1 ≤ V) (m : ℤ) (hm : m ≠ 0) :
        MemLp (fun v => R z one v m) 2 ((mu z).restrict (spectralCut (ht z) V)) := by
      let U : ℝ := (m.natAbs : ℝ) - 1 / 2
      have hAbs : (1 : ℝ) ≤ m.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hm
      have hu : 1 / 2 ≤ U := by dsimp [U]; linarith
      have hSign : m.sign = 1 ∨ m.sign = -1 := by
        rcases lt_or_gt_of_ne hm with hm | hm
        · exact Or.inr (Int.sign_eq_neg_one_of_neg hm)
        · exact Or.inl (Int.sign_eq_one_of_pos hm)
      have hsupp (n : ℕ) (hn : n ∈ ({m.natAbs} : Finset ℕ)) :
          (n : ℝ) ∈ Set.Ioc U (2*U) := by
        rw [mem_singleton.mp hn]
        dsimp [U]
        exact ⟨by linarith, by linarith⟩
      simpa only [sum_singleton, one_mul, Int.sign_mul_natAbs] using
        (hClassical.regularSieve z one m.sign hSign V U hV hu {m.natAbs} (fun _ => 1) hsupp).1
    refine ⟨hmeas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hSum := integrable_finsetSum Ez (fun q hq => integrable_finsetSum I
        (fun n hn => (hAtom q hq n hn).const_mul (b q * conj (w n))))
      apply (hSum.congr (ae_of_all _ (fun v => ?_))).aestronglyMeasurable
      change (∑ q ∈ Ez, ∑ n ∈ I, (b q * conj (w n)) *
        (TF z v * R z true v (mark q) * conj (R z false v (n : ℤ)))) =
        TF z v * (∑ q ∈ Ez, b q * R z true v (mark q)) *
          conj (∑ n ∈ I, w n * R z false v (n : ℤ))
      simp only [map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm (s := Ez) (t := I)]
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro n _
      ring
    · intro V hV
      exact memLp_finsetSum Ez (fun q hq => (localLp true V hV _ (hm0 q hq)).const_mul (b q))
    · intro V hV
      exact memLp_finsetSum I (fun n hn =>
        (localLp false V hV (n : ℤ) (by exact_mod_cast (hn0 n hn).ne')).const_mul (w n))
    · intro V hV J b hcop hsupp
      let A := a.residue.natAbs * ν
      have hA : 0 < A := Nat.mul_pos (Int.natAbs_pos.mpr hRes) hν0
      have hb := hClassical.regularPacket z sgn hs V hV A hA hcop J b
        (fun n hn => ⟨(hsupp n hn).1,(hsupp n hn).2.1⟩)
      have hscale : ((z.val:ℝ)*A)^δ ≤ (2*Z*(A:ℝ))^δ :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (hzCap z hz) (by positivity)) hδ
      simp only [dephase, Nat.cast_one, mul_one] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hClassical.CR.coe_nonneg)
          (by positivity)) (integral_nonneg (fun _ => sq_nonneg _)))
    · intro V hV J b hc hsupp
      exact (hClassical.regularSieve z true sgn hs V _ hV hc J b hsupp).2
    · intro V hV J b hc hsupp
      simpa only [one_mul, Bool.false_eq_true, if_false] using
        (hClassical.regularSieve z false 1 (Or.inl rfl) V _ hV hc J b hsupp).2
    · intro v hv
      exact (hClassical.test z opp l hY₀ v).1 hv
    · intro v hv
      exact (hClassical.test z opp l hY₀ v).2 hv
  · intro z hz J b hcop hsupp
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    let z := lev v
    let A := a.residue.natAbs * ν
    have hA : 0 < A := Nat.mul_pos (Int.natAbs_pos.mpr hRes) hν0
    let X₀ : ℝ := 1 + Z / (Y / (ν : ℝ))
    have hW : 0 ≤ X₀ := add_nonneg zero_le_one
      (div_nonneg hZ.le (div_nonneg hY.le (Nat.cast_nonneg _)))
    have hb := hClassical.exceptionalPacket levels z sgn hs A hA hcop X₀ hW J b
      (fun n hn => ⟨(hsupp n hn).1,(hsupp n hn).2.1⟩)
    have hA0 : 0 ≤ (A : ℝ) := Nat.cast_nonneg A
    have hz0 : 0 ≤ (z.val : ℝ) := Nat.cast_nonneg _
    have hscale : ((z.val:ℝ)*A)^δ ≤ (2*Z*(A:ℝ))^δ :=
      Real.rpow_le_rpow (mul_nonneg hz0 hA0)
        (mul_le_mul_of_nonneg_right (hzCap z v.1.property) hA0) hδ
    have hFactor :
        (CE * ((z.val : ℝ) * A)^δ) * (A : ℝ)^(7/32 : ℝ) ≤
          (CE * (2*Z*(A : ℝ))^δ) * (A : ℝ)^(7/32 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hClassical.CE.coe_nonneg)
        (Real.rpow_nonneg hA0 _)
    have hEnergy :
        0 ≤ ∑ w ∈ (univ : Finset VE).filter (fun w => (lev w).val = z.val),
          X₀ ^ tau (eig w) * ‖∑ n ∈ J, b n *
            phase (-(((sgn * (n : ℤ)) : ℤ) : ℝ) / (z.val : ℝ)) *
            excR true w (sgn * (n : ℤ))‖^2 :=
      sum_nonneg (fun _ _ => mul_nonneg (Real.rpow_nonneg hW _) (sq_nonneg _))
    simp only [dephase, Nat.cast_one, mul_one] at hb
    dsimp only [lev, eig, excR, CE, δ, ε, A, z, X₀] at hb hFactor hEnergy ⊢
    have hw := mul_le_mul_of_nonneg_right hFactor hEnergy
    exact le_trans hb hw
  · intro z hz J b hc hsupp
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    let z := lev v
    let Lc := (⌈Y/(ν:ℝ)⌉₊:ℝ)-1/2
    have hLc : 0 ≤ Lc := le_trans (by norm_num) hc
    have hscale : ((z.val:ℝ)*Lc)^δ ≤ (2*Z*Lc)^δ :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (hzCap z v.1.property) hLc) hδ
    exact (hClassical.exceptionalFixed levels z sgn hs Lc hc J b hsupp).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hClassical.CA.coe_nonneg)
          (by positivity)) (sum_nonneg (fun _ _ => sq_nonneg _)))
  · have hzPlateau (z : ℕ+) (hz : z ∈ levels) :
        Z ≤ (z.val:ℝ) ∧ (z.val:ℝ) ≤ 2*Z := by
      obtain ⟨q, _, hq⟩ := mem_image.mp hz
      have hqz : q.val.2 = z.val := congrArg PNat.val hq
      refine ⟨?_, hzCap z hz⟩
      rw [← hqz]
      exact (mem_filter.mp q.property).2.2.2.2.2.1
    let A : ℝ := a.residue.natAbs
    let L := Y/(ν:ℝ)
    let W := spectralWeight A P₀ Y Z C L
    have hL : 0 < L := div_pos hY (by exact_mod_cast hν0)
    have hW : 0 < W := weight_pos (div_nonneg (by norm_num) hY₀.le) hZ hL
    have hp := v4_s07_actual_commonBlock_weight lambda RE CJhalf hδp
      (fun z v => (hClassical.gap z v).1) hJhalf levels hZ1 hW hzPlateau
      (f041CommonPoissonCutoff D C (a.scale^η)) r (-(l 1:ℝ)/(64*P₀))
    change weightedEnergy (commonBlock (f041CommonPoissonCutoff D C (a.scale^η)) r)
      (-(l 1:ℝ)/(64*P₀)) W
      (fun v : VE => tau (eig v)) (fun v n => excR false v (n:ℤ)) ≤
        (v4_s07_paidCJ CJhalf δ*(Z*P₀)^δ)*P₀*(P₀+Z)*
          (1+(P₀*W/(P₀+Z)^2)^((7:ℝ)/32))
    rw [mul_comm Z P₀]
    exact hp
  · exact hTrace

#print axioms f041RestrictedMedium_of_classical_spectral_inputs_v4_paid_energy

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
