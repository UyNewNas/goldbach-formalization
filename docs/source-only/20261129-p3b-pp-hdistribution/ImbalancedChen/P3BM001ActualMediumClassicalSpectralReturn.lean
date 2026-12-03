import ImbalancedChen.P3BM001ActualMediumReturn
import ImbalancedChen.P3BM001ActualSquareE2W4DrappeauSignedTrace
import ImbalancedChen.P3BM001ActualSquareE2W4NativeClassicalLosses

/-! F041, `ana:spectral-polynomial`, `ana:returned-polynomial` and
`eq:current-medium-conclusion`. The sole spectral inputs are the cited
componentwise trace and bounds on one family at the two actual cusps. -/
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
open ActualCuspDenominatorClasses20261110 (Parameters)

local notation "phase" => P3Period64NativeReconstructionSourceOnly.e

local instance mediumCuspMeasurable (z : ℕ) : MeasurableSpace (Parameters z) := ⊤

abbrev ExceptionalOn (E : ℕ+ → Type) (levels : Finset ℕ+) :=
  Σ z : levels, E z.val

private def regularHeight {M H : Type} {z : ℕ} (t : M → ℝ) (k : H → ℕ) :
    Index z M H → ℝ
  | .inl v => t v
  | .inr (.inl v) => (k v : ℝ) - 1
  | .inr (.inr v) => v.2

private def signedRow {M H : Type} (z : ℕ+)
    (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ) :
    Bool → Index z M H → ℤ → ℂ :=
  letI : NeZero z.val := ⟨z.property.ne'⟩
  row RM RH

private def dephase (s : ℤ) (A z n : ℕ) : ℂ :=
  phase (-((s * (A : ℤ) * (n : ℤ) : ℤ) : ℝ) / (z : ℝ))

/-- The manuscript's classical inputs with uniform constants fixed before
the arithmetic data. `M` and `E` are the real and exceptional parts of
the same level basis. `H` is indexed by the even weight and Petersson basis.
`RM`, `RH` and `RE` use the Fourier conventions of `ana:regular-norm`. -/
structure ClassicalInputs (M H E : ℕ+ → Type)
    [∀ z, MeasurableSpace (M z)] [∀ z, MeasurableSpace (H z)] [∀ z, Fintype (E z)]
    (t : ∀ z, M z → ℝ) (k : ∀ z, H z → ℕ)
    (RM : ∀ z, Bool → M z → ℤ → ℂ) (RH : ∀ z, Bool → H z → ℕ → ℂ)
    (lambda : ∀ z, E z → ℝ) (RE : ∀ z, Bool → E z → ℤ → ℂ)
    (J₀ : ℕ) (δ : ℝ) where
  Creg : ℝ≥0
  CR : ℝ≥0
  CE : ℝ≥0
  CA : ℝ≥0
  CJ : ℝ≥0
  DN : ℝ≥0
  DM : ℝ≥0
  -- Drappeau (4.13)--(4.19), actual test and physical signs.
  trace : ∀ (levels : Finset ℕ+) (z : ℕ+), z ∈ levels →
    ∀ (l : D4 → ℤ) {Y₀ : ℝ}, 0 < Y₀ → ∀ (m : ℤ), m ≠ 0 → ∀ (n : ℕ), 0 < n →
    sourceTrace z (t z) (k z) (RM z) (RH z)
      (fun v : ExceptionalOn E levels => v.1.val)
      (fun v : ExceptionalOn E levels => lambda v.1.val v.2)
      (fun one (v : ExceptionalOn E levels) => RE v.1.val one v.2) l Y₀ m n
  -- Pascadi D, at the actual test, with its finite jet cost.
  test : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y₀ : ℝ}, 0 < Y₀ →
    ∀ v : Index z (M z) (H z),
      (|regularHeight (t z) (k z) v| ≤ regularBase Y₀ →
        ‖multiplier (t z) (k z) opp l Y₀ v‖ ≤
          (Creg * testWeight J₀ (l 0)) * (1 + |Real.log Y₀|) / (1 + Y₀)) ∧
      (regularBase Y₀ ≤ |regularHeight (t z) (k z) v| →
        ‖multiplier (t z) (k z) opp l Y₀ v‖ ≤ (Creg * testWeight J₀ (l 0)) *
          (1 / (|regularHeight (t z) (k z) v| ^ 2 *
            Real.sqrt |regularHeight (t z) (k z) v|) +
            Y₀ / |regularHeight (t z) (k z) v| ^ 3))
  -- Drappeau 4.7 and Pascadi H, with the same signed rows.
  regularSieve : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
    ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L → ∀ (J : Finset ℕ) (b : ℕ → ℂ),
      (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      let A (v : Index z (M z) (H z)) :=
        ∑ n ∈ J, b n * signedRow z (RM z) (RH z) one v (s * (n : ℤ))
      let C := spectralCut (regularHeight (t z) (k z)) V
      MemLp A 2 ((regularMeasure (t z)).restrict C) ∧
      (∫ v in C, ‖A v‖ ^ 2 ∂regularMeasure (t z)) ≤
        ((z.val : ℝ) * L * V) ^ δ * ((V ^ 2 + L / (z.val : ℝ)) *
          ((if one then DN else DM) * ∑ n ∈ J, ‖b n‖ ^ 2))
  -- ABL 3.1--3.2, with the cusp-one translation phase.
  regularPacket : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
    ∀ (V : ℝ), 1 ≤ V → ∀ (A : ℕ), 0 < A → A.Coprime z.val →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
    let C := spectralCut (regularHeight (t z) (k z)) V
    (∫ v in C, ‖∑ n ∈ J, b n * dephase s A z n *
        signedRow z (RM z) (RH z) true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
        ∂regularMeasure (t z)) ≤
      (CR * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
      (∫ v in C, ‖∑ n ∈ J, b n * dephase s 1 z n *
        signedRow z (RM z) (RH z) true v (s * (n : ℤ))‖ ^ 2
        ∂regularMeasure (t z))
  -- Kim--Sarnak, on those same exceptional rows.
  gap : ∀ z (v : E z), (975 : ℝ) / 4096 ≤ lambda z v ∧ lambda z v < 1 / 4
  -- ABL 3.1--3.2, with the nonnegative exceptional weight.
  exceptionalPacket : ∀ (levels : Finset ℕ+) (z : ℕ+) (s : ℤ),
    s = 1 ∨ s = -1 → ∀ (A : ℕ), 0 < A → A.Coprime z.val → ∀ W : ℝ, 0 ≤ W →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, 0 < n ∧ n.Coprime A) →
      let S := (univ : Finset (ExceptionalOn E levels)).filter (fun v => v.1.val.val = z.val)
      (∑ v ∈ S, W ^ tau (lambda v.1.val v.2) *
        ‖∑ n ∈ J, b n * dephase s A z n *
          RE v.1.val true v.2 (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      (CE * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
      (∑ v ∈ S, W ^ tau (lambda v.1.val v.2) *
        ‖∑ n ∈ J, b n * dephase s 1 z n *
          RE v.1.val true v.2 (s * (n : ℤ))‖ ^ 2)
  -- Pascadi A for cusp one, at its smaller manuscript threshold.
  exceptionalFixed : ∀ (levels : Finset ℕ+) (z : ℕ+) (s : ℤ),
    s = 1 ∨ s = -1 → ∀ L : ℝ, 1 / 2 ≤ L →
    ∀ (J : Finset ℕ) (b : ℕ → ℂ), (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      (∑ v ∈ (univ : Finset (ExceptionalOn E levels)).filter (fun v => v.1.val.val = z.val),
        (max 1 ((z.val : ℝ) / L)) ^ tau (lambda v.1.val v.2) *
          ‖∑ n ∈ J, b n * RE v.1.val true v.2 (s * (n : ℤ))‖ ^ 2) ≤
      (CA * ((z.val : ℝ) * L) ^ δ) * (1 + L / (z.val : ℝ)) * ∑ n ∈ J, ‖b n‖ ^ 2
  -- Pascadi J, full classical interval and one phase, on the restriction
  -- of the same infinity family to the finite level set.
  exceptionalAverage : ∀ (levels : Finset ℕ+) (J : Finset ℕ) (N Q ω : ℝ),
    1 / 2 ≤ N → 1 / 2 ≤ Q → (∀ m : ℕ, m ∈ J ↔ (m : ℝ) ∈ Set.Ioc N (2 * N)) →
    levelEnergy J ω (threshold N Q)
      (fun v : ExceptionalOn E levels => tau (lambda v.1.val v.2))
      (fun v n => RE v.1.val false v.2 (n : ℤ)) (fun v => v.1.val.val) Q ≤
      (CJ * (Q * N) ^ δ) * N * (N + Q)

private theorem owner_bound {Q : ℝ} (hQ : 1 ≤ Q) {j : ℕ}
    (hj : j ∈ dyadicIndexCarrier ⌊2 * Q⌋₊) : ((2 : ℕ)^j : ℝ) ≤ 2 * Q := by
  have hF : 0 < ⌊2 * Q⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hJ : j ≤ (⌊2 * Q⌋₊ : ℕ).log2 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hP : (2 : ℕ)^j ≤ ⌊2 * Q⌋₊ := by
    apply (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hJ).trans
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hF.ne'
  exact (show ((2 : ℕ)^j : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hP).trans
    (Nat.floor_le (by linarith))

set_option maxHeartbeats 2000000 in
/-- The frozen Medium estimate relative to its explicitly stated classical
spectral inputs, with the signed block bound derived at its original cutoff. -/
theorem f041RestrictedMedium_of_classical_spectral_inputs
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
      (min (1 / 4 : ℝ) (((σ / 280) / 8) / (44 * (κ + 120))))) :
    RestrictedMediumTarget F := by
  let ε := σ / 280
  let η := (ε / 4) / (budgetOrder J₀ : ℝ)
  let δ := min (1 / 4 : ℝ) ((ε / 8) / (44 * (κ + 120)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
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
  obtain ⟨Cx, hCx, hPacket⟩ := f041ActualFullCusp_packet_estimate_of_native_classical_losses J₀ hJ
  let Creg : ℝ := hClassical.Creg
  let CR : ℝ := hClassical.CR
  let CE : ℝ := hClassical.CE
  let CA : ℝ := hClassical.CA
  let CJ : ℝ := hClassical.CJ
  let DN : ℝ := hClassical.DN
  let DM : ℝ := hClassical.DM
  let K := 2*((2*256^2*1540^2:ℝ)*Creg^2*((4*CR*DN)*DM)*(1+28*(κ+120)/(ε/8))^2 +
    256*Cx^2*((6*CE*CA)*CJ)*(2*(1+28*(κ+120)/(ε/16))^2)*(2+Real.log 5+9/(ε/32))^2)
  have hK : 0 ≤ K := by dsimp [K,CR,CE,CA,CJ,DN,DM]; positivity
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
    hClassical.CA.coe_nonneg hClassical.CJ.coe_nonneg hClassical.DN.coe_nonneg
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
  · intro lower ω
    let Q := classicalLevelScale Z lower
    let N := classicalMScale r
    obtain ⟨hQ, _, hQZ⟩ := classicalLevelScale_bounds hZ1 lower
    obtain ⟨hN, _, hNP⟩ := classicalMScale_bounds r
    have hNP' : N ≤ P₀ := by
      simpa only [N, P₀, Nat.cast_pow, Nat.cast_ofNat] using hNP
    have hN0 : 0 ≤ N := le_trans (by norm_num) hN
    have hQ0 : 0 ≤ Q := le_trans (by norm_num) hQ
    have hscale : (Q*N)^δ ≤ (Z*P₀)^δ := Real.rpow_le_rpow (mul_nonneg hQ0 hN0)
      (mul_le_mul hQZ hNP' hN0 hZ.le) hδ
    refine (hClassical.exceptionalAverage levels (fullBlock r) N Q ω hN hQ
      (fullBlock_classical_support r)).trans ?_
    have hCJ : 0 ≤ CJ := hClassical.CJ.coe_nonneg
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hscale hCJ) hNP' hN0
        (mul_nonneg hCJ (by positivity)))
      (add_le_add hNP' hQZ) (add_nonneg hN0 hQ0) (by positivity)
  · exact hTrace

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
