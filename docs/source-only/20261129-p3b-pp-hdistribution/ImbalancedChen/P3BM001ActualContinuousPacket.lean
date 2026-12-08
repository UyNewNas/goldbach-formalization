import ImbalancedChen.Part3ActualContinuousCoprimeRemoval
import ImbalancedChen.Part3ActualContinuousPacketGram
import ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
import ImbalancedChen.P3BM001ResidueSubpower
import Batteries.Tactic.OpenPrivate

/-! Coprime removal on the actual full continuous cusp family. The same
original finite coefficients, cusp-one phases and signed frequencies occur
on both sides. No discrete spectral estimate is proved here. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Complex Set Finset MeasureTheory
open scoped BigOperators MatrixGroups
open ActualContinuousCoprimeRemoval20261208
open OriginalContinuousCuspGram20261110
open ActualYoungFormalClass20261110 ActualYoungCriticalProjection20261110
open ActualContinuousClassFourier20261110 ActualOrdinaryContinuousModes20261110
open ActualCriticalCuspEvaluation20261110 ActualCharacterCompletedFourier20261110
open ActualCharacterOriginalCuspFourier20261110 ActualCuspDenominatorClasses20261110
open ActualYoungDilationInverse20261110 ActualYoungCriticalD20261110
open ActualPrincipalOldformRemoval20261102r ActualPrincipalCuspOneRemoval20261102r
open NormalizedEisensteinPrimeAmplitude20261026b
open GeometricCriticalEisenstein20261123 ActualContinuousCriticalPrefactor20261202
open private native_energy_le_of_channel_rows from ImbalancedChen.Part3ActualContinuousPacketGram
open private dephase from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn

local instance packetBandNe (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1
    (NeZero.pos N))).ne'⟩

private def packetEigen {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : ℕ) (t : ℝ) : ℂ :=
  if q = 1 then normalizedDivisorAmplitude A (criticalPoint t)
  else amplitude χ (A : ℤ) (criticalPoint t)

private theorem packetEigen_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A : ℕ) (t : ℝ) : ‖packetEigen χ A t‖ ≤ (A.divisors.card : ℝ) := by
  by_cases hq : q = 1
  · simpa only [packetEigen, if_pos hq] using principal_multiplier_bound A t
  · simpa only [packetEigen, if_neg hq, Int.natAbs_natCast, criticalPoint,
      mul_comm I] using realized_amplitude_critical_bound χ (A : ℤ) t

private theorem infR_removal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (e : ℕ+) (A n : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hA : 0 < A) (hn : 0 < n) (hAe : A.Coprime (e : ℕ))
    (hAn : A.Coprime n) (t : ℝ) :
    infR χ e (ε * (A : ℤ) * (n : ℤ)) t =
      packetEigen χ A t * infR χ e (ε * (n : ℤ)) t := by
  have ha (r : ℕ) : (ε * (r : ℤ)).natAbs = r := by
    rcases hε with rfl | rfl <;> simp
  have haAn : (ε * (A : ℤ) * (n : ℤ)).natAbs = A * n := by
    simpa only [Nat.cast_mul, mul_assoc] using ha (A * n)
  by_cases hq : q = 1
  · simp only [infR, packetEigen, if_pos hq, haAn, ha]
    rw [principal_dilation_removal e A n e.pos hAe hAn]
    ring
  · simp only [infR, packetEigen, if_neg hq]
    rw [character_infinity_removal χ e A n ε hε hA hn hAe hAn]
    ring

private theorem sourceCuspPhase_neg_mul_self (N : ℕ) (n : ℤ) :
    sourceCuspPhase N (-n) * sourceCuspPhase N n = 1 := by
  unfold sourceCuspPhase
  simp only [Int.cast_neg, neg_div, mul_neg, Complex.exp_neg]
  exact inv_mul_cancel₀ (Complex.exp_ne_zero _)

private theorem dilation_coprime_removal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 0 < N)
    (d : ℕ+) (hle : q ^ 2 * (d : ℕ) ∣ N) (A n : ℕ)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hA : 0 < A) (hn : 0 < n)
    (hAN : A.Coprime N) (hAn : A.Coprime n) (t : ℝ) :
    sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))) *
        dilationR χ N hN d hle true (ε * (A : ℤ) * (n : ℤ)) t =
      packetEigen χ A t *
        (sourceCuspPhase N (-(ε * (n : ℤ))) *
          dilationR χ N hN d hle true (ε * (n : ℤ)) t) := by
  let e := complement N q hN (NeZero.pos q) d hle
  have he : (e : ℕ) ∣ N := Nat.div_dvd_of_dvd hle
  have H := infR_removal χ e A n ε hε hA hn (hAN.of_dvd_right he) hAn t
  have cancel (m : ℤ) :
      sourceCuspPhase N (-m) * dilationR χ N hN d hle true m t =
        χ (-1 : ZMod q) * infR χ e m t := by
    simp only [dilationR, if_true, cuspR, ← mul_assoc,
      sourceCuspPhase_neg_mul_self, one_mul, e]
  rw [cancel, cancel, H]
  ring

private def channelEigen {N : ℕ} [NeZero N] (i : CharacterSlots N)
    (A : ℕ) (t : ℝ) : ℂ :=
  letI : NeZero i.2.conductor := ⟨i.2.conductor_ne_zero⟩
  packetEigen i.2.primitiveCharacter A t

private theorem channel_coefficient_removal {N : ℕ} [NeZero N]
    (i : CharacterSlots N) (A n : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hA : 0 < A) (hn : 0 < n) (hAN : A.Coprime N) (hAn : A.Coprime n)
    (t : ℝ) :
    sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))) *
        channelR i true (ε * (A : ℤ) * (n : ℤ)) t =
      channelEigen i A t *
        (sourceCuspPhase N (-(ε * (n : ℤ))) * channelR i true (ε * (n : ℤ)) t) := by
  have : NeZero i.2.conductor := ⟨i.2.conductor_ne_zero⟩
  let S := originalSlot i
  let c := fun d : Div S.L =>
    dilationCoefficient i.2.primitiveCharacter (criticalPoint t) S.j d
  let R := fun (d : Div S.L) (m : ℤ) =>
    dilationR i.2.primitiveCharacter N (NeZero.pos N)
      (dilation S.pos d) (legal S d) true m t
  change sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))) *
      (∑ d : Div S.L, c d * R d (ε * (A : ℤ) * (n : ℤ))) =
    channelEigen i A t *
      (sourceCuspPhase N (-(ε * (n : ℤ))) *
        (∑ d : Div S.L, c d * R d (ε * (n : ℤ))))
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have H := dilation_coprime_removal i.2.primitiveCharacter N (NeZero.pos N)
    (dilation S.pos d) (legal S d) A n ε hε hA hn hAN hAn t
  change sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))) * R d (ε * (A : ℤ) * (n : ℤ)) =
    channelEigen i A t * (sourceCuspPhase N (-(ε * (n : ℤ))) * R d (ε * (n : ℤ))) at H
  calc
    _ = c d * (sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))) *
        R d (ε * (A : ℤ) * (n : ℤ))) := by ring
    _ = _ := by rw [H]; ring

private theorem native_packet_pointwise (N : ℕ) [NeZero N]
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (A : ℕ) (hA : 0 < A)
    (hAN : A.Coprime N) (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) (t : ℝ) :
    (∑ a : Parameters N, ‖∑ n ∈ J,
      b n * sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))) *
        nativeR a true (ε * (A : ℤ) * (n : ℤ)) t‖ ^ 2) ≤
      (A.divisors.card : ℝ) ^ 2 *
        ∑ a : Parameters N, ‖∑ n ∈ J,
          b n * sourceCuspPhase N (-(ε * (n : ℤ))) *
            nativeR a true (ε * (n : ℤ)) t‖ ^ 2 := by
  classical
  have hf : ActualContinuousGeneratorColumns20261112.parameterFintype N =
      (Sigma.instFintype : Fintype (Parameters N)) := Subsingleton.elim _ _
  rw [hf]
  apply native_energy_le_of_channel_rows N A t true J
    (fun n => b n * sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))))
    (fun n => b n * sourceCuspPhase N (-(ε * (n : ℤ))))
    (fun n => ε * (A : ℤ) * (n : ℤ)) (fun n => ε * (n : ℤ))
    (fun i => channelEigen i A t)
  · intro i
    unfold markedRow
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have H := channel_coefficient_removal i A n ε hε hA (hJ n hn).1 hAN
      (hJ n hn).2.symm t
    calc
      _ = b n * (sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))) *
        channelR i true (ε * (A : ℤ) * (n : ℤ)) t) := by ring
      _ = _ := by rw [H]; ring
  · intro i
    have : NeZero i.2.conductor := ⟨i.2.conductor_ne_zero⟩
    exact packetEigen_bound i.2.primitiveCharacter A t

private theorem cusp_phase_eq_dephase (N A n : ℕ) (ε : ℤ) :
    sourceCuspPhase N (-(ε * (A : ℤ) * (n : ℤ))) = dephase ε A N n := by
  unfold sourceCuspPhase dephase P3Period64NativeReconstructionSourceOnly.e
  congr 1
  push_cast
  ring

/-- Original continuous packet at each height, on the same printed rows
and complete native cusp family. The exact loss is the divisor square. -/
theorem continuous_packet_pointwise (N : ℕ) [NeZero N]
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (A : ℕ) (hA : 0 < A)
    (hAN : A.Coprime N) (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A) (t : ℝ) :
    (∑ a : Parameters N, ‖∑ n ∈ J, b n * dephase ε A N n *
      printedR a true (ε * (A : ℤ) * (n : ℤ)) t‖ ^ 2) ≤
      (A.divisors.card : ℝ) ^ 2 *
        ∑ a : Parameters N, ‖∑ n ∈ J, b n * dephase ε 1 N n *
          printedR a true (ε * (n : ℤ)) t‖ ^ 2 := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hA0 : (A : ℤ) ≠ 0 := by exact_mod_cast hA.ne'
  have H := native_packet_pointwise N ε hε A hA hAN J b hJ t
  have hrow (a : Parameters N) (w : ℕ → ℂ) (ind : ℕ → ℤ)
      (hind : ∀ n ∈ J, ind n ≠ 0) :
      (∑ n ∈ J, w n * nativeR a true (ind n) t) =
        gammaScale (criticalPoint t) * ∑ n ∈ J, w n * printedR a true (ind n) t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [nativeR_eq_geometric a true (ind n) (hind n hn)]
    ring
  have hAn (n : ℕ) (hn : n ∈ J) : ε * (A : ℤ) * (n : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hε0 hA0) (by exact_mod_cast (hJ n hn).1.ne')
  have hn (n : ℕ) (hn : n ∈ J) : ε * (n : ℤ) ≠ 0 :=
    mul_ne_zero hε0 (by exact_mod_cast (hJ n hn).1.ne')
  simp_rw [hrow _ _ _ hAn, hrow _ _ _ hn, norm_mul, mul_pow,
    cusp_phase_eq_dephase] at H
  have hreduced (n : ℕ) : sourceCuspPhase N (-(ε * (n : ℤ))) = dephase ε 1 N n := by
    simpa only [Nat.cast_one, mul_one] using cusp_phase_eq_dephase N 1 n ε
  simp_rw [hreduced] at H
  simp only [← Finset.mul_sum] at H
  have hγ : 0 < ‖gammaScale (criticalPoint t)‖ ^ 2 := by
    have he : ‖gammaScale (criticalPoint t)‖ ^ 2 = Real.cosh (Real.pi * t) := by
      simpa only [gammaScale] using critical_prefactor_norm_sq t
    rw [he]
    exact Real.cosh_pos _
  rw [mul_left_comm ((A.divisors.card : ℝ) ^ 2)] at H
  exact (mul_le_mul_iff_right₀ hγ).mp H


open Classical Finset MeasureTheory
open scoped BigOperators ENNReal NNReal
open ActualCuspDenominatorClasses20261110 (Parameters)
open ActualContinuousClassFourier20261110
open GeometricCriticalEisenstein20261123
open RegularPositiveMeasureExhaustion20261102

open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
open private embedCusp embedCusp_measurableEmbedding
  from ImbalancedChen.P3BM001ActualSquareE2W4DrappeauSignedTrace

attribute [local instance] cuspMeasurable cuspSingleton sumSingleton

/-- The unchanged discrete part of the original regularMeasure.  Its two
weights remain 1/cosh(pi*t) and 1/(2*pi), respectively. -/
def regularDiscreteMeasure {z : ℕ} {M H : Type*}
    [MeasurableSpace M] [MeasurableSpace H]
    (t : M → ℝ) : Measure (Index z M H) :=
  (Measure.sum fun v : M =>
    ENNReal.ofReal (1 / Real.cosh (Real.pi * t v)) • Measure.dirac (.inl v)) +
  (Measure.sum fun v : H =>
    ENNReal.ofReal (1 / (2 * Real.pi)) • Measure.dirac (.inr (.inl v)))

/-- Only the original regularSieve's MemLp conjunct is needed for a finite
packet.  The singleton interval is [|m|-1/2, 2*(|m|-1/2)], with the original
open lower endpoint.  No dyadic loss or cardinality factor is introduced. -/
private theorem regularPacket_memLp_of_sieve
    {M H : Type} [MeasurableSpace M] [MeasurableSpace H]
    (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
    (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
    (hSieve : ∀ (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ),
      (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      MemLp (fun v : Index z M H =>
        ∑ n ∈ J, b n * signedRow z RM RH true v (s * (n : ℤ))) 2
        ((regularMeasure t).restrict (spectralCut (regularHeight t k) V)))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (V : ℝ) (hV : 1 ≤ V)
    (A : ℕ) (hA : 0 < A) (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n) :
    MemLp (fun v : Index z M H =>
      ∑ n ∈ J, b n * dephase s A z n *
        signedRow z RM RH true v (s * (A : ℤ) * (n : ℤ))) 2
      ((regularMeasure t).restrict (spectralCut (regularHeight t k) V)) := by
  have localLp (m : ℤ) (hm : m ≠ 0) :
      MemLp (fun v : Index z M H => signedRow z RM RH true v m) 2
        ((regularMeasure t).restrict (spectralCut (regularHeight t k) V)) := by
    let L : ℝ := (m.natAbs : ℝ) - 1 / 2
    have hAbs : (1 : ℝ) ≤ m.natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr hm
    have hL : 1 / 2 ≤ L := by dsimp [L]; linarith
    have hSign : m.sign = 1 ∨ m.sign = -1 := by
      rcases lt_or_gt_of_ne hm with hm | hm
      · exact Or.inr (Int.sign_eq_neg_one_of_neg hm)
      · exact Or.inl (Int.sign_eq_one_of_pos hm)
    have hsupp (n : ℕ) (hn : n ∈ ({m.natAbs} : Finset ℕ)) :
        (n : ℝ) ∈ Set.Ioc L (2 * L) := by
      rw [mem_singleton.mp hn]
      dsimp [L]
      exact ⟨by linarith, by linarith⟩
    simpa only [sum_singleton, one_mul, Int.sign_mul_natAbs] using
      hSieve m.sign hSign V L hV hL {m.natAbs} (fun _ => 1) hsupp
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hA0 : (A : ℤ) ≠ 0 := by exact_mod_cast hA.ne'
  exact memLp_finsetSum J fun n hn =>
    (localLp _ (mul_ne_zero (mul_ne_zero hs0 hA0)
      (by exact_mod_cast (hJ n hn).ne'))).const_mul (b n * dephase s A z n)

/-- The existing map/sum measure formulas, applied to the original finite
cusp family.  The measure on the real line is exactly dt/pi. -/
private theorem continuous_sum_integral
    {M H : Type*} [MeasurableSpace M] [MeasurableSpace H]
    (z : ℕ+) (F : Index z M H → ℝ)
    (hF : Integrable F (Measure.sum fun c : Parameters z =>
      Measure.map (embedCusp M H c)
        (ENNReal.ofReal (1 / Real.pi) • volume))) :
    Integrable (fun u : ℝ => ∑ c : Parameters z, F (embedCusp M H c u))
        (ENNReal.ofReal (1 / Real.pi) • volume) ∧
    (∫ v, F v ∂(Measure.sum fun c : Parameters z =>
      Measure.map (embedCusp M H c)
        (ENNReal.ofReal (1 / Real.pi) • volume))) =
      ∫ u, (∑ c : Parameters z, F (embedCusp M H c u))
        ∂(ENNReal.ofReal (1 / Real.pi) • volume) := by
  let ν : Measure ℝ := ENNReal.ofReal (1 / Real.pi) • volume
  let μE (c : Parameters z) : Measure (Index z M H) :=
    Measure.map (embedCusp M H c) ν
  have hFc (c : Parameters z) : Integrable F (μE c) :=
    hF.mono_measure (Measure.le_sum μE c)
  have hPull (c : Parameters z) :
      Integrable (fun u : ℝ => F (embedCusp M H c u)) ν :=
    (embedCusp_measurableEmbedding c).integrable_map_iff.mp (hFc c)
  refine ⟨integrable_finsetSum Finset.univ (fun c _ => hPull c), ?_⟩
  change (∫ v, F v ∂Measure.sum μE) =
    ∫ u, (∑ c : Parameters z, F (embedCusp M H c u)) ∂ν
  calc
    (∫ v, F v ∂Measure.sum μE) =
        ∑ c : Parameters z, ∫ v, F v ∂μE c := by
      rw [integral_sum_measure hF, tsum_fintype]
    _ = ∑ c : Parameters z, ∫ u, F (embedCusp M H c u) ∂ν := by
      apply Finset.sum_congr rfl
      intro c _
      change (∫ v, F v ∂Measure.map (embedCusp M H c) ν) =
        ∫ u, F (embedCusp M H c u) ∂ν
      rw [(embedCusp_measurableEmbedding (M := M) (H := H) c).integral_map]
    _ = ∫ u, (∑ c : Parameters z, F (embedCusp M H c u)) ∂ν :=
      (integral_finsetSum Finset.univ (fun c _ => hPull c)).symm

/-- The exact sum-measure assembly.  Pointwise continuous energy may couple
all cusps, so this lemma sums the cusp integrals before applying the bound.
In particular it makes no unjustified per-cusp comparison. -/
private theorem regularPacket_integral_combine
    {M H : Type} [Countable M] [Countable H]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (z : ℕ+) (t : M → ℝ) (k : H → ℕ) (V L : ℝ)
    (F G : Index z M H → ℂ)
    (hF : Integrable (fun v => ‖F v‖ ^ 2)
      ((regularMeasure t).restrict (spectralCut (regularHeight t k) V)))
    (hG : Integrable (fun v => ‖G v‖ ^ 2)
      ((regularMeasure t).restrict (spectralCut (regularHeight t k) V)))
    (hDiscrete :
      (∫ v in spectralCut (regularHeight t k) V, ‖F v‖ ^ 2
        ∂regularDiscreteMeasure t) ≤
      L * (∫ v in spectralCut (regularHeight t k) V, ‖G v‖ ^ 2
        ∂regularDiscreteMeasure t))
    (hContinuous : ∀ u : ℝ,
      (∑ c : Parameters z, ‖F (embedCusp M H c u)‖ ^ 2) ≤
        L * (∑ c : Parameters z, ‖G (embedCusp M H c u)‖ ^ 2)) :
    (∫ v in spectralCut (regularHeight t k) V, ‖F v‖ ^ 2
      ∂regularMeasure t) ≤
    L * (∫ v in spectralCut (regularHeight t k) V, ‖G v‖ ^ 2
      ∂regularMeasure t) := by
  let C : Set (Index z M H) := spectralCut (regularHeight t k) V
  have hHeight : Measurable (regularHeight (z := z.val) t k) :=
    (measurable_of_countable t).sumElim
      ((measurable_of_countable (fun v : H => (k v : ℝ) - 1)).sumElim measurable_snd)
  have hC : MeasurableSet C := measurableSet_spectralCut hHeight V
  let F₀ : Index z M H → ℝ := C.indicator (fun v => ‖F v‖ ^ 2)
  let G₀ : Index z M H → ℝ := C.indicator (fun v => ‖G v‖ ^ 2)
  let μD : Measure (Index z M H) := regularDiscreteMeasure t
  let μE (c : Parameters z) : Measure (Index z M H) :=
    Measure.map (embedCusp M H c) (ENNReal.ofReal (1 / Real.pi) • volume)
  have iF : Integrable F₀ (μD + Measure.sum μE) :=
    (integrable_indicator_iff hC).mpr hF
  have iG : Integrable G₀ (μD + Measure.sum μE) :=
    (integrable_indicator_iff hC).mpr hG
  have iFD : Integrable F₀ μD := iF.left_of_add_measure
  have iGD : Integrable G₀ μD := iG.left_of_add_measure
  have iFC : Integrable F₀ (Measure.sum μE) := iF.right_of_add_measure
  have iGC : Integrable G₀ (Measure.sum μE) := iG.right_of_add_measure
  obtain ⟨iFS, eF⟩ := continuous_sum_integral z F₀ iFC
  obtain ⟨iGS, eG⟩ := continuous_sum_integral z G₀ iGC
  have hPoint (u : ℝ) :
      (∑ c : Parameters z, F₀ (embedCusp M H c u)) ≤
        L * (∑ c : Parameters z, G₀ (embedCusp M H c u)) := by
    by_cases hu : |u| ≤ V
    · simpa [F₀, G₀, C, spectralCut, regularHeight, embedCusp, hu] using hContinuous u
    · simp [F₀, G₀, C, spectralCut, regularHeight, embedCusp, hu]
  have hCont : (∫ v, F₀ v ∂Measure.sum μE) ≤
      L * (∫ v, G₀ v ∂Measure.sum μE) := by
    rw [eF, eG, ← integral_const_mul]
    exact integral_mono iFS (iGS.const_mul L) hPoint
  have hDisc : (∫ v, F₀ v ∂μD) ≤ L * (∫ v, G₀ v ∂μD) := by
    simpa only [F₀, G₀, integral_indicator hC] using hDiscrete
  calc
    (∫ v in spectralCut (regularHeight t k) V, ‖F v‖ ^ 2 ∂regularMeasure t) =
        ∫ v, F₀ v ∂(μD + Measure.sum μE) := (integral_indicator hC).symm
    _ = (∫ v, F₀ v ∂μD) + (∫ v, F₀ v ∂Measure.sum μE) :=
      integral_add_measure iFD iFC
    _ ≤ L * (∫ v, G₀ v ∂μD) + L * (∫ v, G₀ v ∂Measure.sum μE) :=
      add_le_add hDisc hCont
    _ = L * (∫ v, G₀ v ∂(μD + Measure.sum μE)) := by
      rw [integral_add_measure iGD iGC, mul_add]
    _ = L * (∫ v in spectralCut (regularHeight t k) V, ‖G v‖ ^ 2
        ∂regularMeasure t) := by
      rw [integral_indicator hC]
      rfl

/-- Private integration adapter for the original regularPacket field.
The final application must supply hContinuous from the actual printed-row
proof, and hSieve from the original regularSieve field.  Only hDiscrete
is the remaining registered external packet input. -/
private theorem regularPacket_of_discrete_and_pointwise_continuous
    {M H : Type} [Countable M] [Countable H]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
    (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
    (hSieve : ∀ (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L →
      ∀ (J : Finset ℕ) (b : ℕ → ℂ),
      (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
      MemLp (fun v : Index z M H =>
        ∑ n ∈ J, b n * signedRow z RM RH true v (s * (n : ℤ))) 2
        ((regularMeasure t).restrict (spectralCut (regularHeight t k) V)))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (V : ℝ) (hV : 1 ≤ V)
    (A : ℕ) (hA : 0 < A) (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n) (L : ℝ)
    (hDiscrete :
      (∫ v in spectralCut (regularHeight t k) V,
        ‖∑ n ∈ J, b n * dephase s A z n *
          signedRow z RM RH true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
        ∂regularDiscreteMeasure t) ≤
      L * (∫ v in spectralCut (regularHeight t k) V,
        ‖∑ n ∈ J, b n * dephase s 1 z n *
          signedRow z RM RH true v (s * (n : ℤ))‖ ^ 2
        ∂regularDiscreteMeasure t))
    (hContinuous : ∀ u : ℝ,
      (∑ c : Parameters z,
        ‖∑ n ∈ J, b n * dephase s A z n *
          signedRow z RM RH true (embedCusp M H c u)
            (s * (A : ℤ) * (n : ℤ))‖ ^ 2) ≤
      L * (∑ c : Parameters z,
        ‖∑ n ∈ J, b n * dephase s 1 z n *
          signedRow z RM RH true (embedCusp M H c u) (s * (n : ℤ))‖ ^ 2)) :
    (∫ v in spectralCut (regularHeight t k) V,
      ‖∑ n ∈ J, b n * dephase s A z n *
        signedRow z RM RH true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
      ∂regularMeasure t) ≤
    L * (∫ v in spectralCut (regularHeight t k) V,
      ‖∑ n ∈ J, b n * dephase s 1 z n *
        signedRow z RM RH true v (s * (n : ℤ))‖ ^ 2
      ∂regularMeasure t) := by
  have hLpA := regularPacket_memLp_of_sieve z t k RM RH hSieve s hs V hV A hA J b hJ
  have hLp1 := regularPacket_memLp_of_sieve z t k RM RH hSieve s hs V hV 1
    (by decide : 0 < (1 : ℕ)) J b hJ
  simp only [Nat.cast_one, mul_one] at hLp1
  exact regularPacket_integral_combine z t k V L _ _
    (hLpA.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    (hLp1.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    hDiscrete hContinuous

/-- The original full regular packet follows from the registered discrete
packet input and the proved actual continuous packet.  The new constant is
chosen before every level, finite packet, and spectral family.  This public
statement has no continuous packet hypothesis.

The pointwise supplier uses the actual physical continuous coefficients. -/
theorem regularPacket_of_discrete (CR : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C : ℝ≥0, CR ≤ C ∧
    ∀ {M H : Type} [Countable M] [Countable H]
      [MeasurableSpace M] [MeasurableSingletonClass M]
      [MeasurableSpace H] [MeasurableSingletonClass H]
      (z : ℕ+) (t : M → ℝ) (k : H → ℕ)
      (RM : Bool → M → ℤ → ℂ) (RH : Bool → H → ℕ → ℂ)
      (_hSieve : ∀ (s : ℤ), s = 1 ∨ s = -1 →
        ∀ (V L : ℝ), 1 ≤ V → 1 / 2 ≤ L →
        ∀ (J : Finset ℕ) (b : ℕ → ℂ),
        (∀ n ∈ J, (n : ℝ) ∈ Set.Ioc L (2 * L)) →
        MemLp (fun v : Index z M H =>
          ∑ n ∈ J, b n * signedRow z RM RH true v (s * (n : ℤ))) 2
          ((regularMeasure t).restrict (spectralCut (regularHeight t k) V)))
      (s : ℤ) (_hs : s = 1 ∨ s = -1) (V : ℝ) (_hV : 1 ≤ V)
      (A : ℕ) (_hA : 0 < A) (_hAN : A.Coprime z.val)
      (J : Finset ℕ) (b : ℕ → ℂ)
      (_hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A),
      (∫ v in spectralCut (regularHeight t k) V,
        ‖∑ n ∈ J, b n * dephase s A z n *
          signedRow z RM RH true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
        ∂regularDiscreteMeasure t) ≤
      ((CR : ℝ) * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
        (∫ v in spectralCut (regularHeight t k) V,
          ‖∑ n ∈ J, b n * dephase s 1 z n *
            signedRow z RM RH true v (s * (n : ℤ))‖ ^ 2
          ∂regularDiscreteMeasure t) →
      (∫ v in spectralCut (regularHeight t k) V,
        ‖∑ n ∈ J, b n * dephase s A z n *
          signedRow z RM RH true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
        ∂regularMeasure t) ≤
      ((C : ℝ) * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
        (∫ v in spectralCut (regularHeight t k) V,
          ‖∑ n ∈ J, b n * dephase s 1 z n *
            signedRow z RM RH true v (s * (n : ℤ))‖ ^ 2
          ∂regularMeasure t) := by
  obtain ⟨D, hD, hDiv⟩ := divisor_pow_subpower 2
    (epsilon := (7 / 32 : ℝ)) (by norm_num)
  let D₀ : ℝ≥0 := ⟨D, hD.le⟩
  let C : ℝ≥0 := max CR D₀
  have hCR : CR ≤ C := le_max_left _ _
  have hDC : D ≤ (C : ℝ) := by
    exact_mod_cast (show D₀ ≤ C from le_max_right _ _)
  have hCR' : (CR : ℝ) ≤ (C : ℝ) := by exact_mod_cast hCR
  refine ⟨C, hCR, ?_⟩
  intro M H instCM instCH instMM instSM instMH instSH
    z t k RM RH hSieve s hs V hV A hA hAN J b hJ hDiscrete
  have : NeZero z.val := ⟨z.property.ne'⟩
  let L : ℝ := ((C : ℝ) * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ)
  have hz1 : (1 : ℝ) ≤ z.val := by
    exact_mod_cast (Nat.succ_le_iff.mpr z.property)
  have hA1 : (1 : ℝ) ≤ A := by
    exact_mod_cast (Nat.succ_le_iff.mpr hA)
  have hzA1 : (1 : ℝ) ≤ (z.val : ℝ) * A := by
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (z.val : ℝ) * A :=
        mul_le_mul hz1 hA1 zero_le_one (zero_le_one.trans hz1)
  have hpow1 : 1 ≤ ((z.val : ℝ) * A) ^ δ := Real.one_le_rpow hzA1 hδ
  have hpow0 : 0 ≤ ((z.val : ℝ) * A) ^ δ := zero_le_one.trans hpow1
  have hApow0 : 0 ≤ (A : ℝ) ^ (7 / 32 : ℝ) := by positivity
  have hDivL : (A.divisors.card : ℝ) ^ 2 ≤ L := by
    have hDscale : D ≤ (C : ℝ) * ((z.val : ℝ) * A) ^ δ :=
      hDC.trans (le_mul_of_one_le_right C.coe_nonneg hpow1)
    exact (hDiv A hA).trans (mul_le_mul_of_nonneg_right hDscale hApow0)
  have hCRL :
      ((CR : ℝ) * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) ≤ L :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCR' hpow0) hApow0
  apply regularPacket_of_discrete_and_pointwise_continuous z t k RM RH hSieve
    s hs V hV A hA J b (fun n hn => (hJ n hn).1) L
  · exact hDiscrete.trans (mul_le_mul_of_nonneg_right hCRL
      (integral_nonneg fun _ => sq_nonneg _))
  · intro u
    have hPointwise := continuous_packet_pointwise z.val s hs A hA hAN J b hJ u
    have hEnergy : 0 ≤ ∑ c : Parameters z,
        ‖∑ n ∈ J, b n * dephase s 1 z n *
          printedR c true (s * (n : ℤ)) u‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hPointwise' := hPointwise.trans (mul_le_mul_of_nonneg_right hDivL hEnergy)
    simpa only [signedRow, row, embedCusp] using hPointwise'

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
