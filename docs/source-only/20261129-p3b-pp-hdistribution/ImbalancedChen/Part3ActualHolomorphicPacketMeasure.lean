import ImbalancedChen.Part3ActualHolomorphicPacketAssembly
import ImbalancedChen.P3BM001ActualContinuousPacket

/-! The original holomorphic atoms on the existing complete Petersson bases.
Only the finite-height H summand is assembled here. The original classical
oldspace facts stay explicit, and the M part and final CR stay open. -/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
noncomputable section
open Complex Set Finset MeasureTheory
open scoped BigOperators ENNReal NNReal MatrixGroups
open OriginalHolomorphicPeterssonSpace20261112 (Forms BasisIndex formsBasis)
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalHolomorphicCuspFrames20261110 (sieveCoeff)
open ActualContinuousPoincarePairing20261110 (originalFrame)
open ActualHolomorphicPacket20261209
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open RegularPositiveMeasureExhaustion20261102
open private regularHeight signedRow dephase
  from ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn
attribute [local instance] cuspMeasurable cuspSingleton sumSingleton

/-- The literal complete index used by the existing holSpectrum. -/
abbrev HolomorphicIndex (N : ℕ) [NeZero N] := Σ j : ℕ, BasisIndex N (j + 1)

local instance holomorphicMeasurable (N : ℕ) [NeZero N] :
    MeasurableSpace (HolomorphicIndex N) := ⊤
local instance holomorphicSingleton (N : ℕ) [NeZero N] :
    MeasurableSingletonClass (HolomorphicIndex N) := ⟨fun _ => trivial⟩

def holomorphicWeight (N : ℕ) [NeZero N] (v : HolomorphicIndex N) : ℕ :=
  2 * v.1 + 2

/-- Both original observing cusps, with the same printed normalization. -/
def holomorphicRow (N : ℕ) [NeZero N] (one : Bool)
    (v : HolomorphicIndex N) (n : ℕ) : ℂ :=
  (Real.sqrt (((2 * v.1 + 1).factorial : ℝ) /
    (4 * Real.pi) ^ (2 * v.1 + 1)) : ℂ) *
      sieveCoeff N (NeZero.pos N) (v.1 + 1)
        (formsBasis N (v.1 + 1) v.2) (originalFrame one) n

/-- Exactly the H summand of the existing regularMeasure. -/
def holomorphicMeasure (N : ℕ) [NeZero N] {M : Type*} [MeasurableSpace M] :
    Measure (Index N M (HolomorphicIndex N)) :=
  Measure.sum fun v : HolomorphicIndex N =>
    ENNReal.ofReal (1 / (2 * Real.pi)) • Measure.dirac (.inr (.inl v))


/-- A finite carrier for the literal original holomorphic height cutoff. -/
private def holomorphicWeights (V : ℝ) : Finset ℕ :=
  (Finset.range (⌈V⌉₊ + 1)).filter
    (fun j => |(2 * (j : ℝ) + 2) - 1| ≤ V)

/-- The original H measure restricted to its original height cutoff has
finite support. Its integral is exactly the full-basis sum at every retained
weight, with the original factor 1/(2*pi). No spectral convergence premise
or integrability hypothesis is needed. -/
private theorem holomorphic_cut_integral
    (N : ℕ) [NeZero N]
    {M : Type} [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (t : M → ℝ) (V : ℝ)
    (F : Index N M (HolomorphicIndex N) → ℝ) :
    Integrable F ((holomorphicMeasure N).restrict
        (spectralCut (regularHeight t (holomorphicWeight N)) V)) ∧
      (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
        F v ∂holomorphicMeasure N) =
        (1 / (2 * Real.pi)) * ∑ j ∈ holomorphicWeights V,
          ∑ i : BasisIndex N (j + 1), F (.inr (.inl ⟨j, i⟩)) := by
  classical
  let C : Set (Index N M (HolomorphicIndex N)) :=
    spectralCut (regularHeight t (holomorphicWeight N)) V
  let T : Finset (HolomorphicIndex N) :=
    (holomorphicWeights V).sigma
      (fun j => (Finset.univ : Finset (BasisIndex N (j + 1))))
  let F₀ : Index N M (HolomorphicIndex N) → ℝ := C.indicator F
  have hWeights (j : ℕ) :
      j ∈ holomorphicWeights V ↔ |(2 * (j : ℝ) + 2) - 1| ≤ V := by
    rw [holomorphicWeights, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have hjR : (j : ℝ) ≤ V := by
      have hheight := (le_abs_self ((2 * (j : ℝ) + 2) - 1)).trans h
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hjceil : j ≤ ⌈V⌉₊ := by
      exact_mod_cast hjR.trans (Nat.le_ceil V)
    exact Nat.lt_succ_of_le hjceil
  have hHeight : Measurable (regularHeight (z := N) t (holomorphicWeight N)) :=
    (measurable_of_countable t).sumElim
      ((measurable_of_countable
        (fun v : HolomorphicIndex N => (holomorphicWeight N v : ℝ) - 1)).sumElim
          measurable_snd)
  have hC : MeasurableSet C := measurableSet_spectralCut hHeight V
  have hmem (p : HolomorphicIndex N) :
      (.inr (.inl p) : Index N M (HolomorphicIndex N)) ∈ C ↔ p ∈ T := by
    simpa [C, spectralCut, regularHeight, holomorphicWeight, T] using
      (hWeights p.1).symm
  have hOutside (p : HolomorphicIndex N) (hp : p ∉ T) :
      F₀ (.inr (.inl p)) = 0 := by
    have hnot : (.inr (.inl p) : Index N M (HolomorphicIndex N)) ∉ C :=
      fun h => hp ((hmem p).mp h)
    simp only [F₀, Set.indicator_of_notMem hnot]
  have hInside (p : HolomorphicIndex N) (hp : p ∈ T) :
      F₀ (.inr (.inl p)) = F (.inr (.inl p)) := by
    have hin := (hmem p).mpr hp
    simp only [F₀, Set.indicator_of_mem hin]
  have hsum : Summable (fun p : HolomorphicIndex N =>
      (ENNReal.ofReal (1 / (2 * Real.pi))).toReal * ‖F₀ (.inr (.inl p))‖) := by
    apply summable_of_hasFiniteSupport
    apply T.finite_toSet.subset
    intro p hp
    by_contra hpT
    exact hp (by simp only [hOutside p hpT, norm_zero, mul_zero])
  have iF₀ : Integrable F₀ (holomorphicMeasure (M := M) N) :=
    integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) hsum
  refine ⟨(integrable_indicator_iff hC).mp iF₀, ?_⟩
  have hw : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  calc
    (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
        F v ∂holomorphicMeasure N) = ∫ v, F₀ v ∂holomorphicMeasure N :=
      (integral_indicator hC).symm
    _ = ∑' p : HolomorphicIndex N,
        (ENNReal.ofReal (1 / (2 * Real.pi))).toReal • F₀ (.inr (.inl p)) :=
      integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    _ = ∑ p ∈ T,
        (ENNReal.ofReal (1 / (2 * Real.pi))).toReal • F₀ (.inr (.inl p)) :=
      tsum_eq_sum (fun p hp => by rw [hOutside p hp]; exact smul_zero _)
    _ = (1 / (2 * Real.pi)) * ∑ p ∈ T, F (.inr (.inl p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hInside p hp]
      simp only [smul_eq_mul, ENNReal.toReal_ofReal hw]
    _ = (1 / (2 * Real.pi)) * ∑ j ∈ holomorphicWeights V,
        ∑ i : BasisIndex N (j + 1), F (.inr (.inl ⟨j, i⟩)) := by
      simp only [T, Finset.sum_sigma]


private theorem holomorphic_row_positive
    (N : ℕ) [NeZero N] {M : Type}
    (RM : Bool → M → ℤ → ℂ) (v : HolomorphicIndex N)
    (n : ℕ) (hn : 0 < n) :
    row (z := N) RM (holomorphicRow N) true (.inr (.inl v)) (n : ℤ) =
      printedCoeffMap N v.1 n (formsBasis N (v.1 + 1) v.2) := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  simp only [row, if_pos hnZ, Int.toNat_natCast]
  rfl

private theorem holomorphic_positive_packet
    (N : ℕ) [NeZero N] {M : Type}
    (RM : Bool → M → ℤ → ℂ) (A : ℕ) (hA : 0 < A)
    (J : Finset ℕ) (b : ℕ → ℂ) (hJ : ∀ n ∈ J, 0 < n)
    (v : HolomorphicIndex N) :
    (∑ n ∈ J, b n * dephase 1 A N n *
      row (z := N) RM (holomorphicRow N) true (.inr (.inl v))
        (1 * (A : ℤ) * (n : ℤ))) =
      packetMap N v.1 A J b (formsBasis N (v.1 + 1) v.2) := by
  rw [packetMap_apply]
  apply Finset.sum_congr rfl
  intro n hn
  have hr : row (z := N) RM (holomorphicRow N) true (.inr (.inl v))
      (1 * (A : ℤ) * (n : ℤ)) =
      printedCoeffMap N v.1 (A * n) (formsBasis N (v.1 + 1) v.2) := by
    simpa only [one_mul, Nat.cast_mul] using
      holomorphic_row_positive N RM v (A * n) (mul_pos hA (hJ n hn))
  rw [hr, printedCoeffMap_apply]
  rfl

private theorem holomorphic_negative_packet
    (N : ℕ) [NeZero N] {M : Type}
    (RM : Bool → M → ℤ → ℂ) (A : ℕ)
    (J : Finset ℕ) (b : ℕ → ℂ) (v : HolomorphicIndex N) :
    (∑ n ∈ J, b n * dephase (-1) A N n *
      row (z := N) RM (holomorphicRow N) true (.inr (.inl v))
        ((-1) * (A : ℤ) * (n : ℤ))) = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  have hn : ¬ (0 : ℤ) < (-1) * (A : ℤ) * (n : ℤ) := by
    nlinarith [mul_nonneg (Int.natCast_nonneg A) (Int.natCast_nonneg n)]
  simp only [row, if_neg hn, mul_zero]

private theorem holomorphic_negative_integral
    (N : ℕ) [NeZero N]
    {M : Type} [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (t : M → ℝ) (RM : Bool → M → ℤ → ℂ) (V : ℝ)
    (A : ℕ) (J : Finset ℕ) (b : ℕ → ℂ) :
    (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
      ‖∑ n ∈ J, b n * dephase (-1) A N n *
        row (z := N) RM (holomorphicRow N) true v ((-1) * (A : ℤ) * (n : ℤ))‖ ^ 2
      ∂holomorphicMeasure N) = 0 := by
  rw [(holomorphic_cut_integral N t V _).2]
  simp only [holomorphic_negative_packet, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, mul_zero]


theorem holomorphic_packet_integral_le
    (Xi : ℝ) (hXi : 0 ≤ Xi) (N : ℕ) [NeZero N]
    {ν : ℕ → Type*} [∀ j, Fintype (ν j)]
    {ι τ : ∀ j, ν j → Type*}
    [∀ j a, Fintype (ι j a)] [∀ j a, Fintype (τ j a)]
    (S : ∀ j, ν j → Submodule ℂ (Forms N (j + 1)))
    (e : ∀ j a, OrthonormalBasis (ι j a) ℂ (S j a))
    (hOrth : ∀ j, Orthonormal ℂ
      (fun p : Σ a, ι j a => (e j p.1 p.2 : Forms N (j + 1))))
    (hSpan : ∀ j, Submodule.span ℂ
      (Set.range (fun p : Σ a, ι j a => (e j p.1 p.2 : Forms N (j + 1)))) = ⊤)
    (f : ∀ j a, τ j a → S j a) (hf : ∀ j a d, ‖f j a d‖ = 1)
    (ξ : ∀ j a, ι j a → τ j a → ℂ)
    (hExpand : ∀ j a i, e j a i = ∑ d, ξ j a i d • f j a d)
    (hCoeff : ∀ j a i d, ‖ξ j a i d‖ ≤ Xi)
    (hCardBasis : ∀ j a, Fintype.card (ι j a) ≤ N.divisors.card)
    (hCardDilations : ∀ j a, Fintype.card (τ j a) ≤ N.divisors.card)
    (A : ℕ) (hA : 0 < A) (hAN : A.Coprime N)
    (lam : ∀ j a, τ j a → ℂ)
    (hLam : ∀ j a d, ‖lam j a d‖ ≤ (A.divisors.card : ℝ))
    (hABL : ∀ j a d (n : ℕ), 0 < n → n.Coprime A →
      sieveCoeff N (NeZero.pos N) (j + 1) (f j a d : Forms N (j + 1))
          cuspOneMatrix (A * n) =
        lam j a d * P3Period64NativeReconstructionSourceOnly.e
          (((A : ℝ) - 1) * n / N) *
          sieveCoeff N (NeZero.pos N) (j + 1) (f j a d : Forms N (j + 1))
            cuspOneMatrix n)
    (J : Finset ℕ) (b : ℕ → ℂ)
    (hJ : ∀ n ∈ J, 0 < n ∧ n.Coprime A)
    {M : Type} [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]
    (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
    (V : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1)

    :
    (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
      ‖∑ n ∈ J, b n * dephase s A N n *
        row (z := N) RM (holomorphicRow N) true v (s * (A : ℤ) * (n : ℤ))‖ ^ 2
      ∂holomorphicMeasure N) ≤
      (Xi ^ 2 * (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2) *
        (∫ v in spectralCut (regularHeight t (holomorphicWeight N)) V,
          ‖∑ n ∈ J, b n * dephase s 1 N n *
            row (z := N) RM (holomorphicRow N) true v (s * ((1 : ℕ) : ℤ) * (n : ℤ))‖ ^ 2
          ∂holomorphicMeasure N) := by
  classical
  rcases hs with rfl | rfl
  · rw [(holomorphic_cut_integral N t V _).2,
      (holomorphic_cut_integral N t V _).2]
    simp_rw [holomorphic_positive_packet N RM A hA J b (fun n hn => (hJ n hn).1),
      holomorphic_positive_packet N RM 1 (by decide) J b (fun n hn => (hJ n hn).1)]
    let L := Xi ^ 2 * (N.divisors.card : ℝ) ^ 3 * (A.divisors.card : ℝ) ^ 2
    have hsum :
        (∑ j ∈ holomorphicWeights V,
          ∑ i, ‖packetMap N j A J b (formsBasis N (j + 1) i)‖ ^ 2) ≤
        L * (∑ j ∈ holomorphicWeights V,
          ∑ i, ‖packetMap N j 1 J b (formsBasis N (j + 1) i)‖ ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ =>
        holomorphic_formsBasis_packet_le Xi hXi N j (S j) (e j) (hOrth j) (hSpan j)
          (f j) (hf j) (ξ j) (hExpand j) (hCoeff j) (hCardBasis j) (hCardDilations j)
          A hA hAN (lam j) (hLam j) (hABL j) J b hJ)
    have hw : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
    exact (mul_le_mul_of_nonneg_left hsum hw).trans_eq
      (mul_left_comm (1 / (2 * Real.pi)) L _)
  · rw [holomorphic_negative_integral N t RM V A J b,
      holomorphic_negative_integral N t RM V 1 J b]
    simp only [mul_zero, le_refl]

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
