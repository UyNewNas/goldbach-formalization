import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace ImbalancedChen
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
variable (suzukiContinuousLowerFactor : ℝ → ℝ)
def primeTupleOwnCubeForm {k : ℕ} (t : Fin (k + 1) → ℝ) : ℝ :=
  (∑ i, t i) + 2 * t (Fin.last k)

/-- Continuous extension of the legal normalized lower residual profile. -/
def primeTupleMinusProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last k)) *
    suzukiContinuousLowerFactor (max 2 ((lambda - ∑ i, t i) / t (Fin.last k)))

def primeOwnCubeGatedProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
  if primeTupleOwnCubeForm t < lambda then primeTupleMinusProfile suzukiContinuousLowerFactor lambda t else 0

namespace VariableEnvelope
def mu : ℝ := 25 / 128

def cap : ℝ := 153 / 256

def A (t : ℝ) : ℝ := (1 + t) / 2
def C (t : ℝ) : ℝ := 57 / 64 - 3 / 2 * t
def B (t : ℝ) : ℝ := cap - 3 / 8 * t

/-- The original three-way minimum, before removing its middle branch. -/
def v (t : ℝ) : ℝ := min (A t) (min ((32 - 34 * t) / 39) (C t))

theorem v_eq_min (t : ℝ) : v t = min (A t) (C t) := by
  have h : min (A t) (C t) ≤ (32 - 34 * t) / 39 := by
    by_cases ht : t ≤ mu
    · exact (min_le_left _ _).trans (by dsimp [A, mu] at *; linarith)
    · exact (min_le_right _ _).trans (by dsimp [C, mu] at *; linarith)
  apply le_antisymm
  · exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
  · exact le_min (min_le_left _ _) (le_min h (min_le_right _ _))

end VariableEnvelope
namespace P1OriginalVariableFourthContinuation
def finiteValues {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) : Finset ℝ :=
  insert seed ((rows.filter eligible).image profile)

theorem finiteValues_nonempty {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) : (finiteValues rows eligible profile seed).Nonempty := by
  exact ⟨seed, Finset.mem_insert_self _ _⟩

def finiteMax {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) : ℝ :=
  (finiteValues rows eligible profile seed).max' (finiteValues_nonempty rows eligible profile seed)

theorem finiteMax_seed_le {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) : seed ≤ finiteMax rows eligible profile seed := by
  exact Finset.le_max' _ seed (Finset.mem_insert_self _ _)

theorem finiteMax_row_le {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed : ℝ) (r : ι) (hr : r ∈ rows) (he : eligible r) :
    profile r ≤ finiteMax rows eligible profile seed := by
  exact Finset.le_max' _ (profile r) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, he⟩, rfl⟩))

theorem finiteMax_le {ι : Type*} (rows : Finset ι) (eligible : ι → Prop)
    (profile : ι → ℝ) (seed upper : ℝ) (hseed : seed ≤ upper)
    (hrow : ∀ r ∈ rows, eligible r → profile r ≤ upper) :
    finiteMax rows eligible profile seed ≤ upper := by
  apply Finset.max'_le
  intro value hv
  rcases Finset.mem_insert.mp hv with h | h
  · simpa only [h] using hseed
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    exact hrow r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2

end P1OriginalVariableFourthContinuation
namespace P1OriginalPrefixRowDecodeSoundness
def maskSlots (rank mask : ℕ) : Finset (Fin rank) :=
  Finset.univ.filter (fun i => Nat.testBit mask i.val)

structure FifthWireRow where
  grid : ℤ
  lo : Fin 5 → ℤ
  mask : ℤ
  vertexGapSum : ℤ
  ratioA : ℤ
  ratioB : ℤ

end P1OriginalPrefixRowDecodeSoundness
namespace P1OriginalFifthRawBoxSelectorEquivalence
open P1OriginalPrefixRowDecodeSoundness
def rawCandidate (e : ℝ) (raw : FifthWireRow) (t : Fin 5 → ℝ) : ℝ :=
  VariableEnvelope.v (∑ i ∈ maskSlots 5 raw.mask.toNat, t i) - 2 * e

end P1OriginalFifthRawBoxSelectorEquivalence
namespace P1LiteralVariableFifthCompactSupplier
abbrev Point := Fin 5 → ℝ
def oldMasks : Finset (Finset (Fin 4)) := Finset.univ.erase ∅

def oldSubsetSum (I : Finset (Fin 4)) (t : Point) : ℝ :=
  ∑ i ∈ I, t i.castSucc

end P1LiteralVariableFifthCompactSupplier
namespace P5OldFifthFrozenUpperSurrogate
open P1OriginalVariableFourthContinuation P1OriginalPrefixRowDecodeSoundness P1OriginalFifthRawBoxSelectorEquivalence P1LiteralVariableFifthCompactSupplier
abbrev Point := Fin 5 → ℝ
abbrev OldMask := Finset (Fin 4)
abbrev ParentPicks := OldMask → Fin 3

/-- The three script choices: the two affine sides of v and its global cap. -/
def pickedUpperPlane (choice : Fin 3) (s : ℝ) : ℝ :=
  if choice.val = 0 then VariableEnvelope.A s
  else if choice.val = 1 then VariableEnvelope.C s
  else VariableEnvelope.cap

def frozenParentUpper (picks : ParentPicks) (t : Point) : ℝ :=
  finiteMax oldMasks (fun _ => True)
    (fun I => pickedUpperPlane (picks I) (oldSubsetSum I t))
    (VariableEnvelope.B (t 2))

def frozenUpperPositiveKernel (picks : ParentPicks) (raw : FifthWireRow)
    (t : Point) : ℝ :=
  max 0
    ((primeOwnCubeGatedProfile suzukiContinuousLowerFactor (rawCandidate 0 raw t) t -
        primeOwnCubeGatedProfile suzukiContinuousLowerFactor (frozenParentUpper picks t) t) *
      ∏ i, 1 / t i)

theorem frozenUpperPositiveKernel_nonneg (picks : ParentPicks)
    (raw : FifthWireRow) (t : Point) :
    0 ≤ frozenUpperPositiveKernel suzukiContinuousLowerFactor picks raw t := by
  exact le_max_left _ _

end P5OldFifthFrozenUpperSurrogate
namespace P5OldFifthFrozenGapConcavity
open VariableEnvelope P1OriginalVariableFourthContinuation P1OriginalPrefixRowDecodeSoundness P1OriginalFifthRawBoxSelectorEquivalence P1LiteralVariableFifthCompactSupplier P5OldFifthFrozenUpperSurrogate
abbrev Point := Fin 5 → ℝ

def mix (w : ℝ) (x y : Point) : Point :=
  fun i => (1 - w) * x i + w * y i

theorem mix_sum {ι : Type*} (S : Finset ι) (index : ι → Fin 5)
    (w : ℝ) (x y : Point) :
    (∑ i ∈ S, mix w x y (index i)) =
      (1 - w) * (∑ i ∈ S, x (index i)) +
        w * (∑ i ∈ S, y (index i)) := by
  simp only [mix, Finset.sum_add_distrib, Finset.mul_sum]

theorem A_mix (w a b : ℝ) :
    VariableEnvelope.A ((1 - w) * a + w * b) =
      (1 - w) * VariableEnvelope.A a + w * VariableEnvelope.A b := by
  dsimp [VariableEnvelope.A]
  ring

theorem C_mix (w a b : ℝ) :
    VariableEnvelope.C ((1 - w) * a + w * b) =
      (1 - w) * VariableEnvelope.C a + w * VariableEnvelope.C b := by
  dsimp [VariableEnvelope.C]
  ring

theorem B_mix (w a b : ℝ) :
    VariableEnvelope.B ((1 - w) * a + w * b) =
      (1 - w) * VariableEnvelope.B a + w * VariableEnvelope.B b := by
  dsimp [VariableEnvelope.B, VariableEnvelope.cap]
  ring

theorem pickedUpperPlane_mix (choice : Fin 3) (w a b : ℝ) :
    pickedUpperPlane choice ((1 - w) * a + w * b) =
      (1 - w) * pickedUpperPlane choice a +
        w * pickedUpperPlane choice b := by
  fin_cases choice
  · simpa [pickedUpperPlane] using A_mix w a b
  · simpa [pickedUpperPlane] using C_mix w a b
  · simp [pickedUpperPlane]
    ring

private theorem v_le_A (s : ℝ) : VariableEnvelope.v s ≤ VariableEnvelope.A s := by
  simpa [VariableEnvelope.v_eq_min] using
    (min_le_left (VariableEnvelope.A s) (VariableEnvelope.C s))

private theorem v_le_C (s : ℝ) : VariableEnvelope.v s ≤ VariableEnvelope.C s := by
  simpa [VariableEnvelope.v_eq_min] using
    (min_le_right (VariableEnvelope.A s) (VariableEnvelope.C s))

/-- The global min of the two affine new-cap planes is concave. -/
theorem v_concave_pair (w a b : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (1 - w) * VariableEnvelope.v a + w * VariableEnvelope.v b ≤
      VariableEnvelope.v ((1 - w) * a + w * b) := by
  have h1 : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hA : (1 - w) * VariableEnvelope.v a + w * VariableEnvelope.v b ≤
      VariableEnvelope.A ((1 - w) * a + w * b) := by
    rw [A_mix]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (v_le_A a) h1)
      (mul_le_mul_of_nonneg_left (v_le_A b) hw0)
  have hC : (1 - w) * VariableEnvelope.v a + w * VariableEnvelope.v b ≤
      VariableEnvelope.C ((1 - w) * a + w * b) := by
    rw [C_mix]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (v_le_C a) h1)
      (mul_le_mul_of_nonneg_left (v_le_C b) hw0)
  rw [VariableEnvelope.v_eq_min ((1 - w) * a + w * b)]
  exact le_min hA hC

theorem oldSubsetSum_mix (I : OldMask) (w : ℝ) (x y : Point) :
    oldSubsetSum I (mix w x y) =
      (1 - w) * oldSubsetSum I x + w * oldSubsetSum I y := by
  exact mix_sum I (fun i : Fin 4 => i.castSucc) w x y

theorem newMaskSum_mix (raw : FifthWireRow) (w : ℝ) (x y : Point) :
    (∑ i ∈ maskSlots 5 raw.mask.toNat, mix w x y i) =
      (1 - w) * (∑ i ∈ maskSlots 5 raw.mask.toNat, x i) +
        w * (∑ i ∈ maskSlots 5 raw.mask.toNat, y i) := by
  exact mix_sum (maskSlots 5 raw.mask.toNat) id w x y

theorem rawCandidate_zero_concave_pair (raw : FifthWireRow)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x y : Point) :
    (1 - w) * rawCandidate 0 raw x + w * rawCandidate 0 raw y ≤
      rawCandidate 0 raw (mix w x y) := by
  simp only [rawCandidate, mul_zero, sub_zero]
  rw [newMaskSum_mix]
  exact v_concave_pair w _ _ hw0 hw1

/-- All 15 fixed old upper planes, plus the B(t3) seed, form a convex max. -/
theorem frozenParentUpper_convex_pair (picks : ParentPicks)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x y : Point) :
    frozenParentUpper picks (mix w x y) ≤
      (1 - w) * frozenParentUpper picks x +
        w * frozenParentUpper picks y := by
  have h1 : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  unfold frozenParentUpper
  apply finiteMax_le
  · have hx := finiteMax_seed_le oldMasks (fun _ => True)
      (fun I => pickedUpperPlane (picks I) (oldSubsetSum I x))
      (VariableEnvelope.B (x 2))
    have hy := finiteMax_seed_le oldMasks (fun _ => True)
      (fun I => pickedUpperPlane (picks I) (oldSubsetSum I y))
      (VariableEnvelope.B (y 2))
    change VariableEnvelope.B ((1 - w) * x 2 + w * y 2) ≤ _
    rw [B_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left hx h1)
      (mul_le_mul_of_nonneg_left hy hw0)
  · intro I hI _
    have hx := finiteMax_row_le oldMasks (fun _ => True)
      (fun J => pickedUpperPlane (picks J) (oldSubsetSum J x))
      (VariableEnvelope.B (x 2)) I hI trivial
    have hy := finiteMax_row_le oldMasks (fun _ => True)
      (fun J => pickedUpperPlane (picks J) (oldSubsetSum J y))
      (VariableEnvelope.B (y 2)) I hI trivial
    rw [oldSubsetSum_mix, pickedUpperPlane_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left hx h1)
      (mul_le_mul_of_nonneg_left hy hw0)

def ownCubeThreshold (t : Point) : ℝ := (∑ i : Fin 5, t i) + 2 * t 4

theorem ownCubeThreshold_mix (w : ℝ) (x y : Point) :
    ownCubeThreshold (mix w x y) =
      (1 - w) * ownCubeThreshold x + w * ownCubeThreshold y := by
  unfold ownCubeThreshold
  have hs := mix_sum (Finset.univ : Finset (Fin 5)) id w x y
  simp only [id_eq] at hs
  rw [hs]
  dsimp [mix]
  ring

def frozenCeiling (picks : ParentPicks) (t : Point) : ℝ :=
  max (frozenParentUpper picks t) (ownCubeThreshold t)

theorem frozenCeiling_convex_pair (picks : ParentPicks)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x y : Point) :
    frozenCeiling picks (mix w x y) ≤
      (1 - w) * frozenCeiling picks x + w * frozenCeiling picks y := by
  have h1 : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  unfold frozenCeiling
  apply max_le
  · exact (frozenParentUpper_convex_pair picks w hw0 hw1 x y).trans
      (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hw0))
  · rw [ownCubeThreshold_mix]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hw0)

/-- Exactly the script's unbuffered child gap, before vertex averaging. -/
def frozenGap (picks : ParentPicks) (raw : FifthWireRow) (t : Point) : ℝ :=
  rawCandidate 0 raw t - frozenCeiling picks t

theorem frozenGap_concave_pair (picks : ParentPicks) (raw : FifthWireRow)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (x y : Point) :
    (1 - w) * frozenGap picks raw x + w * frozenGap picks raw y ≤
      frozenGap picks raw (mix w x y) := by
  have hnew := rawCandidate_zero_concave_pair raw w hw0 hw1 x y
  have hold := frozenCeiling_convex_pair picks w hw0 hw1 x y
  unfold frozenGap
  calc
    (1 - w) * (rawCandidate 0 raw x - frozenCeiling picks x) +
        w * (rawCandidate 0 raw y - frozenCeiling picks y) =
      ((1 - w) * rawCandidate 0 raw x + w * rawCandidate 0 raw y) -
        ((1 - w) * frozenCeiling picks x + w * frozenCeiling picks y) := by ring
    _ ≤ rawCandidate 0 raw (mix w x y) -
          frozenCeiling picks (mix w x y) := sub_le_sub hnew hold
end P5OldFifthFrozenGapConcavity
def logPrimeBox {k : ℕ} (a b : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun i => Set.Ico (a i) (b i))

@[simp] theorem mem_logPrimeBox {k : ℕ} {a b x : Fin k → ℝ} :
    x ∈ logPrimeBox a b ↔ ∀ i, a i ≤ x i ∧ x i < b i := by
  simp [logPrimeBox]

theorem measurableSet_logPrimeBox {k : ℕ} (a b : Fin k → ℝ) :
    MeasurableSet (logPrimeBox a b) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

namespace P5OldFifthFiveCoordinateTree
def allFiveCoordinates : List (Fin 5) := [0, 1, 2, 3, 4]

theorem allFiveCoordinates_nodup : allFiveCoordinates.Nodup := by decide
theorem allFiveCoordinates_length : allFiveCoordinates.length = 5 := rfl

/-- The exact 32 closure vertices and their product barycentric weights.
The `true` branch uses the right closure endpoint. -/
abbrev VertexChoice := Fin 5 → Bool

end P5OldFifthFiveCoordinateTree
namespace P5OldFifthFiveCoordinateBarycentric
theorem integral_fraction_Ico {a b : ℝ} (hab : a < b) :
    (∫ x in Ico a b, (x - a) / (b - a)) = (b - a) / 2 := by
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_div]
  have hid : IntervalIntegrable (fun x : ℝ => x) volume a b :=
    continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hid intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const]
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp [hne]
  ring

theorem integral_one_sub_fraction_Ico {a b : ℝ} (hab : a < b) :
    (∫ x in Ico a b, 1 - (x - a) / (b - a)) = (b - a) / 2 := by
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  have hq : IntervalIntegrable (fun x : ℝ => (x - a) / (b - a))
      volume a b :=
    ((continuous_id.sub continuous_const).div_const _).intervalIntegrable a b
  rw [intervalIntegral.integral_sub intervalIntegrable_const hq,
    intervalIntegral.integral_const]
  have hf := integral_fraction_Ico hab
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le] at hf
  rw [hf]
  ring

end P5OldFifthFiveCoordinateBarycentric
namespace P5OldFifthChildGapIntegral
abbrev Point := Fin 5 → ℝ
open VariableEnvelope P1OriginalVariableFourthContinuation P1OriginalPrefixRowDecodeSoundness P1OriginalFifthRawBoxSelectorEquivalence P1LiteralVariableFifthCompactSupplier P5OldFifthFrozenUpperSurrogate P5OldFifthFrozenGapConcavity P5OldFifthFiveCoordinateTree
abbrev Word := Bool × Bool × Bool × Bool × Bool

def wordChoice (w : Word) : VertexChoice :=
  ![w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2]

theorem continuous_v : Continuous VariableEnvelope.v := by
  unfold VariableEnvelope.v VariableEnvelope.A VariableEnvelope.C
  fun_prop
private theorem finiteMax_insert_all {ι : Type*} (rows : Finset ι)
    (f : ι → ℝ) (a : ℝ) (r : ι) :
    finiteMax (insert r rows) (fun _ => True) f a =
      max (f r) (finiteMax rows (fun _ => True) f a) := by
  apply le_antisymm
  · apply finiteMax_le
    · exact le_sup_of_le_right (finiteMax_seed_le rows _ _ _)
    · intro x hx _
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (finiteMax_row_le rows (fun _ => True) f a x hx trivial).trans (le_max_right _ _)
  · apply max_le
    · exact finiteMax_row_le (insert r rows) (fun _ => True) f a r (Finset.mem_insert_self _ _) trivial
    · apply finiteMax_le
      · exact finiteMax_seed_le _ _ _ _
      · intro x hx _
        exact finiteMax_row_le (insert r rows) (fun _ => True) f a x (Finset.mem_insert_of_mem hx) trivial

private theorem continuous_finiteMax_moving {ι : Type*} (rows : Finset ι)
    (f : ι → Point → ℝ) (a : Point → ℝ) (ha : Continuous a) :
    (∀ r ∈ rows, Continuous (f r)) →
      Continuous (fun t => finiteMax rows (fun _ => True)
        (fun r => f r t) (a t)) := by
  induction rows using Finset.induction_on with
  | empty =>
      intro _
      simpa [finiteMax, finiteValues] using ha
  | @insert r rows hr ih =>
      intro hf
      have hcont := (hf r (Finset.mem_insert_self _ _)).sup
        (ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)))
      simpa only [finiteMax_insert_all] using hcont

theorem continuous_frozenParentUpper (picks : ParentPicks) :
    Continuous (frozenParentUpper picks) := by
  unfold frozenParentUpper
  apply continuous_finiteMax_moving
  · unfold VariableEnvelope.B
    fun_prop
  · intro I _
    have hs : Continuous (fun t : Point => oldSubsetSum I t) := by
      unfold oldSubsetSum
      fun_prop
    have hp : Continuous (pickedUpperPlane (picks I)) := by
      change Continuous (fun x : ℝ => pickedUpperPlane (picks I) x)
      by_cases h0 : (picks I).val = 0
      · simp only [pickedUpperPlane, h0, if_true]
        unfold VariableEnvelope.A
        fun_prop
      · by_cases h1 : (picks I).val = 1
        · simp only [pickedUpperPlane, h0, h1, if_false, if_true]
          norm_num [VariableEnvelope.C]
          fun_prop
        · simp only [pickedUpperPlane, h0, h1, if_false]
          exact continuous_const
    exact hp.comp hs

theorem continuous_frozenGap (picks : ParentPicks)
    (raw : FifthWireRow) : Continuous (frozenGap picks raw) := by
  have hnew : Continuous (rawCandidate 0 raw) := by
    unfold rawCandidate
    simp only [mul_zero, sub_zero]
    apply continuous_v.comp
    fun_prop
  have hthreshold : Continuous ownCubeThreshold := by
    unfold ownCubeThreshold
    fun_prop
  exact hnew.sub ((continuous_frozenParentUpper picks).sup hthreshold)

end P5OldFifthChildGapIntegral
namespace P5OldFifthPointwiseQ
open P5OldFifthFrozenUpperSurrogate P5OldFifthFrozenGapConcavity P1OriginalPrefixRowDecodeSoundness P1OriginalFifthRawBoxSelectorEquivalence
abbrev Point := Fin 5 → ℝ

def sum5 (t : Point) : ℝ := ∑ i : Fin 5, t i
def residual (lam : ℝ) (t : Point) : ℝ := (lam - sum5 t) / t 4
def firstF (s : ℝ) : ℝ := Real.log (s - 1) / s
def Q (b u : ℝ) : ℝ := firstF b - firstF (b - u)

theorem firstF_two : firstF 2 = 0 := by
  norm_num [firstF]

/-- Concavity makes backward increments decrease as their right
endpoint moves right. This is the precise comparison needed for Q. -/
theorem backward_increment_of_concave
    (hconc : ConcaveOn ℝ (Icc (2 : ℝ) 4) firstF)
    {s b u : ℝ} (hs2 : 2 ≤ s - u) (hu : 0 ≤ u)
    (hsb : s ≤ b) (hb4 : b ≤ 4) :
    Q b u ≤ firstF s - firstF (s - u) := by
  by_cases hzero : b - s + u = 0
  · have hbs : b = s := by linarith
    have hu0 : u = 0 := by linarith
    simp [Q, hbs, hu0]
  · have hD : 0 < b - s + u := lt_of_le_of_ne (by linarith) (Ne.symm hzero)
    let α := (b - s) / (b - s + u)
    let β := u / (b - s + u)
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hsb) hD.le
    have hβ : 0 ≤ β := div_nonneg hu hD.le
    have hsum : α + β = 1 := by
      dsimp [α, β]
      field_simp [hD.ne'] <;> ring
    have ha : s - u ∈ Icc (2 : ℝ) 4 :=
      ⟨hs2, by linarith⟩
    have hb : b ∈ Icc (2 : ℝ) 4 :=
      ⟨by linarith, hb4⟩
    have hfirst := hconc.2 ha hb hα hβ hsum
    have hsecond := hconc.2 ha hb hβ hα (by linarith [hsum])
    have hm1 : α * (s - u) + β * b = s := by
      dsimp [α, β]
      field_simp [hD.ne'] <;> ring
    have hm2 : β * (s - u) + α * b = b - u := by
      dsimp [α, β]
      field_simp [hD.ne'] <;> ring
    simp only [smul_eq_mul, hm1] at hfirst
    simp only [smul_eq_mul, hm2] at hsecond
    have heq :
        (α * firstF (s - u) + β * firstF b) +
          (β * firstF (s - u) + α * firstF b) =
            firstF (s - u) + firstF b := by
      calc
        _ = (α + β) * (firstF (s - u) + firstF b) := by ring
        _ = _ := by rw [hsum]; ring
    unfold Q
    linarith

theorem gatedProfile_eq_first (lam : ℝ) (t : Point)
    (suzukiContinuousLowerFactor_firstInterval_eq : ∀ s : ℝ, 2 ≤ s → s ≤ 4 → suzukiContinuousLowerFactor s = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s)
    (ht : 0 < t 4)
    (hfour : max 2 (residual lam t) ≤ 4) :
    primeOwnCubeGatedProfile suzukiContinuousLowerFactor lam t =
      (4 / t 4) * firstF (max 2 (residual lam t)) := by
  have htwo : 2 ≤ max 2 (residual lam t) := le_max_left _ _
  by_cases hg : ownCubeThreshold t < lam
  · have hg' : primeTupleOwnCubeForm t < lam := by
      simpa [primeTupleOwnCubeForm, ownCubeThreshold, sum5] using hg
    have hres : 2 < residual lam t := by
      apply (lt_div_iff₀ ht).2
      dsimp [residual, sum5, ownCubeThreshold] at *
      linarith
    have hmax : max 2 (residual lam t) = residual lam t :=
      max_eq_right hres.le
    simp only [primeOwnCubeGatedProfile, if_pos hg',
      primeTupleMinusProfile]
    change (2 * Real.exp (-Real.eulerMascheroniConstant) / t 4) * suzukiContinuousLowerFactor (max 2 (residual lam t)) = _
    rw [suzukiContinuousLowerFactor_firstInterval_eq
      (max 2 (residual lam t)) htwo hfour]
    have hmax0 : max 2 (residual lam t) ≠ 0 := by linarith
    simp only [firstF, Real.exp_neg]
    field_simp [ht.ne', Real.exp_ne_zero, hmax0] <;> ring
  · have hng : ¬ primeTupleOwnCubeForm t < lam := by
      simpa [primeTupleOwnCubeForm, ownCubeThreshold, sum5] using hg
    have hres : residual lam t ≤ 2 := by
      apply (div_le_iff₀ ht).2
      dsimp [residual, sum5, ownCubeThreshold] at *
      linarith
    have hmax : max 2 (residual lam t) = 2 := max_eq_left hres
    simp [primeOwnCubeGatedProfile, hng, hmax, firstF_two]


theorem frozenUpperPositiveKernel_ge_Q
    (hrosser : ∀ s : ℝ, 2 ≤ s → s ≤ 4 → suzukiContinuousLowerFactor s = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s)
    (hconc : ConcaveOn ℝ (Icc (2 : ℝ) 4) firstF)
    (picks : ParentPicks) (raw : FifthWireRow)
    (t : Point) (ht : ∀ i : Fin 5, 0 < t i)
    (b : ℝ) (hb2 : 2 < b) (hb4 : b ≤ 4)
    (hnew : residual (rawCandidate 0 raw t) t ≤ b) :
    (4 / t 4) * (∏ i : Fin 5, 1 / t i) *
        Q b (max 0 (frozenGap picks raw t) / t 4) ≤
      frozenUpperPositiveKernel suzukiContinuousLowerFactor picks raw t := by
  let M := rawCandidate 0 raw t
  let U := frozenParentUpper picks t
  let H := ownCubeThreshold t
  let g := frozenGap picks raw t
  let sM := residual M t
  let sU := residual U t
  let u := max 0 g / t 4
  have ht4 := ht 4
  have hw : 0 ≤ ∏ i : Fin 5, 1 / t i :=
    Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (ht i).le)
  have hu : 0 ≤ u := div_nonneg (le_max_left _ _) ht4.le
  by_cases hg : g ≤ 0
  · have hu0 : u = 0 := by simp [u, max_eq_left hg]
    have hq0 : Q b u = 0 := by simp [hu0, Q]
    rw [hq0]
    simp only [mul_zero]
    exact frozenUpperPositiveKernel_nonneg suzukiContinuousLowerFactor picks raw t
  · have hgp : 0 < g := lt_of_not_ge hg
    have hM : max U H < M := by
      dsimp [g, frozenGap, frozenCeiling, M, U, H] at hgp ⊢
      linarith
    have hMH : H < M := (le_max_right U H).trans_lt hM
    have hsM2 : 2 < sM := by
      apply (lt_div_iff₀ ht4).2
      dsimp [sM, residual, M, H, ownCubeThreshold, sum5] at *
      linarith
    have huEq : u = g / t 4 := by simp [u, max_eq_right hgp.le]
    have hlink : sM - u = max 2 sU := by
      by_cases hUH : U ≤ H
      · have hmax : max U H = H := max_eq_right hUH
        have hsU : sU ≤ 2 := by
          apply (div_le_iff₀ ht4).2
          dsimp [sU, residual, U, H, ownCubeThreshold, sum5] at *
          linarith
        rw [max_eq_left hsU, huEq]
        dsimp [sM, sU, residual, g, frozenGap,
          frozenCeiling, M, U, H, ownCubeThreshold, sum5]
        dsimp [U, H, ownCubeThreshold] at hmax
        rw [hmax]
        field_simp [ht4.ne']
        ring
      · have hHU : H < U := lt_of_not_ge hUH
        have hmax : max U H = U := max_eq_left hHU.le
        have hsU : 2 < sU := by
          apply (lt_div_iff₀ ht4).2
          dsimp [sU, residual, U, H, ownCubeThreshold, sum5] at *
          linarith
        rw [max_eq_right hsU.le, huEq]
        dsimp [sM, sU, residual, g, frozenGap,
          frozenCeiling, M, U, H]
        rw [hmax]
        field_simp [ht4.ne']
        ring
    have hsOld2 : 2 ≤ sM - u := by rw [hlink]; exact le_max_left _ _
    have hsM4 : max 2 sM ≤ 4 := by
      rw [max_eq_right hsM2.le]
      exact hnew.trans hb4
    have hsU4 : max 2 sU ≤ 4 := by
      rw [← hlink]
      linarith [hnew, hu]
    have hnewProfile := gatedProfile_eq_first suzukiContinuousLowerFactor M t hrosser ht4 hsM4
    have holdProfile := gatedProfile_eq_first suzukiContinuousLowerFactor U t hrosser ht4 hsU4
    have hback := backward_increment_of_concave hconc
      hsOld2 hu hnew hb4
    have hfour : 0 ≤ 4 / t 4 := div_nonneg (by norm_num) ht4.le
    unfold frozenUpperPositiveKernel
    calc
      (4 / t 4) * (∏ i : Fin 5, 1 / t i) * Q b u =
          ((4 / t 4) * Q b u) * (∏ i : Fin 5, 1 / t i) := by ring
      _ ≤ ((4 / t 4) * (firstF sM - firstF (sM - u))) *
          (∏ i : Fin 5, 1 / t i) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hback hfour) hw
      _ = (primeOwnCubeGatedProfile suzukiContinuousLowerFactor M t -
          primeOwnCubeGatedProfile suzukiContinuousLowerFactor U t) *
          (∏ i : Fin 5, 1 / t i) := by
        rw [hnewProfile, holdProfile,
          max_eq_right hsM2.le, ← hlink]
        ring
      _ ≤ max 0 ((primeOwnCubeGatedProfile suzukiContinuousLowerFactor M t -
          primeOwnCubeGatedProfile suzukiContinuousLowerFactor U t) *
          (∏ i : Fin 5, 1 / t i)) := le_max_right _ _

end P5OldFifthPointwiseQ
namespace P5OldFifthFirstFConcavity
open ImbalancedChen.P5OldFifthPointwiseQ
def firstSlope (s : ℝ) : ℝ :=
  (s / (s - 1) - Real.log (s - 1)) / s ^ 2

/-- The second derivative, with a positive denominator on the entire
closed interval [2,4]. -/
def firstCurvature (s : ℝ) : ℝ :=
  (2 * (s - 1) ^ 2 * Real.log (s - 1) -
    2 * s * (s - 1) - s ^ 2) / (s ^ 3 * (s - 1) ^ 2)

theorem hasDerivAt_firstF {s : ℝ} (hs : 1 < s) :
    HasDerivAt firstF (firstSlope s) s := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have h := (((hasDerivAt_id s).sub_const 1).log hs1).div
    (hasDerivAt_id s) hs0
  convert h using 1
  all_goals first | rfl | (funext y; rfl) | (simp [firstSlope]; field_simp [hs0, hs1] <;> ring)

theorem hasDerivAt_firstSlope {s : ℝ} (hs : 1 < s) :
    HasDerivAt firstSlope (firstCurvature s) s := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have hquot := (hasDerivAt_id s).div
    ((hasDerivAt_id s).sub_const 1) hs1
  have hlog := ((hasDerivAt_id s).sub_const 1).log hs1
  have h := (hquot.sub hlog).div (hasDerivAt_pow 2 s)
    (pow_ne_zero 2 hs0)
  convert h using 1
  all_goals first | rfl | (funext y; rfl) | (simp [firstCurvature]; field_simp [hs0, hs1] <;> ring)

theorem firstCurvature_nonpos {s : ℝ}
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) : firstCurvature s ≤ 0 := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hlog : Real.log (s - 1) ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos hs1
    linarith
  have hlogMul := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 2 * (s - 1) ^ 2 by positivity)
  have hinterval : (s - 2) * (s - 4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hnum : 2 * (s - 1) ^ 2 * Real.log (s - 1) -
      2 * s * (s - 1) - s ^ 2 ≤ -4 := by
    nlinarith [hinterval, hlogMul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith :
      2 * (s - 1) ^ 2 * Real.log (s - 1) -
        2 * s * (s - 1) - s ^ 2 ≤ 0)
    (by positivity : 0 ≤ s ^ 3 * (s - 1) ^ 2)

/-- This supplies the previously unproved `hconc` input of the actual
strict-gate pointwise Q comparison. Endpoints 2 and 4 are retained. -/
theorem firstF_concaveOn : ConcaveOn ℝ (Icc (2 : ℝ) 4) firstF := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 2 4)
    (f' := firstSlope) (f'' := firstCurvature)
  · intro s hs
    exact (hasDerivAt_firstF (by linarith [hs.1])).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : s ∈ Icc (2 : ℝ) 4 := interior_subset hs
    exact (hasDerivAt_firstF (by linarith [hs'.1])).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Icc (2 : ℝ) 4 := interior_subset hs
    exact (hasDerivAt_firstSlope (by linarith [hs'.1])).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Icc (2 : ℝ) 4 := interior_subset hs
    exact firstCurvature_nonpos hs'.1 hs'.2

/-- The elementary logarithm majorant whose derivative is a square.
It is sharp at 1 and sufficient to fix the sign of firstSlope at 4. -/
def logarithmMajorantGap (x : ℝ) : ℝ :=
  (x - 1 / x) / 2 - Real.log x

theorem hasDerivAt_logarithmMajorantGap {x : ℝ} (hx : 0 < x) :
    HasDerivAt logarithmMajorantGap ((x - 1) ^ 2 / (2 * x ^ 2)) x := by
  have hinv := (hasDerivAt_const x (1 : ℝ)).div
    (hasDerivAt_id x) hx.ne'
  have h := (((hasDerivAt_id x).sub hinv).div_const 2).sub
    (Real.hasDerivAt_log hx.ne')
  convert h using 1
  all_goals first | rfl | (funext y; rfl) | (simp; field_simp [hx.ne'] <;> ring)

theorem log_le_half_sub_inv {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - 1 / x) / 2 := by
  have hm : MonotoneOn logarithmMajorantGap (Ici (1 : ℝ)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (f' := fun y : ℝ => (y - 1) ^ 2 / (2 * y ^ 2))
    · intro y hy
      have hy1 : 1 ≤ y := hy
      exact (hasDerivAt_logarithmMajorantGap
        (by linarith)).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Ici (1 : ℝ) := interior_subset hy
      have hy1 : 1 ≤ y := hy'
      exact (hasDerivAt_logarithmMajorantGap
        (by linarith)).hasDerivWithinAt
    · intro y _
      positivity
  have h := hm (show (1 : ℝ) ∈ Ici (1 : ℝ) from Set.mem_Ici.mpr le_rfl) hx hx
  have hzero : logarithmMajorantGap 1 = 0 := by
    norm_num [logarithmMajorantGap]
  rw [hzero] at h
  dsimp [logarithmMajorantGap] at h
  linarith

theorem firstSlope_nonneg {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    0 ≤ firstSlope s := by
  have hs1 : 0 < s - 1 := by linarith
  have hlog := log_le_half_sub_inv (show 1 ≤ s - 1 by linarith)
  have hidentity : s / (s - 1) - ((s - 1) - 1 / (s - 1)) / 2 =
      ((s - 1) + 1) * (3 - (s - 1)) / (2 * (s - 1)) := by
    field_simp [hs1.ne']
    <;> ring
  have hcomparison : ((s - 1) - 1 / (s - 1)) / 2 ≤ s / (s - 1) := by
    apply le_of_sub_nonneg
    rw [hidentity]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  exact div_nonneg (sub_nonneg.mpr (hlog.trans hcomparison)) (sq_nonneg s)

theorem firstF_monotoneOn : MonotoneOn firstF (Icc (2 : ℝ) 4) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 2 4)
    (f' := firstSlope)
  · intro s hs
    exact (hasDerivAt_firstF (by linarith [hs.1])).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : s ∈ Icc (2 : ℝ) 4 := interior_subset hs
    exact (hasDerivAt_firstF (by linarith [hs'.1])).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Icc (2 : ℝ) 4 := interior_subset hs
    exact firstSlope_nonneg hs'.1 hs'.2

/-- Convexity is asserted only on the interval licensed by the child
A/B ratio check. In particular this does not extend Q past b-2. -/
theorem Q_convexOn_no_calculus_input {b : ℝ} (hb2 : 2 ≤ b) (hb4 : b ≤ 4) :
    ConvexOn ℝ (Icc (0 : ℝ) (b - 2)) (Q b) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a c ha hc hac
  have hbx : b - x ∈ Icc (2 : ℝ) 4 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hby : b - y ∈ Icc (2 : ℝ) 4 :=
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := firstF_concaveOn.2 hbx hby ha hc hac
  simp only [smul_eq_mul] at h ⊢
  have harg : a * (b - x) + c * (b - y) = b - (a * x + c * y) := by
    calc
      _ = (a + c) * b - (a * x + c * y) := by ring
      _ = _ := by rw [hac]; ring
  have hconstant : a * firstF b + c * firstF b = firstF b := by
    rw [← add_mul, hac, one_mul]
  rw [harg] at h
  dsimp [Q]
  nlinarith [h, hconstant]

theorem Q_monotoneOn_no_calculus_input {b : ℝ} (hb2 : 2 ≤ b) (hb4 : b ≤ 4) :
    MonotoneOn (Q b) (Icc (0 : ℝ) (b - 2)) := by
  intro x hx y hy hxy
  have hbx : b - x ∈ Icc (2 : ℝ) 4 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hby : b - y ∈ Icc (2 : ℝ) 4 :=
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := firstF_monotoneOn hby hbx (by linarith)
  exact sub_le_sub_left h (firstF b)

theorem Q_nonneg {b u : ℝ} (hb2 : 2 ≤ b) (hb4 : b ≤ 4)
    (hu : u ∈ Icc (0 : ℝ) (b - 2)) : 0 ≤ Q b u := by
  have hzero : Q b 0 = 0 := by simp [Q]
  have h := Q_monotoneOn_no_calculus_input hb2 hb4
    (show (0 : ℝ) ∈ Icc (0 : ℝ) (b - 2) from ⟨le_rfl, by linarith⟩)
    hu hu.1
  simpa [hzero] using h

end P5OldFifthFirstFConcavity
namespace P5OldFifthChildQJensen
open ImbalancedChen.P5OldFifthPointwiseQ
theorem Q_continuousOn (b : ℝ) (hb2 : 2 < b) :
    ContinuousOn (Q b) (Icc 0 (b - 2)) := by
  intro u hu
  have hden : b - u ≠ 0 := by linarith [hu.2]
  have hlog : b - u - 1 ≠ 0 := by linarith [hu.2]
  unfold Q firstF
  fun_prop

end P5OldFifthChildQJensen
namespace P5OldFifthActualChildJensenIntegral
open P5OldFifthPointwiseQ P5OldFifthFrozenUpperSurrogate P5OldFifthFrozenGapConcavity P1OriginalPrefixRowDecodeSoundness P1OriginalFifthRawBoxSelectorEquivalence
theorem positive_gap_le_ratio_times_last
    (picks : ParentPicks) (raw : FifthWireRow) (t : P5OldFifthPointwiseQ.Point)
    (ht4 : 0 < t 4) {b : ℝ} (hb2 : 2 ≤ b)
    (hnew : residual (rawCandidate 0 raw t) t ≤ b) :
    max 0 (frozenGap picks raw t) ≤ (b - 2) * t 4 := by
  have hnew' : rawCandidate 0 raw t - sum5 t ≤ b * t 4 :=
    (div_le_iff₀ ht4).mp hnew
  have hwall : ownCubeThreshold t ≤ frozenCeiling picks t :=
    le_max_right _ _
  apply max_le (mul_nonneg (sub_nonneg.mpr hb2) ht4.le)
  dsimp [frozenGap]
  dsimp [ownCubeThreshold, sum5] at hwall hnew'
  linarith

end P5OldFifthActualChildJensenIntegral
namespace P5OriginalParentBoxJensen
open P1OriginalPrefixRowDecodeSoundness P1OriginalFifthRawBoxSelectorEquivalence P1LiteralVariableFifthCompactSupplier P5OldFifthFrozenUpperSurrogate P5OldFifthFrozenGapConcavity P5OldFifthFiveCoordinateTree P5OldFifthFiveCoordinateBarycentric P5OldFifthChildGapIntegral
abbrev Point := Fin 5 → ℝ

def box (a b : Point) : Set Point := logPrimeBox a b
def boxVolume (a b : Point) : ℝ := ∏ i : Fin 5, (b i - a i)
def fraction (a b : Point) (i : Fin 5) (t : Point) : ℝ :=
  (t i - a i) / (b i - a i)
def low (a : Point) (i : Fin 5) (t : Point) : Point := Function.update t i (a i)
def high (b : Point) (i : Fin 5) (t : Point) : Point := Function.update t i (b i)
def vertex (a b : Point) (ε : VertexChoice) : Point :=
  fun i => if ε i then b i else a i
def weight (a b : Point) (ε : VertexChoice) (t : Point) : ℝ :=
  ∏ i : Fin 5, (if ε i then fraction a b i t else 1 - fraction a b i t)

theorem box_subset_closed (a b : Point) : box a b ⊆ Icc a b := by
  intro t ht
  have h := mem_logPrimeBox.mp ht
  exact ⟨fun i => (h i).1, fun i => (h i).2.le⟩

theorem fraction_mem (a b : Point) (hab : ∀ i, a i < b i)
    (i : Fin 5) {t : Point} (ht : t ∈ Icc a b) :
    fraction a b i t ∈ Icc (0 : ℝ) 1 := by
  have hs : 0 < b i - a i := sub_pos.mpr (hab i)
  exact ⟨div_nonneg (sub_nonneg.mpr (ht.1 i)) hs.le,
    (div_le_one hs).mpr (by linarith [ht.2 i])⟩

theorem low_mem (a b : Point) (hab : ∀ i, a i < b i)
    (i : Fin 5) {t : Point} (ht : t ∈ Icc a b) : low a i t ∈ Icc a b := by
  constructor <;> intro k <;> by_cases hk : k = i
  · subst k; simp [low]
  · simpa [low, hk, Ne.symm hk] using ht.1 k
  · subst k; simpa [low] using (hab i).le
  · simpa [low, hk, Ne.symm hk] using ht.2 k

theorem high_mem (a b : Point) (hab : ∀ i, a i < b i)
    (i : Fin 5) {t : Point} (ht : t ∈ Icc a b) : high b i t ∈ Icc a b := by
  constructor <;> intro k <;> by_cases hk : k = i
  · subst k; simpa [high] using (hab i).le
  · simpa [high, hk, Ne.symm hk] using ht.1 k
  · subst k; simp [high]
  · simpa [high, hk, Ne.symm hk] using ht.2 k

theorem mix_endpoints (a b : Point) (hab : ∀ i, a i < b i)
    (i : Fin 5) (t : Point) :
    mix (fraction a b i t) (low a i t) (high b i t) = t := by
  funext k
  by_cases hk : k = i
  · subst k
    simp only [mix, low, high, Function.update_self, fraction]
    field_simp [(sub_pos.mpr (hab i)).ne']
    <;> ring
  · simp [mix, low, high, hk, Ne.symm hk]
    ring

def tree (picks : ParentPicks) (raw : FifthWireRow) (a b : Point) :
    List (Fin 5) → Point → ℝ
  | [], t => frozenGap picks raw t
  | i :: rest, t =>
      (1 - fraction a b i t) * tree picks raw a b rest (low a i t) +
        fraction a b i t * tree picks raw a b rest (high b i t)

theorem tree_le_gap (picks : ParentPicks) (raw : FifthWireRow)
    (a b : Point) (hab : ∀ i, a i < b i) (coords : List (Fin 5))
    (t : Point) (ht : t ∈ Icc a b) :
    tree picks raw a b coords t ≤ frozenGap picks raw t := by
  induction coords generalizing t with
  | nil => rfl
  | cons i rest ih =>
      have hq := fraction_mem a b hab i ht
      have hl := ih (low a i t) (low_mem a b hab i ht)
      have hh := ih (high b i t) (high_mem a b hab i ht)
      have hc := frozenGap_concave_pair picks raw (fraction a b i t)
        hq.1 hq.2 (low a i t) (high b i t)
      rw [mix_endpoints a b hab i t] at hc
      exact (add_le_add
        (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq.2))
        (mul_le_mul_of_nonneg_left hh hq.1)).trans hc

def endpoint (a b : Point) (i : Fin 5) (e : Bool) (t : Point) : Point :=
  if e then high b i t else low a i t

def factor (a b : Point) (i : Fin 5) (e : Bool) (t : Point) : ℝ :=
  if e then fraction a b i t else 1 - fraction a b i t

def corner (a b : Point) (e₀ e₁ e₂ e₃ e₄ : Bool) (t : Point) : Point :=
  endpoint a b 4 e₄ (endpoint a b 3 e₃
    (endpoint a b 2 e₂ (endpoint a b 1 e₁ (endpoint a b 0 e₀ t))))

def wordWeight (a b : Point) (e₀ e₁ e₂ e₃ e₄ : Bool) (t : Point) : ℝ :=
  factor a b 0 e₀ t * factor a b 1 e₁ t * factor a b 2 e₂ t *
    factor a b 3 e₃ t * factor a b 4 e₄ t

theorem tree_eq_nested (picks : ParentPicks) (raw : FifthWireRow)
    (a b t : Point) :
    tree picks raw a b allFiveCoordinates t =
      ∑ e₀ : Bool, ∑ e₁ : Bool, ∑ e₂ : Bool, ∑ e₃ : Bool, ∑ e₄ : Bool,
        wordWeight a b e₀ e₁ e₂ e₃ e₄ t *
          frozenGap picks raw (corner a b e₀ e₁ e₂ e₃ e₄ t) := by
  simp [tree, allFiveCoordinates, Fintype.sum_bool,
    wordWeight, corner, factor, endpoint, fraction, low, high, Function.update]
  ring

theorem corner_eq_vertex (a b : Point) (e₀ e₁ e₂ e₃ e₄ : Bool) (t : Point) :
    corner a b e₀ e₁ e₂ e₃ e₄ t = vertex a b (![e₀, e₁, e₂, e₃, e₄]) := by
  funext i
  cases e₀ <;> cases e₁ <;> cases e₂ <;> cases e₃ <;> cases e₄ <;>
    fin_cases i <;> simp [corner, endpoint, vertex, low, high, Function.update]

theorem wordWeight_eq_weight (a b : Point) (e₀ e₁ e₂ e₃ e₄ : Bool) (t : Point) :
    wordWeight a b e₀ e₁ e₂ e₃ e₄ t = weight a b (![e₀, e₁, e₂, e₃, e₄]) t := by
  cases e₀ <;> cases e₁ <;> cases e₂ <;> cases e₃ <;> cases e₄ <;>
    simp [wordWeight, weight, factor, Fin.prod_univ_succ] <;> ring

/-- Literal 32 leaves, in the already used original Word order. -/
theorem tree_eq_word_sum (picks : ParentPicks) (raw : FifthWireRow)
    (a b t : Point) :
    tree picks raw a b allFiveCoordinates t =
      ∑ w : Word, weight a b (wordChoice w) t *
        frozenGap picks raw (vertex a b (wordChoice w)) := by
  rw [tree_eq_nested]
  simp only [Fintype.sum_prod_type]
  simp [wordChoice, corner_eq_vertex, wordWeight_eq_weight]

theorem integrableOn_weight (a b : Point) (ε : VertexChoice) :
    IntegrableOn (weight a b ε) (box a b) := by
  unfold IntegrableOn weight box fraction logPrimeBox
  rw [volume_pi, Measure.restrict_pi_pi]
  apply Integrable.fintype_prod (f := fun i (x : ℝ) => if ε i then (x - a i) / (b i - a i) else 1 - (x - a i) / (b i - a i))
  intro i
  have hc : Continuous (fun x : ℝ => if ε i then (x - a i) / (b i - a i)
      else 1 - (x - a i) / (b i - a i)) := by
    by_cases hi : ε i <;> simp [hi] <;> fun_prop
  exact hc.integrableOn_Icc.mono_set Ico_subset_Icc_self

/-- Each barycentric word has exactly one thirty-second of the ORIGINAL
parent volume; there is no child count or grid1600 scale in this identity. -/
theorem integral_weight (a b : Point) (hab : ∀ i, a i < b i) (ε : VertexChoice) :
    (∫ t in box a b, weight a b ε t) = boxVolume a b / 32 := by
  unfold weight box fraction logPrimeBox
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun i (x : ℝ) => if ε i then (x - a i) / (b i - a i) else 1 - (x - a i) / (b i - a i))]
  have hm : ∀ i : Fin 5,
      (∫ x in Ico (a i) (b i), if ε i then (x - a i) / (b i - a i)
        else 1 - (x - a i) / (b i - a i)) = (b i - a i) / 2 := by
    intro i
    by_cases hi : ε i
    · simpa [hi] using integral_fraction_Ico (hab i)
    · simpa [hi] using integral_one_sub_fraction_Ico (hab i)
  simp_rw [hm]
  simp [boxVolume, Finset.prod_div_distrib, Fin.prod_univ_succ]
  norm_num

theorem integrableOn_gap (picks : ParentPicks) (raw : FifthWireRow) (a b : Point) :
    IntegrableOn (frozenGap picks raw) (box a b) :=
  (continuous_frozenGap picks raw).integrableOn_Icc.mono_set (box_subset_closed a b)

/-- Actual concavity plus actual affine moments prove the vertex-to-integral
step. The equality of archived d to these vertices is supplied separately. -/
theorem integral_gap_ge_vertex_mean (picks : ParentPicks) (raw : FifthWireRow)
    (a b : Point) (hab : ∀ i, a i < b i) :
    (boxVolume a b / 32) *
        (∑ w : Word, frozenGap picks raw (vertex a b (wordChoice w))) ≤
      ∫ t in box a b, frozenGap picks raw t := by
  have hi : ∀ w : Word, IntegrableOn (fun t => weight a b (wordChoice w) t *
      frozenGap picks raw (vertex a b (wordChoice w))) (box a b) :=
    fun w => (integrableOn_weight a b (wordChoice w)).mul_const _
  have hfun : tree picks raw a b allFiveCoordinates = fun t => ∑ w : Word, weight a b (wordChoice w) t * frozenGap picks raw (vertex a b (wordChoice w)) := by
    funext t; exact tree_eq_word_sum picks raw a b t
  have htree : IntegrableOn (tree picks raw a b allFiveCoordinates) (box a b) := by
    rw [hfun]
    exact integrable_finset_sum _ (fun w _ => hi w)
  have hm := setIntegral_mono_on htree (integrableOn_gap picks raw a b)
    (measurableSet_logPrimeBox a b)
    (fun t ht => tree_le_gap picks raw a b hab _ t (box_subset_closed a b ht))
  have heq : (∫ t in box a b, tree picks raw a b allFiveCoordinates t) =
      (boxVolume a b / 32) *
        ∑ w : Word, frozenGap picks raw (vertex a b (wordChoice w)) := by
    rw [hfun, integral_finset_sum _ (fun w _ => hi w)]
    simp_rw [integral_mul_const, integral_weight a b hab]
    rw [Finset.mul_sum]
  exact heq.symm.trans_le hm

theorem boxVolume_pos (a b : Point) (hab : ∀ i, a i < b i) :
    0 < boxVolume a b :=
  Finset.prod_pos (fun i _ => sub_pos.mpr (hab i))

theorem boxVolume_eq_measureReal (a b : Point) (hab : ∀ i, a i < b i) :
    volume.real (box a b) = boxVolume a b := by
  rw [Measure.real, box, logPrimeBox, volume_pi_pi]
  simp only [Real.volume_Ico, ENNReal.toReal_prod]
  unfold boxVolume
  apply Finset.prod_congr rfl
  intro i _
  exact ENNReal.toReal_ofReal (sub_pos.mpr (hab i)).le

open P5OldFifthPointwiseQ P5OldFifthFirstFConcavity P5OldFifthChildQJensen
def X (picks : ParentPicks) (raw : FifthWireRow) (b : Point) (t : Point) : ℝ :=
  max 0 (frozenGap picks raw t) / b 4

theorem continuous_X (picks : ParentPicks) (raw : FifthWireRow) (b : Point) :
    Continuous (X picks raw b) :=
  (continuous_const.max (continuous_frozenGap picks raw)).div_const _

theorem X_bounds (picks : ParentPicks) (raw : FifthWireRow)
    (a b : Point) (hab : ∀ i, a i < b i) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs : 2 ≤ s)
    (hnew : ∀ t ∈ Icc a b, residual (rawCandidate 0 raw t) t ≤ s)
    {t : Point} (ht : t ∈ Icc a b) :
    X picks raw b t ∈ Icc (0 : ℝ) (s - 2) ∧
      max 0 (frozenGap picks raw t) / t 4 ∈ Icc (0 : ℝ) (s - 2) ∧
      X picks raw b t ≤ max 0 (frozenGap picks raw t) / t 4 := by
  have ht4 : 0 < t 4 := (ha 4).trans_le (ht.1 4)
  have hb4 : 0 < b 4 := (ha 4).trans (hab 4)
  have hg := P5OldFifthActualChildJensenIntegral.positive_gap_le_ratio_times_last
    picks raw t ht4 hs (hnew t ht)
  have h0 : 0 ≤ max 0 (frozenGap picks raw t) := le_max_left _ _
  have hr : max 0 (frozenGap picks raw t) / t 4 ≤ s - 2 :=
    (div_le_iff₀ ht4).mpr hg
  have hXr : X picks raw b t ≤ max 0 (frozenGap picks raw t) / t 4 :=
    div_le_div_of_nonneg_left h0 ht4 (ht.2 4)
  exact ⟨⟨div_nonneg h0 hb4.le, hXr.trans hr⟩,
    ⟨div_nonneg h0 ht4.le, hr⟩, hXr⟩

/-- Original uniform-parent Jensen. The only scalar identification is the
actual 32-vertex mean divided by the original last upper endpoint. -/
theorem Q_average_ge_vertex_input (picks : ParentPicks) (raw : FifthWireRow)
    (a b : Point) (hab : ∀ i, a i < b i) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs2 : 2 < s) (hs4 : s ≤ 4)
    (hnew : ∀ t ∈ Icc a b, residual (rawCandidate 0 raw t) t ≤ s)
    (e : ℝ) (he : e ∈ Icc (0 : ℝ) (s - 2))
    (heq : e = ((∑ w : Word, frozenGap picks raw (vertex a b (wordChoice w))) / 32) / b 4) :
    Q s e ≤ ⨍ t in box a b, Q s (X picks raw b t) := by
  let C := box a b
  let V := boxVolume a b
  let T := b 4
  let Y := X picks raw b
  have hT : 0 < T := (ha 4).trans (hab 4)
  have hV : 0 < V := boxVolume_pos a b hab
  have hmass : volume.real C = V := boxVolume_eq_measureReal a b hab
  have hzero : volume C ≠ 0 := by
    intro hz
    have hh : volume.real C = 0 := by simp [hz, Measure.real]
    linarith
  have htop : volume C ≠ ⊤ := by
    intro hz
    have hh : volume.real C = 0 := by simp [hz, Measure.real]
    linarith
  have hXrange : ∀ t ∈ Icc a b, Y t ∈ Icc (0 : ℝ) (s - 2) :=
    fun t ht => (X_bounds picks raw a b hab ha hs2.le hnew ht).1
  have hYint : IntegrableOn Y C :=
    (continuous_X picks raw b).integrableOn_Icc.mono_set (box_subset_closed a b)
  have hQint : IntegrableOn (fun t => Q s (Y t)) C :=
    (((Q_continuousOn s hs2).comp (continuous_X picks raw b).continuousOn
      hXrange).integrableOn_compact isCompact_Icc).mono_set (box_subset_closed a b)
  have hYae : ∀ᵐ t ∂volume.restrict C, Y t ∈ Icc (0 : ℝ) (s - 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_logPrimeBox a b)] with t ht
    exact hXrange t (box_subset_closed a b ht)
  have hmeanRange : (⨍ t in C, Y t) ∈ Icc (0 : ℝ) (s - 2) :=
    (convex_Icc _ _).set_average_mem isClosed_Icc hzero htop hYae hYint
  have hJ := (Q_convexOn_no_calculus_input hs2.le hs4).map_set_average_le
    (Q_continuousOn s hs2) isClosed_Icc hzero htop hYae hYint hQint
  have hgapY : (∫ t in C, frozenGap picks raw t) / T ≤ ∫ t in C, Y t := by
    have hm := setIntegral_mono_on ((integrableOn_gap picks raw a b).div_const T)
      hYint (measurableSet_logPrimeBox a b) (fun t _ =>
        div_le_div_of_nonneg_right (le_max_right _ _) hT.le)
    simpa only [integral_div] using hm
  have hvertex := integral_gap_ge_vertex_mean picks raw a b hab
  have hlower : V * e ≤ ∫ t in C, Y t := by
    have hh := div_le_div_of_nonneg_right hvertex hT.le
    rw [heq]
    calc
      _ = ((boxVolume a b / 32) *
          (∑ w : Word, frozenGap picks raw (vertex a b (wordChoice w)))) / T := by
        dsimp [V, T]
        ring
      _ ≤ _ := hh.trans hgapY
  have hmean : e ≤ ⨍ t in C, Y t := by
    calc
      e = V⁻¹ * (V * e) := by field_simp [hV.ne'] <;> ring
      _ ≤ V⁻¹ * (∫ t in C, Y t) :=
        mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr hV.le)
      _ = _ := by rw [setAverage_eq, hmass]; simp [smul_eq_mul]
  exact ((Q_monotoneOn_no_calculus_input hs2.le hs4) he hmeanRange hmean).trans hJ

variable (actualExtendedThirdLowerFactor : ℝ → ℝ)
variable (continuous_actualExtendedThirdLowerFactor : Continuous actualExtendedThirdLowerFactor)
variable (p1PrimeOwnCubeGatedProfile_eq_profile : ∀ (lam : ℝ) (t : Point), 0 < t (Fin.last 4) →
    primeOwnCubeGatedProfile suzukiContinuousLowerFactor lam t = primeTupleMinusProfile suzukiContinuousLowerFactor lam t)
variable (p1PrimeTupleMinusProfile_eq_lowerFactor : ∀ (lam : ℝ) (t : Point), 0 < t (Fin.last 4) →
    primeTupleMinusProfile suzukiContinuousLowerFactor lam t =
      4 * actualExtendedThirdLowerFactor ((lam - ∑ i, t i) / t (Fin.last 4)) / t (Fin.last 4))
variable (hrosser : ∀ s : ℝ, 2 ≤ s → s ≤ 4 → suzukiContinuousLowerFactor s = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (s - 1) / s)

include continuous_actualExtendedThirdLowerFactor p1PrimeOwnCubeGatedProfile_eq_profile p1PrimeTupleMinusProfile_eq_lowerFactor

theorem continuousOn_movingProfile (a b : Point) (ha : ∀ i, 0 < a i)
    (level : Point → ℝ) (hlevel : Continuous level) :
    ContinuousOn (fun t => primeOwnCubeGatedProfile suzukiContinuousLowerFactor (level t) t) (Icc a b) := by
  have ht : ∀ t ∈ Icc a b, 0 < t (Fin.last 4) :=
    fun t ht => (ha _).trans_le (ht.1 _)
  have hlast : ContinuousOn (fun t : Point => t (Fin.last 4)) (Icc a b) :=
    (continuous_apply _).continuousOn
  have hsum : Continuous (fun t : Point => ∑ i, t i) := by fun_prop
  have harg := (hlevel.continuousOn.sub hsum.continuousOn).div hlast
    (fun t ht' => (ht t ht').ne')
  have hfactor := continuous_actualExtendedThirdLowerFactor.comp_continuousOn harg
  have hc : ContinuousOn (fun t => 4 * actualExtendedThirdLowerFactor
      ((level t - ∑ i, t i) / t (Fin.last 4)) / t (Fin.last 4)) (Icc a b) :=
    (continuousOn_const.mul hfactor).div hlast (fun t ht' => (ht t ht').ne')
  apply hc.congr
  intro t ht'
  change primeOwnCubeGatedProfile suzukiContinuousLowerFactor (level t) t = _
  rw [p1PrimeOwnCubeGatedProfile_eq_profile _ t (ht t ht'),
    p1PrimeTupleMinusProfile_eq_lowerFactor _ t (ht t ht')]

theorem integrableOn_frozenKernel (picks : ParentPicks) (raw : FifthWireRow)
    (a b : Point) (ha : ∀ i, 0 < a i) :
    IntegrableOn (frozenUpperPositiveKernel suzukiContinuousLowerFactor picks raw) (box a b) := by
  have hp : ContinuousOn (fun t : Point => ∏ i, 1 / t i) (Icc a b) := by
    apply continuousOn_finsetProd Finset.univ
    intro i _
    exact continuousOn_const.div (continuous_apply i).continuousOn
      (fun t ht => ((ha i).trans_le (ht.1 i)).ne')
  have hnewcont : Continuous (rawCandidate 0 raw) := by
    unfold rawCandidate
    simp only [mul_zero, sub_zero]
    apply P5OldFifthChildGapIntegral.continuous_v.comp
    fun_prop
  have hn := continuousOn_movingProfile suzukiContinuousLowerFactor actualExtendedThirdLowerFactor
    continuous_actualExtendedThirdLowerFactor p1PrimeOwnCubeGatedProfile_eq_profile
    p1PrimeTupleMinusProfile_eq_lowerFactor a b ha _ hnewcont
  have ho := continuousOn_movingProfile suzukiContinuousLowerFactor actualExtendedThirdLowerFactor continuous_actualExtendedThirdLowerFactor p1PrimeOwnCubeGatedProfile_eq_profile p1PrimeTupleMinusProfile_eq_lowerFactor a b ha _ (continuous_frozenParentUpper picks)
  have hc : ContinuousOn (frozenUpperPositiveKernel suzukiContinuousLowerFactor picks raw) (Icc a b) :=
    continuousOn_const.sup ((hn.sub ho).mul hp)
  exact (hc.integrableOn_compact isCompact_Icc).mono_set (box_subset_closed a b)

def prefactor (b : Point) : ℝ := (4 / b 4) * ∏ i : Fin 5, 1 / b i

include hrosser

/-- Whole-parent Jensen with the full original reciprocal-prime amplitude.
The endpoint amplitude is multiplied by parent volume exactly once. -/
theorem integral_frozenKernel_ge_Jensen (picks : ParentPicks) (raw : FifthWireRow)
    (a b : Point) (hab : ∀ i, a i < b i) (ha : ∀ i, 0 < a i)
    {s : ℝ} (hs2 : 2 < s) (hs4 : s ≤ 4)
    (hnew : ∀ t ∈ Icc a b, residual (rawCandidate 0 raw t) t ≤ s)
    (e : ℝ) (he : e ∈ Icc (0 : ℝ) (s - 2))
    (heq : e = ((∑ w : Word, frozenGap picks raw (vertex a b (wordChoice w))) / 32) / b 4) :
    boxVolume a b * prefactor b * Q s e ≤
      ∫ t in box a b, frozenUpperPositiveKernel suzukiContinuousLowerFactor picks raw t := by
  have hb : ∀ i, 0 < b i := fun i => (ha i).trans (hab i)
  have hA : 0 ≤ prefactor b :=
    mul_nonneg (div_nonneg (by norm_num) (hb 4).le)
      (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (hb i).le))
  have hXrange : ∀ t ∈ Icc a b, X picks raw b t ∈ Icc (0 : ℝ) (s - 2) :=
    fun t ht => (X_bounds picks raw a b hab ha hs2.le hnew ht).1
  have hQint : IntegrableOn (fun t => Q s (X picks raw b t)) (box a b) :=
    (((Q_continuousOn s hs2).comp (continuous_X picks raw b).continuousOn
      hXrange).integrableOn_compact isCompact_Icc).mono_set (box_subset_closed a b)
  have hpoint : ∀ t ∈ box a b, prefactor b * Q s (X picks raw b t) ≤
      frozenUpperPositiveKernel suzukiContinuousLowerFactor picks raw t := by
    intro t ht
    have hc := box_subset_closed a b ht
    have htp : ∀ i, 0 < t i := fun i => (ha i).trans_le (hc.1 i)
    obtain ⟨hX, hr, hXr⟩ := X_bounds picks raw a b hab ha hs2.le hnew hc
    have hweight : prefactor b ≤ (4 / t 4) * ∏ i : Fin 5, 1 / t i := by
      apply mul_le_mul
        (div_le_div_of_nonneg_left (by norm_num) (htp 4) (hc.2 4))
      · apply Finset.prod_le_prod
        · intro i _; exact one_div_nonneg.mpr (hb i).le
        · intro i _; exact div_le_div_of_nonneg_left (by norm_num) (htp i) (hc.2 i)
      · exact Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (hb i).le)
      · exact div_nonneg (by norm_num) (htp 4).le
    have hlocal0 : 0 ≤ (4 / t 4) * ∏ i : Fin 5, 1 / t i :=
      mul_nonneg (div_nonneg (by norm_num) (htp 4).le)
        (Finset.prod_nonneg (fun i _ => one_div_nonneg.mpr (htp i).le))
    calc
      _ ≤ ((4 / t 4) * ∏ i : Fin 5, 1 / t i) * Q s (X picks raw b t) :=
        mul_le_mul_of_nonneg_right hweight (Q_nonneg hs2.le hs4 hX)
      _ ≤ ((4 / t 4) * ∏ i : Fin 5, 1 / t i) *
          Q s (max 0 (frozenGap picks raw t) / t 4) :=
        mul_le_mul_of_nonneg_left
          ((Q_monotoneOn_no_calculus_input hs2.le hs4) hX hr hXr) hlocal0
      _ ≤ _ := frozenUpperPositiveKernel_ge_Q suzukiContinuousLowerFactor hrosser firstF_concaveOn
        picks raw t htp s hs2 hs4 (hnew t hc)
  have hint := setIntegral_mono_on (hQint.const_mul (prefactor b))
    (integrableOn_frozenKernel suzukiContinuousLowerFactor actualExtendedThirdLowerFactor continuous_actualExtendedThirdLowerFactor p1PrimeOwnCubeGatedProfile_eq_profile p1PrimeTupleMinusProfile_eq_lowerFactor picks raw a b ha) (measurableSet_logPrimeBox a b) hpoint
  rw [integral_const_mul] at hint
  have hV := boxVolume_pos a b hab
  have hJ := mul_le_mul_of_nonneg_left
    (Q_average_ge_vertex_input picks raw a b hab ha hs2 hs4 hnew e he heq)
    (mul_nonneg hV.le hA)
  rw [setAverage_eq, boxVolume_eq_measureReal a b hab] at hJ
  simp only [smul_eq_mul] at hJ
  have hid : boxVolume a b * prefactor b *
      ((boxVolume a b)⁻¹ * (∫ t in box a b, Q s (X picks raw b t))) =
      prefactor b * (∫ t in box a b, Q s (X picks raw b t)) := by
    field_simp [hV.ne']
    <;> ring
  rw [hid] at hJ
  exact hJ.trans hint

#print axioms continuousOn_movingProfile
#print axioms integrableOn_frozenKernel
#print axioms integral_frozenKernel_ge_Jensen
end P5OriginalParentBoxJensen
end
end ImbalancedChen
