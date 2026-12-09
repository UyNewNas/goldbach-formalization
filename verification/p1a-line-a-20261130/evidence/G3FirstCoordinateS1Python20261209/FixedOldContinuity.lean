import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import ImbalancedChen.ActualExtendedThirdLowerFactorRegularity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace ImbalancedChen
noncomputable section
open MathlibNt.SieveTheory Set
open scoped Classical BigOperators
def primeTupleOwnCubeForm {k : ℕ} (t : Fin (k + 1) → ℝ) : ℝ :=
  (∑ i, t i) + 2 * t (Fin.last k)

/-- Continuous extension of the legal normalized lower residual profile. -/
def primeTupleMinusProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last k)) *
    suzukiContinuousLowerFactor (max 2 ((lambda - ∑ i, t i) / t (Fin.last k)))

def primeOwnCubeGatedProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
  if primeTupleOwnCubeForm t < lambda then primeTupleMinusProfile lambda t else 0

theorem p1PrimeTupleMinusProfile_eq_lowerFactor {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    primeTupleMinusProfile lambda t =
      4 * actualExtendedThirdLowerFactor
        ((lambda - ∑ i, t i) / t (Fin.last k)) / t (Fin.last k) := by
  unfold primeTupleMinusProfile actualExtendedThirdLowerFactor thirdTailLowerFactor
  rw [Real.exp_neg]
  field_simp [ne_of_gt ht, ne_of_gt (Real.exp_pos Real.eulerMascheroniConstant)]
  <;> ring

theorem p1PrimeTupleMinusProfile_nonneg {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    0 ≤ primeTupleMinusProfile lambda t := by
  rw [p1PrimeTupleMinusProfile_eq_lowerFactor lambda t ht]
  exact div_nonneg (mul_nonneg (by norm_num)
    (actualExtendedThirdLowerFactor_nonneg _)) ht.le

/-- Monotonicity follows from the actual canonical lower-factor supplier. -/
theorem p1PrimeTupleMinusProfile_mono {k : ℕ} (t : Fin (k + 1) → ℝ)
    (ht : 0 < t (Fin.last k)) {old new : ℝ} (hlevel : old ≤ new) :
    primeTupleMinusProfile old t ≤ primeTupleMinusProfile new t := by
  rw [p1PrimeTupleMinusProfile_eq_lowerFactor old t ht,
    p1PrimeTupleMinusProfile_eq_lowerFactor new t ht]
  apply div_le_div_of_nonneg_right _ ht.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
  apply monotone_actualExtendedThirdLowerFactor
  exact div_le_div_of_nonneg_right (sub_le_sub_right hlevel _) ht.le

theorem p1PrimeOwnCubeGatedProfile_eq_profile {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    primeOwnCubeGatedProfile lambda t = primeTupleMinusProfile lambda t := by
  unfold primeOwnCubeGatedProfile
  split_ifs with hg
  · rfl
  · have hratio : (lambda - ∑ i, t i) / t (Fin.last k) ≤ 2 := by
      apply (div_le_iff₀ ht).mpr
      have hh : lambda ≤ primeTupleOwnCubeForm t := le_of_not_gt hg
      unfold primeTupleOwnCubeForm at hh
      linarith
    rw [p1PrimeTupleMinusProfile_eq_lowerFactor lambda t ht,
      actualExtendedThirdLowerFactor_of_le_two hratio, mul_zero, zero_div]

theorem p1PrimeOwnCubeGatedProfile_nonneg {k : ℕ} (lambda : ℝ)
    (t : Fin (k + 1) → ℝ) (ht : 0 < t (Fin.last k)) :
    0 ≤ primeOwnCubeGatedProfile lambda t := by
  rw [p1PrimeOwnCubeGatedProfile_eq_profile lambda t ht]
  exact p1PrimeTupleMinusProfile_nonneg lambda t ht

theorem p1PrimeOwnCubeGatedProfile_mono {k : ℕ} (t : Fin (k + 1) → ℝ)
    (ht : 0 < t (Fin.last k)) {old new : ℝ} (hlevel : old ≤ new) :
    primeOwnCubeGatedProfile old t ≤ primeOwnCubeGatedProfile new t := by
  rw [p1PrimeOwnCubeGatedProfile_eq_profile old t ht,
    p1PrimeOwnCubeGatedProfile_eq_profile new t ht]
  exact p1PrimeTupleMinusProfile_mono t ht hlevel


namespace P1LiteralVariableFifthCompactSupplier
open MeasureTheory
abbrev Point := Fin 5 → ℝ
def positiveCube (a b : ℝ) : Set Point := univ.pi (fun _ => Icc a b)

theorem continuousOn_movingOwnCubeProfile (a b : ℝ) (ha : 0 < a)
    (level : Point → ℝ) (hlevel : Continuous level) :
    ContinuousOn (fun t => primeOwnCubeGatedProfile (level t) t) (positiveCube a b) := by
  have ht : ∀ t ∈ positiveCube a b, 0 < t (Fin.last 4) :=
    fun t ht => ha.trans_le (ht _ (mem_univ _)).1
  have hlast : ContinuousOn (fun t : Point => t (Fin.last 4)) (positiveCube a b) :=
    (continuous_apply _).continuousOn
  have hsum : Continuous (fun t : Point => ∑ i, t i) := by fun_prop
  have harg : ContinuousOn (fun t => (level t - ∑ i, t i) / t (Fin.last 4))
      (positiveCube a b) :=
    (hlevel.continuousOn.sub hsum.continuousOn).div hlast (fun t ht' => (ht t ht').ne')
  have hfactor := continuous_actualExtendedThirdLowerFactor.comp_continuousOn harg
  have hc : ContinuousOn (fun t => 4 * actualExtendedThirdLowerFactor
      ((level t - ∑ i, t i) / t (Fin.last 4)) / t (Fin.last 4))
      (positiveCube a b) :=
    (continuousOn_const.mul hfactor).div hlast (fun t ht' => (ht t ht').ne')
  apply hc.congr
  intro t ht'
  change primeOwnCubeGatedProfile (level t) t =
    4 * actualExtendedThirdLowerFactor ((level t - ∑ i, t i) / t (Fin.last 4)) /
      t (Fin.last 4)
  rw [p1PrimeOwnCubeGatedProfile_eq_profile _ t (ht t ht'),
    p1PrimeTupleMinusProfile_eq_lowerFactor _ t (ht t ht')]

end P1LiteralVariableFifthCompactSupplier
namespace P1OriginalFifthIntegral
def reciprocalWeight (t : Fin 5 → ℝ) : ℝ := ∏ i, 1 / t i

theorem continuousOn_reciprocalWeight {a b : ℝ} (ha : 0 < a) :
    ContinuousOn reciprocalWeight (univ.pi (fun _ : Fin 5 => Icc a b)) := by
  unfold reciprocalWeight
  apply continuousOn_finsetProd Finset.univ
  intro i _
  exact continuousOn_const.div (continuous_apply i).continuousOn
    (fun t ht => (ha.trans_le (ht i (mem_univ _)).1).ne')

end P1OriginalFifthIntegral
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
namespace P1ActualVariableFifthPositiveCellLimit
open P1OriginalVariableFourthContinuation
abbrev Point5 := Fin 5 → ℝ
private theorem finiteMax_filter_all {ι : Type*} (rows : Finset ι)
    (eligible : ι → Prop) (f : ι → ℝ) (a : ℝ) :
    finiteMax rows eligible f a = finiteMax (rows.filter eligible) (fun _ => True) f a := by
  simp [finiteMax, finiteValues]

private theorem finiteMax_insert_all {ι : Type*} (rows : Finset ι)
    (f : ι → ℝ) (a : ℝ) (r : ι) :
    finiteMax (insert r rows) (fun _ => True) f a =
      max (f r) (finiteMax rows (fun _ => True) f a) := by
  simpa only [finiteMax, finiteValues, Finset.filter_true, Finset.image_insert,
    Finset.insert_comm] using
      (Finset.max'_insert (f r) (insert a (rows.image f))
        (by exact ⟨a, Finset.mem_insert_self _ _⟩))

private theorem continuous_finiteMax_moving {ι : Type*} (rows : Finset ι)
    (f : ι → Point5 → ℝ) (a : Point5 → ℝ) (ha : Continuous a) :
    (∀ r ∈ rows, Continuous (f r)) →
      Continuous (fun t => finiteMax rows (fun _ => True) (fun r => f r t) (a t)) := by
  induction rows using Finset.induction_on with
  | empty =>
    intro _hf
    simpa [finiteMax, finiteValues] using ha
  | @insert r rows hr ih =>
    intro hf
    have hcont := (hf r (Finset.mem_insert_self _ _)).sup
      (ih (fun s hs => hf s (Finset.mem_insert_of_mem hs)))
    simpa only [finiteMax_insert_all] using hcont


end P1ActualVariableFifthPositiveCellLimit
namespace P2OriginalFourthCapProducerInterface
structure ProducerRow where
  lo : Fin 4 → ℕ
  hi : Fin 4 → ℕ
  mask : ℕ

end P2OriginalFourthCapProducerInterface
namespace P2OriginalFourthCapProducerInterface
abbrev Point := Fin 4 → ℝ
abbrev QEndpoint := Fin 4 → ℚ
structure Affine where
  constant : ℚ
  coefficient : Fin 4 → ℚ

def Affine.eval (a : Affine) (t : Point) : ℝ :=
  a.constant + ∑ i, (a.coefficient i : ℝ) * t i

def tentPlane (I : Finset (Fin 4)) (side : Bool) : Affine :=
  if side then ⟨57 / 64, fun i => if i ∈ I then -3 / 2 else 0⟩
  else ⟨1 / 2, fun i => if i ∈ I then 1 / 2 else 0⟩

def newCap (I : Finset (Fin 4)) (t : Point) : ℝ :=
  min ((tentPlane I false).eval t) ((tentPlane I true).eval t)

def ProducerRow.selected (r : ProducerRow) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => Nat.testBit r.mask i.val)

def ProducerRow.lower (r : ProducerRow) : QEndpoint := fun i => (r.lo i : ℚ) / 204800
def ProducerRow.upper (r : ProducerRow) : QEndpoint := fun i => (r.hi i : ℚ) / 204800

def ProducerRow.box (r : ProducerRow) : Set Point :=
  {t | (∀ i, (r.lower i : ℝ) ≤ t i) ∧ (∀ i, t i ≤ (r.upper i : ℝ))}

def ProducerRow.candidate (r : ProducerRow) (t : Point) : ℝ := newCap r.selected t
def ProducerRow.bufferedCandidate (r : ProducerRow) (e : ℝ) (t : Point) : ℝ :=
  r.candidate t - 2 * e

end P2OriginalFourthCapProducerInterface
namespace P1OriginalVariableFourthProfileRegularity
open P2OriginalFourthCapProducerInterface
def fixedMax {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (profile : ι → Point → ℝ) (t : Point) : ℝ :=
  (insert seed (rows.image (fun r => profile r t))).max'
    (by exact ⟨seed, Finset.mem_insert_self _ _⟩)

private theorem fixedMax_insert {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (profile : ι → Point → ℝ) (r : ι) (t : Point) :
    fixedMax seed (insert r rows) profile t =
      max (profile r t) (fixedMax seed rows profile t) := by
  classical
  simpa only [fixedMax, Finset.image_insert, Finset.insert_comm] using
    (Finset.max'_insert (profile r t) (insert seed (rows.image (fun s => profile s t)))
      (by exact ⟨seed, Finset.mem_insert_self _ _⟩))

theorem continuous_fixedMax {ι : Type*} (seed : ℝ) (rows : Finset ι)
    (profile : ι → Point → ℝ) :
    (∀ r ∈ rows, Continuous (profile r)) → Continuous (fixedMax seed rows profile) := by
  classical
  induction rows using Finset.induction_on with
  | empty =>
      intro _
      have heq : fixedMax seed (∅ : Finset ι) profile = fun _ : Point => seed := by
        funext t
        simp [fixedMax]
      rw [heq]
      exact continuous_const
  | @insert r rows _hr ih =>
      intro hrow
      have hr : Continuous (profile r) := hrow r (Finset.mem_insert_self _ _)
      have hs : Continuous (fixedMax seed rows profile) :=
        ih (fun s hs => hrow s (Finset.mem_insert_of_mem hs))
      have heq : fixedMax seed (insert r rows) profile =
          fun t => max (profile r t) (fixedMax seed rows profile t) := by
        funext t
        exact fixedMax_insert seed rows profile r t
      rw [heq]
      exact hr.sup hs

theorem continuous_bufferedCandidate (r : ProducerRow) (e : ℝ) :
    Continuous (r.bufferedCandidate e) := by
  have ha (a : Affine) : Continuous (a.eval) := by
    unfold Affine.eval
    fun_prop
  unfold ProducerRow.bufferedCandidate ProducerRow.candidate newCap
  exact ((ha _).min (ha _)).sub continuous_const
end P1OriginalVariableFourthProfileRegularity
namespace P1OriginalVariableFourthCellTestLimit
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthProfileRegularity
def fixedCellExponent (e : ℝ) (rows : Finset ProducerRow)
    (E : Finset ProducerRow) (seed : ℝ) (t : Point) : ℝ :=
  fixedMax seed (rows.filter (fun r => r ∈ E))
    (fun r => r.bufferedCandidate e) t

theorem continuous_fixedCellExponent (e : ℝ) (rows : Finset ProducerRow)
    (E : Finset ProducerRow) (seed : ℝ) :
    Continuous (fixedCellExponent e rows E seed) := by
  exact continuous_fixedMax seed _ _ (fun r _ =>
    continuous_bufferedCandidate r e)

end P1OriginalVariableFourthCellTestLimit
namespace P1OriginalVariableFourthEligibilityPartition
open P2OriginalFourthCapProducerInterface
abbrev WallKey (rows : Finset ProducerRow) := {r // r ∈ rows} × (Fin 4 × Bool)
abbrev Pattern (rows : Finset ProducerRow) := WallKey rows → Bool

def eligibleRows (rows : Finset ProducerRow) (licensed : ProducerRow → Prop)
    (s : Pattern rows) : Finset ProducerRow :=
  rows.filter (fun r => licensed r ∧ ∀ (hr : r ∈ rows) (i : Fin 4),
    s (⟨r, hr⟩, (i, false)) = true ∧ s (⟨r, hr⟩, (i, true)) = true)

end P1OriginalVariableFourthEligibilityPartition
namespace P1ActualVariableFourthFifthCellTestLimit
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthCellTestLimit P1OriginalVariableFourthEligibilityPartition
abbrev Point5 := Fin 5 → ℝ
def firstFour : Point5 →L[ℝ] Point :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (i.castLE (by decide : 4 ≤ 5)))

def fixedOld4 (e seed : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (s : Pattern rows) (t : Point5) : ℝ :=
  fixedCellExponent e rows (eligibleRows rows licensed s) seed (firstFour t)

theorem continuous_fixedOld4 (e seed : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (s : Pattern rows) :
    Continuous (fixedOld4 e seed rows licensed s) :=
  (continuous_fixedCellExponent e rows (eligibleRows rows licensed s) seed).comp firstFour.continuous

def fixedOldTest (e seed : ℝ) (rows : Finset ProducerRow)
    (licensed : ProducerRow → Prop) (s : Pattern rows) (t : Point5) : ℝ :=
  primeOwnCubeGatedProfile (fixedOld4 e seed rows licensed s t) t

theorem continuousOn_fixedOldTest (e seed a b : ℝ) (ha : 0 < a)
    (rows : Finset ProducerRow) (licensed : ProducerRow → Prop) (s : Pattern rows) :
    ContinuousOn (fixedOldTest e seed rows licensed s)
      (univ.pi (fun _ : Fin 5 => Icc a b)) :=
  P1LiteralVariableFifthCompactSupplier.continuousOn_movingOwnCubeProfile a b ha _
    (continuous_fixedOld4 e seed rows licensed s)


#print axioms P1OriginalVariableFourthProfileRegularity.continuous_fixedMax
#print axioms P1OriginalVariableFourthProfileRegularity.continuous_bufferedCandidate
#print axioms P1OriginalVariableFourthCellTestLimit.continuous_fixedCellExponent
#print axioms continuous_fixedOld4
#print axioms continuousOn_fixedOldTest
end P1ActualVariableFourthFifthCellTestLimit
end
end ImbalancedChen
