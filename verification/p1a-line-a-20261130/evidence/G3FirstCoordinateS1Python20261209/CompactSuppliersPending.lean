/- PENDING VALIDATION. Reconstructed from pinned GitHub sources, not a verified copy of the compiler workspace file.
Submitted related local task 93d60cd8b0d9456786a7d6ea35fbbc25; result unavailable after MCP session termination.
Base 2e35b6ab72ac0557a2d56e5f144c6a8694ca01b6. No production edits, no claimed PASS.
Source blobs: {"P1LiteralVariableFifthCompactSupplier":"a303ad4a525dc13c4d9cab5aee9335a77c43d424","P1OriginalCoarseFifthCellIntegral":"00ccbe1c6746950c7acf12030e15b8e497e48cad","P1OriginalVariableFourthContinuation":"fde349120fa6a7a8e7a4ca6150bdbd5fdc85beaa","P1ActualVariableFifthPositiveCellLimit":"86dcbf853c80fd412ce17312d01cd6fe82a2d37a"}
Cache root: /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-all16-pushforward-20261203-hIgFZD/lib
No local or full-cell integrability conclusion claimed. -/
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


#print axioms continuous_actualExtendedThirdLowerFactor
#print axioms actualExtendedThirdLowerFactor_nonneg
#print axioms P1LiteralVariableFifthCompactSupplier.continuousOn_movingOwnCubeProfile
#print axioms P1OriginalFifthIntegral.continuousOn_reciprocalWeight
#print axioms finiteMax_filter_all
#print axioms finiteMax_insert_all
#print axioms continuous_finiteMax_moving
end P1ActualVariableFifthPositiveCellLimit
end
end ImbalancedChen
