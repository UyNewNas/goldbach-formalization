import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace ImbalancedChen
noncomputable section
open Set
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
def cap : ℝ := 153 / 256

def A (t : ℝ) : ℝ := (1 + t) / 2
def C (t : ℝ) : ℝ := 57 / 64 - 3 / 2 * t
def B (t : ℝ) : ℝ := cap - 3 / 8 * t

/-- The original three-way minimum, before removing its middle branch. -/
def v (t : ℝ) : ℝ := min (A t) (min ((32 - 34 * t) / 39) (C t))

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
open P5OldFifthFrozenUpperSurrogate P1OriginalPrefixRowDecodeSoundness P1OriginalFifthRawBoxSelectorEquivalence
def ownCubeThreshold (t : Point) : ℝ := (∑ i : Fin 5, t i) + 2 * t 4

def frozenCeiling (picks : ParentPicks) (t : Point) : ℝ :=
  max (frozenParentUpper picks t) (ownCubeThreshold t)

def frozenGap (picks : ParentPicks) (raw : FifthWireRow) (t : Point) : ℝ :=
  rawCandidate 0 raw t - frozenCeiling picks t

end P5OldFifthFrozenGapConcavity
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

#print axioms frozenUpperPositiveKernel_ge_Q
end P5OldFifthPointwiseQ
end
end ImbalancedChen
