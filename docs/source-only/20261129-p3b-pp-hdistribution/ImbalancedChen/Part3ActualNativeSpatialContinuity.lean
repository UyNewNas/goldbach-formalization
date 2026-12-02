import ImbalancedChen.Part3ActualIncomingSpatialContinuity
import ImbalancedChen.Part3ActualYoungInitialMatrix
import ImbalancedChen.Part3ActualCompletedPrincipalInitialHalfPlane
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! Spatial continuity of the literal original Young finite inversion.
Every Cramer coefficient and incoming cusp index is kept unchanged. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110
open ActualYoungCuspCoefficients20261110 ActualYoungDilationInverse20261110
open ActualCriticalCuspEvaluation20261110 ActualOrdinaryContinuousModes20261110
open ActualContinuousSpatialProfiles20261110 Gamma0DegeneracyMapSourceOnly

def criticalD {q L : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hL : 0 < L)
    (j : Div L) (s : ℂ) (z : ℍ) : ℂ :=
  let K := kernelMatrix χ s L
  K.cramer (fun b : Div L => ordinary χ s (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • z)) j /
    (K.det * levelFactor (q ^ 2 * L) (q * j.1) s)

/-- The original spatial numerator is a finite combination of the same
incoming functions. The determinant and level factor are independent of z. -/
theorem criticalD_spatial {q L : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hL : 0 < L)
    (j : Div L) (t : ℝ) : Continuous (criticalD χ hL j (criticalPoint t)) := by
  let K := kernelMatrix χ (criticalPoint t) L
  change Continuous (fun z : ℍ => K.cramer (fun b : Div L => incoming χ (dilation hL b) t z) j /
    (K.det * levelFactor (q ^ 2 * L) (q * j.1) (criticalPoint t)))
  simp only [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]
  exact (continuous_finsetSum _ (fun b _ =>
    continuous_const.mul (incoming_spatial χ (dilation hL b) t))).div_const _

end ImbalancedChen.Part3.ActualYoungCriticalD20261110

namespace ImbalancedChen.Part3.ActualYoungCriticalCusps20261110
open ActualYoungDilationInverse20261110 ActualYoungCriticalD20261110
open ActualCuspDenominatorClasses20261110 ActualCriticalCuspEvaluation20261110

private theorem band_pos {N : ℕ} [NeZero N] (f : Div N) : 0 < band N f.1 :=
  Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1 (NeZero.pos N))

private structure Slot (N f q : ℕ) where
  L : ℕ
  pos : 0 < L
  j : Div L
  level : q^2*L = N
  denominator : q*j.1 = f

private def slot {q N : ℕ} [NeZero N] (hq : 0 < q) (f : Div N) (hd : q ∣ band N f.1) :
    Slot N f.1 q := by
  let M := N/f.1
  let j := f.1/q
  let k := M/q
  have hqf := hd.trans (Nat.gcd_dvd_left f.1 M)
  have hqM := hd.trans (Nat.gcd_dvd_right f.1 M)
  have hf := (Nat.mem_divisors.mp f.2).1
  have hfpos := Nat.pos_of_dvd_of_pos hf (NeZero.pos N)
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hf) hfpos
  have hj : 0 < j := Nat.div_pos (Nat.le_of_dvd hfpos hqf) hq
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hM hqM) hq
  have h₁ : q*j = f.1 := Nat.mul_div_cancel' hqf
  have h₂ : q*k = M := Nat.mul_div_cancel' hqM
  refine ⟨j*k,Nat.mul_pos hj hk,⟨j,Nat.mem_divisors.mpr ⟨dvd_mul_right j k,(Nat.mul_pos hj hk).ne'⟩⟩,?_,h₁⟩
  calc
    q^2*(j*k) = (q*j)*(q*k) := by ring
    _ = N := by rw [h₁,h₂,Nat.mul_div_cancel' hf]

def continuedDAt {N q : ℕ} [NeZero q] [NeZero N] (χ : DirichletCharacter ℂ q)
    (f : Div N) (hd : q ∣ band N f.1) (s : ℂ) (z : ℍ) : ℂ :=
  let S := slot (NeZero.pos q) f hd
  criticalD χ S.pos S.j s z

private def fromBand {N : ℕ} [NeZero N] (f : Div N) (ξ : DirichletCharacter ℂ (band N f.1))
    (s : ℂ) (z : ℍ) : ℂ := by
  letI : NeZero (band N f.1) := ⟨(band_pos f).ne'⟩
  letI : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  exact continuedDAt ξ.primitiveCharacter f ξ.conductor_dvd_level s z

def parameterFamily {N : ℕ} [NeZero N] (a : Parameters N) (s : ℂ) (z : ℍ) : ℂ := by
  letI : NeZero (band N a.1.1) := ⟨(band_pos a.1).ne'⟩
  exact ((band N a.1.1).totient : ℂ)⁻¹ * ∑ ξ : DirichletCharacter ℂ (band N a.1.1),
    ξ ((-(a.2 : ZMod (band N a.1.1)))⁻¹)*fromBand a.1 ξ s z

theorem continuedDAt_spatial {N q : ℕ} [NeZero q] [NeZero N] (χ : DirichletCharacter ℂ q)
    (f : Div N) (hd : q ∣ band N f.1) (t : ℝ) : Continuous (continuedDAt χ f hd (criticalPoint t)) :=
  criticalD_spatial χ (slot (NeZero.pos q) f hd).pos (slot (NeZero.pos q) f hd).j t

end ImbalancedChen.Part3.ActualYoungCriticalCusps20261110

open ImbalancedChen.Part3.ActualYoungDilationInverse20261110
open ImbalancedChen.Part3.ActualCuspDenominatorClasses20261110

local instance (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1 (NeZero.pos N))).ne'⟩

namespace ImbalancedChen.Part3.ActualYoungFormalClass20261110
open ActualYoungDilationInverse20261110 ActualYoungCriticalCusps20261110
open ActualCuspDenominatorClasses20261110 ActualCriticalCuspEvaluation20261110

abbrev CharacterSlots (N : ℕ) := (f : Div N) × DirichletCharacter ℂ (band N f.1)

def channelFunction {N : ℕ} [NeZero N] (f : Div N) (ξ : DirichletCharacter ℂ (band N f.1))
    (s : ℂ) (z : ℍ) : ℂ := by
  letI : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  exact continuedDAt ξ.primitiveCharacter f ξ.conductor_dvd_level s z

abbrev physicalFamily (N : ℕ) [NeZero N] (t : ℝ) : Parameters N → (ℍ → ℂ) :=
  fun a => parameterFamily a (criticalPoint t)

end ImbalancedChen.Part3.ActualYoungFormalClass20261110

namespace ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
open ActualYoungDilationInverse20261110 ActualYoungFormalClass20261110
open ActualYoungCriticalCusps20261110 ActualCuspDenominatorClasses20261110 ActualCriticalCuspEvaluation20261110

theorem channel_spatial {N : ℕ} [NeZero N] (i : CharacterSlots N) (t : ℝ) :
    Continuous (channelFunction i.1 i.2 (criticalPoint t)) := by
  let : NeZero i.2.conductor := ⟨i.2.conductor_ne_zero⟩
  exact continuedDAt_spatial i.2.primitiveCharacter i.1 i.2.conductor_dvd_level t

theorem native_spatial {N : ℕ} [NeZero N] (a : Parameters N) (t : ℝ) :
    Continuous (physicalFamily N t a) := by
  classical
  rcases a with ⟨f, u⟩
  change Continuous (fun z : ℍ => ((band N f.1).totient : ℂ)⁻¹ *
    ∑ ξ : DirichletCharacter ℂ (band N f.1),
      ξ ((-(u : ZMod (band N f.1)))⁻¹) * channelFunction f ξ (criticalPoint t) z)
  exact continuous_const.mul (continuous_finsetSum _ (fun ξ _ =>
    continuous_const.mul (channel_spatial (⟨f, ξ⟩ : CharacterSlots N) t)))

end ImbalancedChen.Part3.ActualContinuousSpatialProfiles20261110
end

/-! The conductor-one branch of the original Young continuation agrees
with the original normalized (D)-function on its initial half-plane. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110

noncomputable section
open UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
open PrimitiveEisensteinParameterAnalytic
open CharacterEisensteinSeries CharacterEisensteinRowAction
open Gamma0DegeneracyMapSourceOnly OriginalCharacterPairDilation20261102s
open ActualYoungCuspCoefficients20261110 ActualYoungDilationInverse20261110

/-- The ordinary family uses exactly the original character series in
the conductor-one branch. -/
theorem ordinary_initial_conductor_one (χ : DirichletCharacter ℂ 1)
    (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    ordinary χ s z = characterEisenstein Nat.one_pos χ s z := by
  rw [ordinary, if_pos rfl, principalOrdinary_eq_initial s hs]
  have hχ (t : ZMod 1) : χ t = 1 := by
    rw [Subsingleton.elim t 1, map_one]
  have hz : scaledPoint 1 Nat.one_pos z = z := by
    apply UpperHalfPlane.ext
    simp only [scaledPoint_coe, Nat.cast_one, one_mul]
  simp only [characterEisenstein, primitiveComplexEisenstein, characterSeed,
    primitiveWeight, characterWeight, hχ, hz, one_mul]

/-- Original Cramer continuation in the conductor-one character slot. -/
theorem criticalD_initial_conductor_one {L : ℕ} (hL : 0 < L) (χ : DirichletCharacter ℂ 1)
    (s : ℂ) (hs : 1 < s.re) (j : ActualYoungDilationInverse20261110.Div L) (z : ℍ) :
    letI : NeZero ((1 : ℕ)^2*L) := ⟨mul_ne_zero (pow_ne_zero _ Nat.one_ne_zero) hL.ne'⟩
    criticalD χ hL j s z = D χ (lifted Nat.one_pos hL j) s z := by
  have hV : (fun b : ActualYoungDilationInverse20261110.Div L =>
      ordinary χ s (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • z)) =
      (fun b => characterLatticeOldform Nat.one_pos χ (dilation hL b) s z) := by
    funext b
    exact ordinary_initial_conductor_one χ s hs _
  unfold criticalD
  rw [hV]
  exact original_D_eq_oldform_cramer Nat.one_pos hL χ s hs j z

end
end ImbalancedChen.Part3.ActualYoungCriticalD20261110


namespace ImbalancedChen.Part3.ActualYoungCriticalCusps20261110

noncomputable section
open UpperHalfPlane
open ActualCuspDenominatorClasses20261110
open ActualYoungDilationInverse20261110 ActualYoungCuspCoefficients20261110
open ActualYoungCriticalD20261110

private theorem relevel_conductor_one {L N : ℕ} [NeZero N] (hL : 0 < L)
    (χ : DirichletCharacter ℂ 1) (j : ActualYoungDilationInverse20261110.Div L)
    (f : ActualYoungDilationInverse20261110.Div N)
    (hN : (1 : ℕ)^2*L = N) (hf : (1 : ℕ)*j.1 = f.1)
    (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    criticalD χ hL j s z = D χ f s z := by
  subst N
  have he : lifted Nat.one_pos hL j = f := Subtype.ext hf
  simpa only [he] using criticalD_initial_conductor_one hL χ s hs j z

/-- The original continued component at any occupied level agrees with
the original conductor-one (D) at the same denominator. -/
theorem continuedDAt_initial_conductor_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ 1) (f : ActualYoungDilationInverse20261110.Div N)
    (hd : 1 ∣ band N f.1) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    continuedDAt χ f hd s z = D χ f s z := by
  let S := slot Nat.one_pos f hd
  exact relevel_conductor_one S.pos χ S.j f S.level S.denominator s hs z

end
end ImbalancedChen.Part3.ActualYoungCriticalCusps20261110
