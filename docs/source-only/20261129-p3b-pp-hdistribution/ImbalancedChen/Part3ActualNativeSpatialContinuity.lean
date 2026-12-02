import ImbalancedChen.Part3ActualIncomingSpatialContinuity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! Spatial continuity of the literal original Young finite inversion.
Every Cramer coefficient and incoming cusp index is kept unchanged. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace ImbalancedChen.Part3.ActualCuspDenominatorClasses20261110

def band (N f : ℕ) : ℕ := f.gcd (N / f)

abbrev Parameters (N : ℕ) := (f : {f : ℕ // f ∈ N.divisors}) × (ZMod (band N f.1))ˣ

end ImbalancedChen.Part3.ActualCuspDenominatorClasses20261110

namespace ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110
open ActualCuspDenominatorClasses20261110

def posPower (x : ℝ) (s : ℂ) := Complex.exp (s * (Real.log x : ℂ))

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * posPower n (-s)

def divisorKernel {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (a b : ℕ) : ℂ :=
  twist χ s (a / a.gcd b) * twist χ s (b / a.gcd b)

def levelFactor (N f : ℕ) (s : ℂ) : ℂ := posPower ((N : ℝ) / (band N f : ℝ)) s

end ImbalancedChen.Part3.ActualYoungCuspCoefficients20261110

namespace ImbalancedChen.Part3.ActualYoungDilationInverse20261110
open ActualYoungCuspCoefficients20261110

abbrev Div (L : ℕ) := {d : ℕ // d ∈ L.divisors}

def kernelMatrix {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (L : ℕ) :
    Matrix (Div L) (Div L) ℂ := fun i j => divisorKernel χ s i.1 j.1

end ImbalancedChen.Part3.ActualYoungDilationInverse20261110

namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110
open ActualYoungCuspCoefficients20261110 ActualYoungDilationInverse20261110
open ActualCriticalCuspEvaluation20261110 ActualOrdinaryContinuousModes20261110
open ActualContinuousSpatialProfiles20261110 Gamma0DegeneracyMapSourceOnly

def dilation {L : ℕ} (hL : 0 < L) (b : Div L) : ℕ+ :=
  ⟨b.1, Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp b.2).1 hL⟩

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
