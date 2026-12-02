import ImbalancedChen.Part3ActualCuspDenominatorClasses
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! Exact finite character inversion on the original denominator's unit group.
This is the initial-series side of Young's continued cusp family. -/
namespace ImbalancedChen.Part3
noncomputable section
open Complex Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualCuspDenominatorClasses20261110 NativeAllCuspEisenstein20261026b
open ActualCharacterCuspExpansion20261110

namespace ActualYoungCuspCoefficients20261110

/-- Young's original initial D-function in terms of the actual normalized
cusp series at the actual denominator and signed unit. -/
def D {N q : ℕ} [NeZero N] (χ : DirichletCharacter ℂ q)
    (f : {f : ℕ // f ∈ N.divisors}) (s : ℂ) (z : ℍ) : ℂ :=
  ∑' u : (ZMod (band N f.1))ˣ,
    χ (-(unitInteger (Nat.mem_divisors.mp f.2).1 u) : ZMod q)*
      cuspEisenstein N (parameterFrame ⟨f,u⟩) s z

end ActualYoungCuspCoefficients20261110

namespace ActualYoungCriticalCusps20261110
open ActualYoungCuspCoefficients20261110 (D)

private theorem band_pos {N : ℕ} [NeZero N] (f : {f : ℕ // f ∈ N.divisors}) : 0 < band N f.1 :=
  Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1 (NeZero.pos N))

/-- The primitive character at its actual conductor evaluates the same
signed unit as the character on the original denominator band. -/
theorem initial_band_D {N : ℕ} [NeZero N] (f : {f : ℕ // f ∈ N.divisors})
    (ξ : DirichletCharacter ℂ (band N f.1)) (s : ℂ) (z : ℍ) :
    D ξ.primitiveCharacter f s z = ∑' u : (ZMod (band N f.1))ˣ,
      ξ (-(u : ZMod (band N f.1)))*cuspEisenstein N (parameterFrame ⟨f,u⟩) s z := by
  let : NeZero (band N f.1) := ⟨(band_pos f).ne'⟩
  let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  unfold D
  apply tsum_congr
  intro u
  let hd := (Nat.mem_divisors.mp f.2).1
  let U := unitInteger hd u
  have hH : (band N f.1 : ℤ) ∣ (N : ℤ) := by exact_mod_cast (Nat.gcd_dvd_left f.1 (N/f.1)).trans hd
  have hu : IsCoprime (-U) (band N f.1 : ℤ) := by
    obtain ⟨a,b,hab⟩ := (unitInteger_coprime hd u).of_isCoprime_of_dvd_right hH
    exact ⟨-a,b,by simpa [U] using hab⟩
  have H := DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ.primitiveCharacter ξ.conductor_dvd_level hu
  rw [ξ.changeLevel_primitiveCharacter] at H
  have hcast : ((-U : ℤ) : ZMod (band N f.1)) = -(u : ZMod (band N f.1)) := by
    rw [Int.cast_neg,unitInteger_cast]
  rw [hcast] at H
  simpa only [U,Int.cast_neg] using congrArg (fun c : ℂ => c*cuspEisenstein N (parameterFrame ⟨f,u⟩) s z) H.symm

/-- Finite character inversion selects the actual individual cusp with
normalization equal to the inverse of the original band's totient. -/
theorem parameter_initial_character_sum {N : ℕ} [NeZero N] (a : Parameters N) (s : ℂ) (z : ℍ) :
    letI : NeZero (band N a.1.1) := ⟨(band_pos a.1).ne'⟩
    ((band N a.1.1).totient : ℂ)⁻¹ * ∑ ξ : DirichletCharacter ℂ (band N a.1.1),
      ξ ((-(a.2 : ZMod (band N a.1.1)))⁻¹)*D ξ.primitiveCharacter a.1 s z =
    cuspEisenstein N (parameterFrame a) s z := by
  classical
  obtain ⟨f,u⟩ := a
  let H := band N f.1
  let : NeZero H := ⟨(band_pos f).ne'⟩
  let F := fun v : (ZMod H)ˣ => cuspEisenstein N (parameterFrame ⟨f,v⟩) s z
  have hu : IsUnit (-(u : ZMod H)) := u.isUnit.neg
  have hsum (v : (ZMod H)ˣ) :
      (∑ ξ : DirichletCharacter ℂ H, ξ ((-(u : ZMod H))⁻¹)*ξ (-(v : ZMod H))) =
      if u = v then (H.totient : ℂ) else 0 := by
    simpa only [neg_inj,Units.val_inj] using
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (-(v : ZMod H))
  have hΦ : (H.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (band_pos f)).ne'
  change (H.totient : ℂ)⁻¹ * (∑ ξ : DirichletCharacter ℂ H,
    ξ ((-(u : ZMod H))⁻¹)*D ξ.primitiveCharacter f s z) = F u
  calc
    _ = (H.totient : ℂ)⁻¹ * (∑ ξ : DirichletCharacter ℂ H, ∑ v : (ZMod H)ˣ,
        (ξ ((-(u : ZMod H))⁻¹)*ξ (-(v : ZMod H)))*F v) := by
      congr 1
      simp_rw [initial_band_D f _ s z,tsum_fintype,Finset.mul_sum,← mul_assoc]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hsum,ite_mul,zero_mul]
      simp [hΦ]

/-- The same finite inversion on the original allowed-row series of any
integral cusp frame on its initial half-plane. -/
theorem original_cusp_initial_character_sum (N : ℕ) [NeZero N] (g : SL(2, ℤ))
    (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    let a := (youngCuspEquiv N).symm (nativeFrameOrbit N g)
    letI : NeZero (band N a.1.1) := ⟨(band_pos a.1).ne'⟩
    ((band N a.1.1).totient : ℂ)⁻¹ * ∑ ξ : DirichletCharacter ℂ (band N a.1.1),
      ξ ((-(a.2 : ZMod (band N a.1.1)))⁻¹)*D ξ.primitiveCharacter a.1 s z = cuspEisenstein N g s z := by
  let a := (youngCuspEquiv N).symm (nativeFrameOrbit N g)
  have he : nativeFrameOrbit N (parameterFrame a) = nativeFrameOrbit N g :=
    (youngCuspEquiv N).apply_symm_apply _
  exact (parameter_initial_character_sum a s z).trans
    (cuspEisenstein_eq_of_nativeFrameOrbit_eq N he s hs z)

end ActualYoungCriticalCusps20261110
end
end ImbalancedChen.Part3
