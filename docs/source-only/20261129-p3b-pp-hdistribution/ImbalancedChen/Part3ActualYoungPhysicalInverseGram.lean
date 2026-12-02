import ImbalancedChen.Part3ActualYoungFormalClass

/-! The inverse-Gram kernel of the same physical Young cusp functions. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalProjection20261110

noncomputable section
attribute [local instance] Classical.propDecidable
open Complex Matrix UpperHalfPlane Set
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualYoungFormalClass20261110 ActualYoungCriticalCusps20261110
open ActualYoungCriticalD20261110 ActualCriticalCuspEvaluation20261110
open ActualYoungDilationInverse20261110 ActualYoungCuspCoefficients20261110
open ActualCuspDenominatorClasses20261110 Gamma0DegeneracyMapSourceOnly
open private inverse_value from ImbalancedChen.Part3ActualYoungFormalClass

local instance bandNe (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1 (NeZero.pos N))).ne'⟩

private theorem character_delta {H : ℕ} [NeZero H] (u v : (ZMod H)ˣ) :
    (∑ ξ : DirichletCharacter ℂ H, star (ξ (-(u : ZMod H)))*ξ (-(v : ZMod H))) =
      if u = v then (H.totient : ℂ) else 0 := by
  have invValue (ξ : DirichletCharacter ℂ H) : star (ξ (-(u : ZMod H))) = ξ ((-(u : ZMod H))⁻¹) := by
    exact (inverse_value ξ _ u.isUnit.neg).symm
  simp_rw [invValue]
  simpa only [neg_inj,Units.val_inj] using
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit.neg (-(v : ZMod H))

theorem local_projection {H : ℕ} [NeZero H] (A B : (ZMod H)ˣ → ℂ) :
    (∑ ξ : DirichletCharacter ℂ H,
      star (∑ u : (ZMod H)ˣ,ξ (-(u : ZMod H))*A u)*(∑ v : (ZMod H)ˣ,ξ (-(v : ZMod H))*B v)) =
      (H.totient : ℂ)*∑ u : (ZMod H)ˣ,star (A u)*B u := by
  classical
  let V := fun (ξ : DirichletCharacter ℂ H) (u : (ZMod H)ˣ) => ξ (-(u : ZMod H))
  have term (ξ : DirichletCharacter ℂ H) :
      star (∑ u : (ZMod H)ˣ,V ξ u*A u)*(∑ v : (ZMod H)ˣ,V ξ v*B v) =
        ∑ u : (ZMod H)ˣ,∑ v : (ZMod H)ˣ,(star (V ξ u)*V ξ v)*(star (A u)*B v) := by
    rw [star_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [star_mul]
    ring
  change (∑ ξ : DirichletCharacter ℂ H,star (∑ u : (ZMod H)ˣ,V ξ u*A u)*(∑ v : (ZMod H)ˣ,V ξ v*B v)) = _
  simp_rw [term]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,show ∀ v : (ZMod H)ˣ, (∑ ξ : DirichletCharacter ℂ H,star (V ξ u)*V ξ v) =
    if u = v then (H.totient : ℂ) else 0 from character_delta u,ite_mul,zero_mul]
  simp

/-- Young's inverse-Gram weights for two evaluations of the original
functions. The star is on the first factor, and 4π enters once. -/
theorem actual_inverse_gram_kernel (N : ℕ) [NeZero N] (t : ℝ) (z w : ℍ) :
    (∑ f : Div N, ∑ ξ : DirichletCharacter ℂ (band N f.1),
      star (channelFunction f ξ (criticalPoint t) z)*channelFunction f ξ (criticalPoint t) w /
        (4*(Real.pi : ℂ)*((band N f.1).totient : ℂ))) =
    ∑ a : Parameters N, star (physicalFamily N t a z)*physicalFamily N t a w/(4*(Real.pi : ℂ)) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  let A := fun u : (ZMod (band N f.1))ˣ => physicalFamily N t ⟨f,u⟩ z
  let B := fun u : (ZMod (band N f.1))ˣ => physicalFamily N t ⟨f,u⟩ w
  have hφ : ((band N f.1).totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (band N f.1)))).ne'
  have H := local_projection A B
  simp only [A,B,physicalFamily,direct_channel] at H
  rw [← Finset.sum_div,← Finset.sum_div,H]
  field_simp [hφ,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

end
end ImbalancedChen.Part3.ActualYoungCriticalProjection20261110

