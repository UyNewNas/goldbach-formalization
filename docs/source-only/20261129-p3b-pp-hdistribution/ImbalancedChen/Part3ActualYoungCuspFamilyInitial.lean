import ImbalancedChen.Part3ActualCharacterInitialIdentity

/-! Initial identification of the original Young Cramer family at every
actual primitive conductor, denominator and projective cusp. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalCusps20261110
noncomputable section
open Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups BigOperators
open ActualYoungCriticalD20261110 ActualYoungDilationInverse20261110
open ActualCuspDenominatorClasses20261110 ActualYoungCuspCoefficients20261110
open ActualCharacterCuspExpansion20261110 NativeAllCuspEisenstein20261026b
open private band_pos from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private slot from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private Slot.pos Slot.j Slot.level Slot.denominator from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private fromBand from ImbalancedChen.Part3ActualNativeSpatialContinuity

private theorem relevel_initial {q L N : ℕ} [NeZero q] [NeZero N] (hq : 0 < q) (hL : 0 < L)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (j : Div L) (f : Div N)
    (hN : q^2*L = N) (hf : q*j.1 = f.1) (z : ℍ) (s : ℂ) (hs : 1 < s.re) :
    criticalD χ hL j s z = D χ f s z := by
  subst N
  have he : lifted hq hL j = f := Subtype.ext hf
  simpa only [he] using criticalD_initial hq hL χ hχ s hs j z

theorem continuedDAt_initial {N q : ℕ} [NeZero q] [NeZero N] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (f : Div N) (hd : q ∣ band N f.1) (s : ℂ)
    (hs : 1 < s.re) (z : ℍ) :
    continuedDAt χ f hd s z = D χ f s z := by
  let S := slot (NeZero.pos q) f hd
  exact relevel_initial (NeZero.pos q) (Slot.pos S) χ hχ (Slot.j S) f (Slot.level S) (Slot.denominator S) z s hs

private theorem fromBand_initial {N : ℕ} [NeZero N] (f : Div N)
    (ξ : DirichletCharacter ℂ (band N f.1)) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    fromBand f ξ s z = D ξ.primitiveCharacter f s z := by
  let : NeZero (band N f.1) := ⟨(band_pos f).ne'⟩
  let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  exact continuedDAt_initial ξ.primitiveCharacter ξ.primitiveCharacter_isPrimitive
    f ξ.conductor_dvd_level s hs z

theorem parameterFamily_initial {N : ℕ} [NeZero N] (a : Parameters N) (s : ℂ)
    (hs : 1 < s.re) (z : ℍ) :
    parameterFamily a s z = cuspEisenstein N (parameterFrame a) s z := by
  unfold parameterFamily
  simp_rw [fromBand_initial a.1 _ s hs z]
  exact parameter_initial_character_sum a s z

def cuspFamily (N : ℕ) [NeZero N] (a : NativeCusps N) (s : ℂ) (z : ℍ) : ℂ :=
  parameterFamily ((youngCuspEquiv N).symm a) s z

/-- The original continued Young family recovers the same physical
single-cusp Eisenstein function at every actual initial parameter. -/
theorem cuspFamily_initial (N : ℕ) [NeZero N] (g : SL(2,ℤ)) (s : ℂ)
    (hs : 1 < s.re) (z : ℍ) :
    cuspFamily N (nativeFrameOrbit N g) s z = cuspEisenstein N g s z := by
  let a := (youngCuspEquiv N).symm (nativeFrameOrbit N g)
  have he : nativeFrameOrbit N (parameterFrame a) = nativeFrameOrbit N g :=
    (youngCuspEquiv N).apply_symm_apply _
  exact (parameterFamily_initial a s hs z).trans
    (cuspEisenstein_eq_of_nativeFrameOrbit_eq N he s hs z)

end
end ImbalancedChen.Part3.ActualYoungCriticalCusps20261110
