import ImbalancedChen.Part3ActualContinuousClassFourier
import ImbalancedChen.Part3ActualYoungFormalClass
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! The finite Gram calculation for the current continuous Fourier coefficients.
The character sum and the native cusp sum are complete. The only conditional
energy lemma is private: the actual coprime coefficient identity must be proved
at its application, rather than retained as a new public input. -/
namespace ImbalancedChen.Part3.OriginalContinuousCuspGram20261110

noncomputable section
open Complex Set Finset MeasureTheory
open scoped BigOperators MatrixGroups
open ActualYoungFormalClass20261110 ActualContinuousClassFourier20261110
open ActualYoungCriticalProjection20261110 ActualOrdinaryContinuousModes20261110
open ActualCriticalCuspEvaluation20261110 ActualCuspDenominatorClasses20261110
open ActualYoungDilationInverse20261110

local instance currentBandNe (N : ℕ) [NeZero N] (f : Div N) : NeZero (band N f.1) :=
  ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp f.2).1
    (NeZero.pos N))).ne'⟩

def markedRow (S : Finset ℕ) (w : ℕ → ℂ) (index : ℕ → ℤ) (R : ℤ → ℂ) : ℂ :=
  ∑ n ∈ S, w n * R (index n)

theorem markedRow_sum {ι : Type*} [Fintype ι] (S : Finset ℕ) (w : ℕ → ℂ)
    (index : ℕ → ℤ) (c : ι → ℂ) (R : ι → ℤ → ℂ) :
    markedRow S w index (fun n => ∑ i : ι, c i * R i n) =
      ∑ i : ι, c i * markedRow S w index (R i) := by
  unfold markedRow
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem character_delta {H : ℕ} [NeZero H] (u v : (ZMod H)ˣ) :
    (∑ ξ : DirichletCharacter ℂ H,
      star (ξ (-(u : ZMod H))) * ξ (-(v : ZMod H))) =
      if u = v then (H.totient : ℂ) else 0 := by
  have invValue (ξ : DirichletCharacter ℂ H) :
      star (ξ (-(u : ZMod H))) = ξ ((-(u : ZMod H))⁻¹) := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    have hu : IsUnit (-(u : ZMod H)) := u.isUnit.neg
    have hn := (hu.map ξ).ne_zero
    have hh : ξ ((-(u : ZMod H))⁻¹) * ξ (-(u : ZMod H)) = 1 := by
      rw [← map_mul, ZMod.inv_mul_of_unit _ hu, map_one]
    field_simp [hn]
    simpa only [eq_comm, mul_comm] using hh
  simp_rw [invValue]
  simpa only [neg_inj, Units.val_inj] using
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit.neg (-(v : ZMod H))

private theorem local_projection {H : ℕ} [NeZero H] (A B : (ZMod H)ˣ → ℂ) :
    (∑ ξ : DirichletCharacter ℂ H,
      star (∑ u : (ZMod H)ˣ, ξ (-(u : ZMod H)) * A u) *
        (∑ v : (ZMod H)ˣ, ξ (-(v : ZMod H)) * B v)) =
      (H.totient : ℂ) * ∑ u : (ZMod H)ˣ, star (A u) * B u := by
  classical
  let V := fun (ξ : DirichletCharacter ℂ H) (u : (ZMod H)ˣ) => ξ (-(u : ZMod H))
  have term (ξ : DirichletCharacter ℂ H) :
      star (∑ u : (ZMod H)ˣ, V ξ u * A u) *
        (∑ v : (ZMod H)ˣ, V ξ v * B v) =
      ∑ u : (ZMod H)ˣ, ∑ v : (ZMod H)ˣ,
        (star (V ξ u) * V ξ v) * (star (A u) * B v) := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [star_mul]
    ring
  change (∑ ξ : DirichletCharacter ℂ H,
    star (∑ u : (ZMod H)ˣ, V ξ u * A u) *
      (∑ v : (ZMod H)ˣ, V ξ v * B v)) = _
  simp_rw [term]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, show ∀ v : (ZMod H)ˣ,
    (∑ ξ : DirichletCharacter ℂ H, star (V ξ u) * V ξ v) =
      if u = v then (H.totient : ℂ) else 0 from character_delta u,
    ite_mul, zero_mul]
  simp

private def inverseSum {N : ℕ} [NeZero N] (f : Div N)
    (X : DirichletCharacter ℂ (band N f.1) → ℂ)
    (u : (ZMod (band N f.1))ˣ) : ℂ :=
  ∑ ξ, inverseWeight f u ξ * X ξ

private theorem recover {N : ℕ} [NeZero N] (f : Div N)
    (X : DirichletCharacter ℂ (band N f.1) → ℂ)
    (χ : DirichletCharacter ℂ (band N f.1)) :
    (∑ u : (ZMod (band N f.1))ˣ,
      χ (-(u : ZMod (band N f.1))) * inverseSum f X u) = X χ := by
  classical
  let H := band N f.1
  let V := fun (η : DirichletCharacter ℂ H) (u : (ZMod H)ˣ) => η (-(u : ZMod H))
  have hφ : (H.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne H))).ne'
  have hu (u : (ZMod H)ˣ) : V χ u * inverseSum f X u =
      (H.totient : ℂ)⁻¹ * ∑ η : DirichletCharacter ℂ H,
        (V χ u * star (V η u)) * X η := by
    simp only [inverseSum, inverseWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    unfold V
    ring
  change (∑ u : (ZMod H)ˣ, V χ u * inverseSum f X u) = _
  simp_rw [hu]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have horth (η : DirichletCharacter ℂ H) :
      (∑ u : (ZMod H)ˣ, V χ u * star (V η u)) =
        if χ = η then (H.totient : ℂ) else 0 := by
    have h := unit_orthogonality χ η
    by_cases e : χ = η
    · simpa only [V, if_pos e] using h
    · simpa only [V, if_neg e] using h
  simp_rw [← Finset.sum_mul, horth, ite_mul, zero_mul]
  have hsum : (∑ η : DirichletCharacter ℂ H,
      if χ = η then (H.totient : ℂ) * X η else 0) =
      (H.totient : ℂ) * X χ := by
    rw [Finset.sum_eq_single_of_mem χ (Finset.mem_univ χ)]
    · simp
    · intro η _ hη
      exact if_neg (Ne.symm hη)
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

private def classProduct (N : ℕ) [NeZero N] (X Y : CharacterSlots N → ℂ) : ℂ :=
  ∑ f : Div N, ∑ ξ : DirichletCharacter ℂ (band N f.1),
    star (X ⟨f, ξ⟩) * Y ⟨f, ξ⟩ /
      (4 * (Real.pi : ℂ) * ((band N f.1).totient : ℂ))

private def nativeProduct (N : ℕ) [NeZero N] (X Y : Parameters N → ℂ) : ℂ :=
  ∑ a : Parameters N, star (X a) * Y a / (4 * (Real.pi : ℂ))

private theorem inverse_gram (N : ℕ) [NeZero N] (X Y : CharacterSlots N → ℂ) :
    classProduct N X Y =
      nativeProduct N
        (fun a => inverseSum a.1 (fun ξ => X ⟨a.1, ξ⟩) a.2)
        (fun a => inverseSum a.1 (fun ξ => Y ⟨a.1, ξ⟩) a.2) := by
  classical
  rw [classProduct, nativeProduct, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  let A := inverseSum f (fun ξ => X ⟨f, ξ⟩)
  let B := inverseSum f (fun ξ => Y ⟨f, ξ⟩)
  have H := local_projection A B
  simp only [A, B, recover] at H
  have hφ : ((band N f.1).totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (band N f.1)))).ne'
  rw [← Finset.sum_div, ← Finset.sum_div, H]
  field_simp [hφ, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem marked_covariance (N : ℕ) [NeZero N] (t : ℝ) (left right : Bool)
    (S T : Finset ℕ) (c d : ℕ → ℂ) (p n : ℕ → ℤ) :
    classProduct N
      (fun i => markedRow S c p (fun a => channelR i left a t))
      (fun i => markedRow T d n (fun a => channelR i right a t)) =
    nativeProduct N
      (fun a => markedRow S c p (fun b => nativeR a left b t))
      (fun a => markedRow T d n (fun b => nativeR a right b t)) := by
  rw [inverse_gram]
  have he (a : Parameters N) (one : Bool) (U : Finset ℕ) (w : ℕ → ℂ)
      (ind : ℕ → ℤ) :
      markedRow U w ind (fun b => nativeR a one b t) =
        inverseSum a.1
          (fun ξ => markedRow U w ind
            (fun b => channelR (⟨a.1, ξ⟩ : CharacterSlots N) one b t)) a.2 :=
    markedRow_sum U w ind _ _
  simp only [he]

private def channelMass (N : ℕ) [NeZero N] (X : CharacterSlots N → ℂ) : ℝ :=
  ∑ f : Div N, ∑ ξ : DirichletCharacter ℂ (band N f.1),
    ‖X ⟨f, ξ⟩‖ ^ 2 / (4 * Real.pi * ((band N f.1).totient : ℝ))

private def nativeMass (N : ℕ) [NeZero N] (X : Parameters N → ℂ) : ℝ :=
  ∑ a : Parameters N, ‖X a‖ ^ 2 / (4 * Real.pi)

private theorem squared_re (x : ℂ) (d : ℝ) :
    (star x * x / (d : ℂ)).re = ‖x‖ ^ 2 / d := by
  rw [Complex.div_ofReal_re, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem class_self_re (N : ℕ) [NeZero N] (X : CharacterSlots N → ℂ) :
    (classProduct N X X).re = channelMass N X := by
  simp only [classProduct, channelMass, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro ξ _
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] using
    squared_re (X ⟨f, ξ⟩) (4 * Real.pi * ((band N f.1).totient : ℝ))

private theorem native_self_re (N : ℕ) [NeZero N] (X : Parameters N → ℂ) :
    (nativeProduct N X X).re = nativeMass N X := by
  simp only [nativeProduct, nativeMass, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    squared_re (X a) (4 * Real.pi)

/-- Exact mass identity on the full current native cusp family. The finite
marked row, including all of its phases, is unchanged on the two sides. -/
theorem marked_native_mass_eq (N : ℕ) [NeZero N] (t : ℝ) (one : Bool)
    (S : Finset ℕ) (w : ℕ → ℂ) (ind : ℕ → ℤ) :
    (∑ a : Parameters N,
      ‖markedRow S w ind (fun n => nativeR a one n t)‖ ^ 2 / (4 * Real.pi)) =
    ∑ f : Div N, ∑ ξ : DirichletCharacter ℂ (band N f.1),
      ‖markedRow S w ind
        (fun n => channelR (⟨f, ξ⟩ : CharacterSlots N) one n t)‖ ^ 2 /
        (4 * Real.pi * ((band N f.1).totient : ℝ)) := by
  change nativeMass N (fun a => markedRow S w ind (fun n => nativeR a one n t)) =
    channelMass N (fun i => markedRow S w ind (fun n => channelR i one n t))
  rw [← native_self_re, ← class_self_re]
  exact congrArg Complex.re (marked_covariance N t one one S S w w ind ind).symm

/-- Internal finite Gram step. A final application must supply the actual
coprime channel identity and its divisor bound, proved from the coefficient
formulas. No cardinality of the marked row occurs in this estimate. -/
private theorem native_energy_le_of_channel_rows
    (N A : ℕ) [NeZero N] (t : ℝ) (one : Bool) (J : Finset ℕ)
    (wSource wReduced : ℕ → ℂ) (sourceIndex reducedIndex : ℕ → ℤ)
    (E : CharacterSlots N → ℂ)
    (hrow : ∀ i : CharacterSlots N,
      markedRow J wSource sourceIndex (fun n => channelR i one n t) =
        E i * markedRow J wReduced reducedIndex (fun n => channelR i one n t))
    (hE : ∀ i : CharacterSlots N, ‖E i‖ ≤ (A.divisors.card : ℝ)) :
    (∑ a : Parameters N,
      ‖markedRow J wSource sourceIndex (fun n => nativeR a one n t)‖ ^ 2) ≤
    (A.divisors.card : ℝ) ^ 2 *
      ∑ a : Parameters N,
        ‖markedRow J wReduced reducedIndex (fun n => nativeR a one n t)‖ ^ 2 := by
  have h :
      (∑ a : Parameters N,
        ‖markedRow J wSource sourceIndex (fun n => nativeR a one n t)‖ ^ 2 /
          (4 * Real.pi)) ≤
      (A.divisors.card : ℝ) ^ 2 *
        ∑ a : Parameters N,
          ‖markedRow J wReduced reducedIndex (fun n => nativeR a one n t)‖ ^ 2 /
            (4 * Real.pi) := by
    rw [marked_native_mass_eq, marked_native_mass_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ξ _
    let i : CharacterSlots N := ⟨f, ξ⟩
    let W := 4 * Real.pi * ((band N f.1).totient : ℝ)
    let V := markedRow J wReduced reducedIndex (fun n => channelR i one n t)
    change ‖markedRow J wSource sourceIndex (fun n => channelR i one n t)‖ ^ 2 / W ≤
      (A.divisors.card : ℝ) ^ 2 * (‖V‖ ^ 2 / W)
    rw [hrow, norm_mul, mul_pow]
    have he := pow_le_pow_left₀ (norm_nonneg _) (hE i) 2
    have hW : 0 ≤ W := by dsimp [W]; positivity
    calc
      _ ≤ (A.divisors.card : ℝ) ^ 2 * ‖V‖ ^ 2 / W :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right he (sq_nonneg _)) hW
      _ = _ := by ring
  simp only [← Finset.sum_div] at h
  rw [← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 4 * Real.pi)).mp h

end
end ImbalancedChen.Part3.OriginalContinuousCuspGram20261110
