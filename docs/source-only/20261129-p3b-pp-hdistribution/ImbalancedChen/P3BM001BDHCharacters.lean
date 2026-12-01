import ImbalancedChen.P3BM001FiniteZeroFrequency
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! The exact character dictionary of ana:filtered-BDH. The modulus
here is the manuscript's common ell, NOT the gcd of the full tail
moduli. The auxiliary sieve stays inside each character coefficient. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

def bdhAmplitude (S : Finset ℕ) (alpha : ℕ→ℂ) (r ell : ℕ)
    (chi : DirichletCharacter ℂ ell) : ℂ :=
  ∑ n∈S,if Nat.Coprime n r then alpha n*star (chi (n:ZMod ell)) else 0

private theorem bdh_orthogonal {ell : ℕ} (hell : 0<ell) (n m : ℕ) :
    (∑ chi : DirichletCharacter ℂ ell,
      star (chi (n:ZMod ell))*chi (m:ZMod ell)) =
      if Nat.Coprime n ell ∧ Nat.Coprime m ell ∧ Nat.ModEq ell n m
      then (ell.totient:ℂ) else 0 := by
  letI : NeZero ell := ⟨hell.ne'⟩
  let a : ZMod ell := n
  let b : ZMod ell := m
  have hexp : Monoid.exponent (ZMod ell)ˣ ≠ 0 := Monoid.exponent_ne_zero.mpr
    (Monoid.ExponentExists.of_finite (G := (ZMod ell)ˣ))
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod ell)ˣ) := by
    letI : NeZero (Monoid.exponent (ZMod ell)ˣ) := ⟨hexp⟩
    refine { prim := ?_, cyc := ?_ }
    · exact ⟨Complex.exp (2 * Real.pi * Complex.I /
        (Monoid.exponent (ZMod ell)ˣ : ℂ)),
        Complex.isPrimitiveRoot_exp (Monoid.exponent (ZMod ell)ˣ) hexp⟩
    · infer_instance
  have hstar (chi : DirichletCharacter ℂ ell) {v : ZMod ell} (hv : IsUnit v) :
      star (chi v)=chi v⁻¹ := by
    obtain ⟨u,rfl⟩ := hv
    rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
  suffices h : (∑ chi : DirichletCharacter ℂ ell,star (chi a)*chi b) =
      (if IsUnit a ∧ IsUnit b ∧ a=b then (ell.totient:ℂ) else 0) by
    simpa only [a,b,ZMod.isUnit_iff_coprime,ZMod.natCast_eq_natCast_iff] using h
  by_cases ha : IsUnit a
  · by_cases hb : IsUnit b
    · calc
        _ = ∑ chi : DirichletCharacter ℂ ell,chi a⁻¹*chi b := by
          apply sum_congr rfl
          intro chi _
          rw [hstar chi ha]
        _ = if a=b then (ell.totient:ℂ) else 0 :=
          DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b
        _ = _ := by simp only [ha,hb,true_and]
    · rw [if_neg (fun h=>hb h.2.1)]
      apply sum_eq_zero
      intro chi _
      rw [chi.map_nonunit hb,mul_zero]
  · rw [if_neg (fun h=>ha h.1)]
    apply sum_eq_zero
    intro chi _
    rw [chi.map_nonunit ha,star_zero,zero_mul]

theorem bdhAmplitude_principal (S : Finset ℕ) (alpha : ℕ→ℂ) (r ell : ℕ) :
    bdhAmplitude S alpha r ell 1=mass S alpha ell r := by
  unfold bdhAmplitude mass
  apply sum_congr rfl
  intro n _
  by_cases hr : n.Coprime r
  · by_cases he : n.Coprime ell
    · rw [if_pos hr,MulChar.one_apply ((ZMod.isUnit_iff_coprime n ell).mpr he),
        star_one,mul_one,if_pos (he.mul_right hr)]
    · have hn : ¬IsUnit (n:ZMod ell) := fun h=>he ((ZMod.isUnit_iff_coprime n ell).mp h)
      rw [if_pos hr,MulChar.map_nonunit _ hn,star_zero,mul_zero,
        if_neg (fun h=>he (Nat.coprime_mul_iff_right.mp h).1)]
  · rw [if_neg hr,if_neg (fun h=>hr (Nat.coprime_mul_iff_right.mp h).2)]

private theorem all_characters_energy_eq (S : Finset ℕ) (alpha : ℕ→ℂ)
    (r ell : ℕ) (hell : 0<ell) :
    (∑ chi : DirichletCharacter ℂ ell,
      bdhAmplitude S alpha r ell chi*star (bdhAmplitude S alpha r ell chi)) =
    (ell.totient:ℂ)*pairMass S alpha ell r r (fun _ _=>True) := by
  unfold bdhAmplitude pairMass
  simp only [star_sum,sum_mul_sum]
  conv_rhs => rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  conv_rhs => rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases hn : Nat.Coprime n r
  · by_cases hm : Nat.Coprime m r
    · simp only [if_pos hn,if_pos hm,star_mul',star_star]
      calc
        _ = alpha n*star (alpha m)*
            ∑ chi : DirichletCharacter ℂ ell,star (chi (n:ZMod ell))*chi (m:ZMod ell) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro chi _
          ring
        _ = _ := by
          rw [bdh_orthogonal hell]
          by_cases hc : Nat.Coprime n ell ∧ Nat.Coprime m ell ∧ Nat.ModEq ell n m
          · rw [if_pos hc,if_pos ⟨hc.2.2,hc.1.mul_right hn,hc.2.1.mul_right hm,trivial⟩]
            ring
          · rw [if_neg hc,if_neg (fun h=>hc ⟨(Nat.coprime_mul_iff_right.mp h.2.1).1,
                (Nat.coprime_mul_iff_right.mp h.2.2.1).1,h.1⟩),mul_zero,mul_zero]
    · simp only [if_neg hm,star_zero,mul_zero,sum_const_zero]
      rw [if_neg (fun h=>hm (Nat.coprime_mul_iff_right.mp h.2.2.1).2),mul_zero]
  · simp only [if_neg hn,zero_mul,sum_const_zero]
    rw [if_neg (fun h=>hn (Nat.coprime_mul_iff_right.mp h.2.1).2),mul_zero]

/-- Exact unweighted BDH variance: the principal character alone
is removed and the full auxiliary-coprimality sieve is retained. -/
theorem centeredEnergy_eq_characterSum (S : Finset ℕ) (alpha : ℕ→ℂ)
    (r ell : ℕ) (hell : 0<ell) :
    centeredEnergy S alpha ell r =
      (∑ chi∈(univ : Finset (DirichletCharacter ℂ ell)).erase 1,
        ‖bdhAmplitude S alpha r ell chi‖^2)/(ell.totient:ℝ) := by
  have he := sum_erase_add (univ : Finset (DirichletCharacter ℂ ell))
    (fun chi=>bdhAmplitude S alpha r ell chi*star (bdhAmplitude S alpha r ell chi))
    (mem_univ 1)
  rw [all_characters_energy_eq S alpha r ell hell,bdhAmplitude_principal] at he
  have hp := full_pairMass_eq_main_add_centered S alpha hell r r
  have hE : (∑ b∈unitClasses ell,centeredMass S alpha ell r b*
      star (centeredMass S alpha ell r b))=(centeredEnergy S alpha ell r:ℂ) := by
    unfold centeredEnergy
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro b _
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [hE] at hp
  have hphi : (ell.totient:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hell).ne'
  have hchar :
      (∑ chi∈(univ : Finset (DirichletCharacter ℂ ell)).erase 1,
        bdhAmplitude S alpha r ell chi*star (bdhAmplitude S alpha r ell chi)) =
      (ell.totient:ℂ)*(centeredEnergy S alpha ell r:ℂ) := by
    rw [hp] at he
    have hmul : (ell.totient:ℂ)*
      (mass S alpha ell r*star (mass S alpha ell r)/(ell.totient:ℂ)+
        (centeredEnergy S alpha ell r:ℂ)) =
      mass S alpha ell r*star (mass S alpha ell r)+(ell.totient:ℂ)*(centeredEnergy S alpha ell r:ℂ) := by
      field_simp
      <;> ring
    rw [hmul] at he
    exact add_right_cancel (he.trans (add_comm _ _))
  apply (eq_div_iff (show (ell.totient:ℝ)≠0 by exact_mod_cast (Nat.totient_pos.mpr hell).ne')).mpr
  apply Complex.ofReal_injective
  push_cast
  rw [mul_comm (centeredEnergy S alpha ell r:ℂ),←hchar]
  simp_rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

end
end ImbalancedChen.Part3.M001
