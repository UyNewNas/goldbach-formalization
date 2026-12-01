import ImbalancedChen.P3BM001DyadicOwnership
import ImbalancedChen.Part3E1MediumCaps
import Batteries.Tactic.OpenPrivate

/-!
# The original smooth-tail modulus and product sums

The original signed three-factor coefficients are collapsed at their
physical product, with the same residue gate and smooth-part condition.
The convolution in each discrepancy is grouped on the original product
window before applying a primitive progression estimate.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

open private actualPairWeight from ImbalancedChen.P3BM001DyadicOwnership

private abbrev smoothTailTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => smoothTailTau

private theorem smoothTail_factor_pos {Q : ℝ} (hQ : 1 ≤ Q) {q : ℕ} (hq : q ∈ factorCarrier Q) :
    0 < q := by
  exact_mod_cast (zero_lt_one.trans_le (hQ.trans (e1FactorCarrier_bounds (zero_le_one.trans hQ) hq).1))

/-- Divisibility transports the exact smooth part, including repeated prime powers. -/
theorem smoothPart_dvd_of_dvd (z : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    smoothPart z m ∣ smoothPart z n := by
  have hd := (smoothPart_dvd z hm).trans h
  rw [← smoothPart_mul_roughPart z hn] at hd
  exact (isSmooth_coprime_isRough (smoothPart_isSmooth z m)
    (roughPart_isRough z n)).dvd_of_dvd_mul_right hd

/-- One physical modulus carrier for the absolute tail. The signed
residue is primitive on every nonzero original coefficient. -/
def smoothTailModulusCarrier (a : MediumAtom) (z y : ℝ) : Finset ℕ :=
  (Ioc 0 (Nat.floor (8*a.Q1*a.Q2*a.Q3))).filter (fun ell =>
    y < (smoothPart z ell : ℝ) ∧ ell.Coprime a.residue.natAbs)

/-- Group the original signed smooth tail by its physical modulus. Its
two free factor labels inject into the two divisor carriers. -/
theorem smoothTailSignedError_norm_le_modulus_sum
    (a : MediumAtom) (z y : ℝ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    ‖smoothTailSignedError a z y‖ ≤
      ∑ ell ∈ smoothTailModulusCarrier a z y, τ ell^2 * ‖a.discrepancy ell‖ := by
  let Q := factorCarrier a.Q1
  let P := (factorCarrier a.Q2 ×ˢ factorCarrier a.Q3).filter
    (fun p => ¬((smoothPart z p.1 : ℝ) ≤ y ∧ (smoothPart z p.2 : ℝ) ≤ y))
  let T := Q ×ˢ P
  let g (t : ℕ × (ℕ × ℕ)) := t.1*t.2.1*t.2.2
  let S := T.filter (fun t => (g t).Coprime a.residue.natAbs)
  have hQ₁ := hAdm.2.2.1
  have hQ₂ := hAdm.2.2.2.1
  have hQ₃ := hAdm.2.2.2.2.1
  have ⟨hγ₁,hγ₂,hγ₃⟩ :
      (∀ q ∈ factorCarrier a.Q1, ‖a.gamma1 q‖ ≤ 1 ∧
        (a.gamma1 q ≠ 0 → q.Coprime a.residue.natAbs)) ∧
      (∀ q ∈ factorCarrier a.Q2, ‖a.gamma2 q‖ ≤ 1 ∧
        (a.gamma2 q ≠ 0 → q.Coprime a.residue.natAbs)) ∧
      (∀ q ∈ factorCarrier a.Q3, ‖a.gamma3 q‖ ≤ 1 ∧
        (a.gamma3 q ≠ 0 → q.Coprime a.residue.natAbs)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3⟩ := hAdm
    exact ⟨h1,h2,h3⟩
  have hmap : ∀ t ∈ S, g t ∈ smoothTailModulusCarrier a z y := by
    intro t ht
    obtain ⟨htT, hprim⟩ := mem_filter.mp ht
    obtain ⟨hq, hp⟩ := mem_product.mp htT
    obtain ⟨hpT, htail⟩ := mem_filter.mp hp
    obtain ⟨hq₂,hq₃⟩ := mem_product.mp hpT
    have hq₁0 := smoothTail_factor_pos hQ₁ hq
    have hq₂0 := smoothTail_factor_pos hQ₂ hq₂
    have hq₃0 := smoothTail_factor_pos hQ₃ hq₃
    have hg0 : 0 < g t := Nat.mul_pos (Nat.mul_pos hq₁0 hq₂0) hq₃0
    have hcap : (g t : ℝ) ≤ 8*a.Q1*a.Q2*a.Q3 := by
      simp only [g, Nat.cast_mul]
      calc
        _ ≤ (2*a.Q1)*(2*a.Q2)*(2*a.Q3) := mul_le_mul
          (mul_le_mul (e1FactorCarrier_bounds (zero_le_one.trans hQ₁) hq).2
            (e1FactorCarrier_bounds (zero_le_one.trans hQ₂) hq₂).2 (by positivity) (by positivity))
          (e1FactorCarrier_bounds (zero_le_one.trans hQ₃) hq₃).2 (by positivity) (by positivity)
        _ = _ := by ring
    have h2 : t.2.1 ∣ g t := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    have h3 : t.2.2 ∣ g t := dvd_mul_left _ _
    have hs2 : (smoothPart z t.2.1 : ℝ) ≤ smoothPart z (g t) := by
      exact_mod_cast Nat.le_of_dvd (smoothPart_pos z _) (smoothPart_dvd_of_dvd z hq₂0 hg0 h2)
    have hs3 : (smoothPart z t.2.2 : ℝ) ≤ smoothPart z (g t) := by
      exact_mod_cast Nat.le_of_dvd (smoothPart_pos z _) (smoothPart_dvd_of_dvd z hq₃0 hg0 h3)
    have hlarge : y < (smoothPart z (g t) : ℝ) :=
      lt_of_not_ge (fun h => htail ⟨hs2.trans h, hs3.trans h⟩)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hg0,Nat.le_floor hcap⟩, hlarge, hprim⟩
  have hfibre (ell : ℕ) (hell : 0 < ell) :
      ((S.filter (fun t => g t = ell)).card : ℝ) ≤ τ ell^2 := by
    let J := ell.divisors ×ˢ ell.divisors
    have hJ : (S.filter (fun t => g t = ell)).card ≤ J.card := by
      apply card_le_card_of_injOn (fun t : ℕ × (ℕ × ℕ) => (t.1,t.2.1))
      · intro t ht
        have he := (mem_filter.mp ht).2
        have h1 : t.1 ∣ g t := (dvd_mul_right _ _).trans (dvd_mul_right _ _)
        have h2 : t.2.1 ∣ g t := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨he ▸ h1,hell.ne'⟩,
          Nat.mem_divisors.mpr ⟨he ▸ h2,hell.ne'⟩⟩
      · intro t ht u hu he
        obtain ⟨q,r,s⟩ := t
        obtain ⟨q',r',s'⟩ := u
        have hq : q=q' := congrArg Prod.fst he
        have hr : r=r' := congrArg Prod.snd he
        subst q'
        subst r'
        have ht' := (mem_filter.mp ht).2
        have hu' := (mem_filter.mp hu).2
        have hqr : 0 < q*r := by
          apply Nat.pos_of_ne_zero
          intro h
          exact hell.ne' (by simpa only [g,h,zero_mul] using ht'.symm)
        have hs : s=s' := Nat.eq_of_mul_eq_mul_left hqr (ht'.trans hu'.symm)
        subst s'
        rfl
    calc
      _ ≤ (J.card : ℝ) := by exact_mod_cast hJ
      _ = _ := by simp only [J, card_product, Nat.cast_mul, pow_two]
  have hraw : smoothTailSignedError a z y =
      ∑ t ∈ T, a.gamma1 t.1 * (a.gamma2 t.2.1 * a.gamma3 t.2.2 * a.discrepancy (g t)) := by
    unfold smoothTailSignedError
    simp only [T,Q,P,g,actualPairWeight,sum_product,mul_sum]
  have hrow (t : ℕ × (ℕ × ℕ)) (ht : t ∈ T) :
      ‖a.gamma1 t.1 * (a.gamma2 t.2.1 * a.gamma3 t.2.2 * a.discrepancy (g t))‖ ≤
        if (g t).Coprime a.residue.natAbs then ‖a.discrepancy (g t)‖ else 0 := by
    obtain ⟨hq,hp⟩ := mem_product.mp ht
    obtain ⟨h2,h3⟩ := mem_product.mp (mem_filter.mp hp).1
    by_cases hprim : (g t).Coprime a.residue.natAbs
    · rw [if_pos hprim]
      simp only [norm_mul]
      have h23 : ‖a.gamma2 t.2.1‖ * ‖a.gamma3 t.2.2‖ ≤ 1 := by
        simpa only [one_mul] using mul_le_mul (hγ₂ _ h2).1 (hγ₃ _ h3).1
          (norm_nonneg _) zero_le_one
      exact (mul_le_mul (hγ₁ _ hq).1 (mul_le_mul_of_nonneg_right h23 (norm_nonneg _))
        (by positivity) zero_le_one).trans_eq (by ring)
    · rw [if_neg hprim]
      by_cases h1z : a.gamma1 t.1=0
      · simp only [h1z,zero_mul,norm_zero,le_refl]
      by_cases h2z : a.gamma2 t.2.1=0
      · simp only [h2z,zero_mul,mul_zero,norm_zero,le_refl]
      by_cases h3z : a.gamma3 t.2.2=0
      · simp only [h3z,mul_zero,zero_mul,norm_zero,le_refl]
      have h12 := ((hγ₁ _ hq).2 h1z).mul_left ((hγ₂ _ h2).2 h2z)
      exact (hprim (h12.mul_left ((hγ₃ _ h3).2 h3z))).elim
  rw [hraw]
  calc
    _ ≤ ∑ t ∈ T, ‖a.gamma1 t.1 * (a.gamma2 t.2.1 * a.gamma3 t.2.2 * a.discrepancy (g t))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ t ∈ T, if (g t).Coprime a.residue.natAbs then ‖a.discrepancy (g t)‖ else 0 :=
      sum_le_sum hrow
    _ = ∑ t ∈ S, ‖a.discrepancy (g t)‖ := (sum_filter _ _).symm
    _ = ∑ ell ∈ smoothTailModulusCarrier a z y,
        ∑ t ∈ S.filter (fun t => g t=ell), ‖a.discrepancy (g t)‖ :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ _ := by
      refine sum_le_sum fun ell hℓ => ?_
      have hconst :
          (∑ t ∈ S.filter (fun t => g t=ell), ‖a.discrepancy (g t)‖) =
          ((S.filter (fun t => g t=ell)).card : ℝ) * ‖a.discrepancy ell‖ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
      rw [hconst]
      exact mul_le_mul_of_nonneg_right (hfibre ell (mem_Ioc.mp (mem_filter.mp hℓ).1).1)
        (norm_nonneg _)

/-- The positive product window of the original two coefficient carriers. -/
def smoothTailProductWindow (a : MediumAtom) : Finset ℕ :=
  Ioc 0 (Nat.floor (4*a.scale))

private theorem smoothTail_product_mem (a : MediumAtom) {n m : ℕ}
    (hU : 1 ≤ a.U) (hV : 1 ≤ a.V)
    (hn : n ∈ a.alphaCarrier) (hm : m ∈ a.betaCarrier) :
    n*m ∈ smoothTailProductWindow a := by
  have hn' : n ∈ factorCarrier a.U := (mem_filter.mp hn).1
  have hm' : m ∈ factorCarrier a.V := hm
  have hn0 := smoothTail_factor_pos hU hn'
  have hm0 := smoothTail_factor_pos hV hm'
  refine mem_Ioc.mpr ⟨Nat.mul_pos hn0 hm0, Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*a.U)*(2*a.V) := mul_le_mul
      (e1FactorCarrier_bounds (zero_le_one.trans hU) hn').2
      (e1FactorCarrier_bounds (zero_le_one.trans hV) hm').2 (by positivity) (by positivity)
    _ = _ := by unfold MediumAtom.scale; ring

private theorem smoothTail_prodCoeff_le (a : MediumAtom)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a)
    (f : ℕ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (∑ n ∈ a.alphaCarrier, ∑ m ∈ a.betaCarrier, ‖a.alpha n‖ * ‖a.beta m‖ * f (n*m)) ≤
      ∑ v ∈ smoothTailProductWindow a, τ v^(B+1) * f v := by
  let T := a.alphaCarrier ×ˢ a.betaCarrier
  let g (t : ℕ×ℕ) := t.1*t.2
  have hU := hAdm.1
  have hV := hAdm.2.1
  have ⟨ha,hb⟩ : (∀ n ∈ a.alphaCarrier, ‖a.alpha n‖ ≤ 1) ∧
      (∀ m ∈ a.betaCarrier, ‖a.beta m‖ ≤ τ m^B) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ha,_,hb,_⟩ := hAdm
    exact ⟨ha,hb⟩
  have hmap : ∀ t ∈ T, g t ∈ smoothTailProductWindow a := fun t ht =>
    smoothTail_product_mem a hU hV (mem_product.mp ht).1 (mem_product.mp ht).2
  calc
    _ = ∑ t ∈ T, ‖a.alpha t.1‖ * ‖a.beta t.2‖ * f (g t) := by
      simp only [T,g,sum_product]
    _ = ∑ v ∈ smoothTailProductWindow a, ∑ t ∈ T.filter (fun t => g t=v),
          ‖a.alpha t.1‖ * ‖a.beta t.2‖ * f (g t) := (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ _ := by
      refine sum_le_sum fun v hv => ?_
      have hv0 : 0 < v := (mem_Ioc.mp hv).1
      have hsub : T.filter (fun t => g t=v) ⊆ v.divisorsAntidiagonal := fun t ht =>
        Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp ht).2,hv0.ne'⟩
      have hc : (v.divisorsAntidiagonal.card : ℝ) = τ v := by
        rw [← Nat.map_div_right_divisors]
        simp only [card_map]
      calc
        _ ≤ ∑ t ∈ T.filter (fun t => g t=v), τ v^B * f v := by
          refine sum_le_sum fun t ht => ?_
          obtain ⟨hmem, hmul⟩ := mem_filter.mp ht
          have hm : t.2 ∣ v := hmul ▸ (dvd_mul_left t.2 t.1)
          have hτ : τ t.2 ≤ τ v := by
            exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hv0.ne' hm)
          have hw : ‖a.alpha t.1‖ * ‖a.beta t.2‖ ≤ τ v^B :=
            (mul_le_mul (ha _ (mem_product.mp hmem).1) (hb _ (mem_product.mp hmem).2)
              (norm_nonneg _) zero_le_one).trans (by
                rw [one_mul]
                exact pow_le_pow_left₀ (Nat.cast_nonneg _) hτ B)
          rw [hmul]
          exact mul_le_mul_of_nonneg_right hw (hf v)
        _ = ((T.filter (fun t => g t=v)).card : ℝ) * (τ v^B * f v) := by simp
        _ ≤ (v.divisorsAntidiagonal.card : ℝ) * (τ v^B * f v) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub)
            (mul_nonneg (by positivity) (hf v))
        _ = _ := by rw [hc,pow_succ]; ring

/-- The original complex discrepancy is bounded by the positive
primitive-progression and mean product moments at the same modulus. -/
theorem actualDiscrepancy_norm_le_smoothTailProductMoments (a : MediumAtom) (ell : ℕ)
    {B : ℕ} {sigma kappa c0 : ℝ} (hAdm : MediumAdmissible B sigma kappa c0 a) :
    ‖a.discrepancy ell‖ ≤
      (∑ v ∈ (smoothTailProductWindow a).filter (fun v : ℕ => Int.ModEq (ell:ℤ) (v:ℤ) a.residue),
        τ v^(B+1)) +
      (1 / (ell.totient : ℝ)) * ∑ v ∈ smoothTailProductWindow a, τ v^(B+1) := by
  let I (v : ℕ) : ℝ := if Int.ModEq (ell:ℤ) (v:ℤ) a.residue then 1 else 0
  let f (v : ℕ) := I v + 1/(ell.totient:ℝ)
  have hf (v : ℕ) : 0 ≤ f v := by
    unfold f I
    split_ifs <;> positivity
  unfold MediumAtom.discrepancy
  calc
    _ ≤ ∑ n ∈ a.alphaCarrier, ∑ m ∈ a.betaCarrier, ‖a.alpha n‖ * ‖a.beta m‖ * f (n*m) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      simp only [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · dsimp only [f,I]
        by_cases h : Int.ModEq (ell:ℤ) ((n*m:ℕ):ℤ) a.residue
        · have hh : (((n*m:ℕ):ℤ) % (ell:ℤ) = a.residue % (ell:ℤ)) := h
          simp only [if_pos h, if_pos hh, norm_one, le_refl]
        · have hh : ¬(((n*m:ℕ):ℤ) % (ell:ℤ) = a.residue % (ell:ℤ)) := h
          simp only [if_neg h, if_neg hh,norm_zero,le_refl]
      · rw [norm_div, Complex.norm_natCast]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        split_ifs <;> simp
    _ ≤ ∑ v ∈ smoothTailProductWindow a, τ v^(B+1) * f v :=
      smoothTail_prodCoeff_le a hAdm f hf
    _ = _ := by
      simp only [f,mul_add,sum_add_distrib]
      congr 1
      · rw [sum_filter]
        refine sum_congr rfl fun v _ => ?_
        by_cases h : Int.ModEq (ell:ℤ) (v:ℤ) a.residue <;>
          simp only [I,h,if_true,if_false,mul_one,mul_zero]
      · rw [mul_sum]
        exact sum_congr rfl fun v _ => mul_comm _ _

end
end ImbalancedChen.Part3.M001
