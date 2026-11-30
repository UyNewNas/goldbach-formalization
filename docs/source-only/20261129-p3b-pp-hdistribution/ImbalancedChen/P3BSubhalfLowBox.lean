import ImbalancedChen.P3BSubhalfPrimeIntervalBV

/-! Low conductors on the literal sharp source. Retain the exact
cofactor mask, and pay its deleted primes by the actual prime divisors
of the cofactor. This works even without the sieve roughness gate. -/
namespace ImbalancedChen.P3BSubhalfLowBox
noncomputable section
open Classical Finset AnalyticNumberTheory.LargeSieve
open scoped BigOperators
open P3BSubhalfPrimeIntervalBV P3BSubhalfHighGlobal
open P3BActualPairRowInterval P3BRowPrefixPrimitiveLS

def maskedInterval (l u r d : ℕ) (χ : PrimitiveCharacter d) : ℂ :=
  ∑ p ∈ ((Ioc l u).filter Nat.Prime).filter (fun p=>p.Coprime r),χ.1 (p:ZMod d)

theorem maskedInterval_norm_le (l u r d : ℕ) (hr : 0<r) (χ : PrimitiveCharacter d) :
    ‖maskedInterval l u r d χ‖ ≤ ‖primeIntervalChar l u d χ‖+(r.log2:ℝ) := by
  let P := (Ioc l u).filter Nat.Prime
  let S := P.filter (fun p=>¬p.Coprime r)
  have hpart := sum_filter_add_sum_filter_not P (fun p=>p.Coprime r) (fun p=>χ.1 (p:ZMod d))
  have heq : maskedInterval l u r d χ=primeIntervalChar l u d χ-∑ p ∈ S,χ.1 (p:ZMod d) := by
    exact eq_sub_of_add_eq hpart
  have hsub : S ⊆ r.primeFactors := by
    intro p hp
    obtain ⟨hp',hn⟩ := mem_filter.mp hp
    have hprime := (mem_filter.mp hp').2
    exact Nat.mem_primeFactors.mpr ⟨hprime,by
      by_contra h
      exact hn (hprime.coprime_iff_not_dvd.mpr h),hr.ne'⟩
  have hbad : ‖∑ p ∈ S,χ.1 (p:ZMod d)‖ ≤ (r.log2:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ S,(1:ℝ) := sum_le_sum fun p _=>χ.1.norm_le_one _
      _ = (S.card:ℝ) := by simp
      _ ≤ _ := by exact_mod_cast (card_le_card hsub).trans (card_primeFactors_le_log2 hr)
  rw [heq]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hbad)

private theorem maskedPrimeRow_norm_le (r : ℕ) (m : ℤ) :
    ‖coprimeMask r primeRow m‖ ≤ 1 := by
  unfold coprimeMask
  split_ifs
  · exact primeRow_norm_le _
  · simp

private theorem masked_offsets_eq (l u Mb r d : ℕ) (χ : PrimitiveCharacter d) :
    (∑ n ∈ Ioc l u,coprimeMask r primeRow ((Mb:ℤ)+n)*χ.1 (((Mb:ℤ)+n):ZMod d)) =
      maskedInterval (Mb+l) (Mb+u) r d χ := by
  have heq : (∑ n ∈ Ioc l u,
      (if (Mb+n).Prime ∧ (Mb+n).Coprime r then χ.1 ((Mb+n:ℕ):ZMod d) else 0)) =
      ∑ p ∈ Ioc (Mb+l) (Mb+u),
        (if p.Prime ∧ p.Coprime r then χ.1 (p:ZMod d) else 0) := by
    refine sum_bij (fun n _=>Mb+n) ?_ ?_ ?_ ?_
    · intro n hn
      have h := mem_Ioc.mp hn
      exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro x hx y hy h
      omega
    · intro p hp
      have h := mem_Ioc.mp hp
      exact ⟨p-Mb,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro n hn
      rfl
  unfold maskedInterval
  rw [filter_filter,sum_filter]
  rw [←heq]
  apply sum_congr rfl
  intro n hn
  unfold coprimeMask primeRow
  have hcop : IsCoprime ((Mb:ℤ)+n) (r:ℤ) ↔ (Mb+n).Coprime r := by
    rw [←Int.natCast_add]
    simp only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  rw [←Int.natCast_add]
  simp only [Int.toNat_natCast,Int.cast_natCast]
  have hcop' : IsCoprime ((Mb+n:ℕ):ℤ) (r:ℤ) ↔ (Mb+n).Coprime r := by
    simp only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  simp only [hcop']
  by_cases h1 : (Mb+n).Prime <;> by_cases h2 : (Mb+n).Coprime r <;> simp [h1,h2]

/-- Exact low-conductor estimate for one actual dyadic pair box.
Only the second prime interval is estimated; the first is counted
with its literal pointwise majorant. -/
theorem actual_box_low_character_le (b : ℝ) (hb : 0 ≤ b) (N : ℕ) (T : ℝ)
    (U V q : ℕ) (hq : 0<q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ∈ nonprincipalCharacters q) (E : ℝ) (hE : 0 ≤ E)
    (hAP : ∀ Y ≤ 2*V,∀ c<χ.conductor,c.Coprime χ.conductor →
      |part3PrimeAPError Y c χ.conductor| ≤ E) :
    ‖∑ p ∈ pairBox b N T U V U V,χ ((p.1*p.2:ℕ):ZMod q)‖ ≤ (U:ℝ)*(2*(χ.conductor:ℝ)*E+(q.log2:ℝ)) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hd0 : 0<χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hq
  have hd1 : 1<χ.conductor := by
    have hne := mem_nonprincipalCharacters_iff_conductor_ne_one.mp hχ
    omega
  let r := q/χ.conductor
  let ψ := conductorPrimitiveCharacter χ
  have hr : 0<r := Nat.div_pos (Nat.le_of_dvd hq χ.conductor_dvd_level) hd0
  have hrq : r ≤ q := Nat.div_le_self _ _
  have hlog : (r.log2:ℝ) ≤ q.log2 := by
    exact_mod_cast (show r.log2 ≤ q.log2 by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hrq)
  rw [pairBox_character_eq_interval b hb N T U V U V χ,
    levelIntervalRow_eq_masked hq χ]
  unfold intervalRow
  refine (norm_sum_le _ _).trans ?_
  let A := 2*(χ.conductor:ℝ)*E+(q.log2:ℝ)
  have hA : 0 ≤ A := by positivity
  calc
    _ ≤ ∑ m ∈ Icc ((U:ℤ)+1) ((U:ℤ)+U),A := by
      apply sum_le_sum
      intro m hm
      let l := lo b N T m.toNat V V
      let u := hi b N T m.toNat V V
      have hlu : l ≤ u := lo_le_hi b N T m.toNat V V
      have hu : u ≤ V := hi_le_length b N T m.toNat V V
      have hinner : ‖∑ n ∈ Ioc l u,coprimeMask r primeRow ((V:ℤ)+n)*
          ψ.1 (((V:ℤ)+n):ZMod χ.conductor)‖ ≤ A := by
        rw [masked_offsets_eq]
        have hmask := maskedInterval_norm_le (V+l) (V+u) r χ.conductor hr ψ
        have hint := primeIntervalChar_norm_le (V+l) (V+u) χ.conductor (2*V)
          (by omega) (by omega) hd1 ψ E hE hAP
        exact hmask.trans (add_le_add hint hlog)
      rw [norm_mul,norm_mul]
      have hcoef : ‖coprimeMask r primeRow m‖*‖ψ.1 (m:ZMod χ.conductor)‖ ≤ 1 :=
        mul_le_one₀ (maskedPrimeRow_norm_le r m) (norm_nonneg _) (ψ.1.norm_le_one _)
      apply (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans
      simpa only [r,ψ,l,u,Int.cast_add,Int.cast_natCast] using hinner
    _ = _ := by simp [Int.card_Icc,nsmul_eq_mul,A]; ring

/-- Count only the low conductor characters, not all φ(q) physical
characters. The exact conductor bijection pays at most R^2. -/
theorem low_char_card_le (q R : ℕ) (hq : 0<q) :
    ((nonprincipalCharacters q).filter (fun χ=>χ.conductor ≤ R)).card ≤ R^2 := by
  let S := (nonprincipalCharacters q).filter (fun χ=>χ.conductor ≤ R)
  have h := sum_nonprincipal_by_conductor hq (fun d (_ : PrimitiveCharacter d)=>
    if d ≤ R then (1:ℝ) else 0)
  have heq : (S.card:ℝ)=∑ d ∈ nonprincipalConductors q,
      if d ≤ R then (Fintype.card (PrimitiveCharacter d):ℝ) else 0 := by
    calc
      _ = ∑ χ ∈ nonprincipalCharacters q, if χ.conductor ≤ R then (1:ℝ) else 0 := by
        rw [←sum_filter]
        simp [S]
      _ = ∑ d ∈ nonprincipalConductors q, ∑ ψ : PrimitiveCharacter d,
          if d ≤ R then (1:ℝ) else 0 := h
      _ = _ := by
        apply sum_congr rfl
        intro d hd
        split_ifs <;> simp
  have hs : (S.card:ℝ) ≤ (R:ℝ)^2 := by
    rw [heq]
    calc
      _ = ∑ d ∈ (nonprincipalConductors q).filter (fun d=>d ≤ R),
          (Fintype.card (PrimitiveCharacter d):ℝ) := by rw [sum_filter]
      _ ≤ ∑ d ∈ Icc 1 R,(Fintype.card (PrimitiveCharacter d):ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          have hh := mem_filter.mp hd
          exact mem_Icc.mpr ⟨(by have := (mem_filter.mp hh.1).2; omega),hh.2⟩
        · intro _ _ _
          positivity
      _ ≤ ∑ d ∈ Icc 1 R,(R:ℝ) := by
        apply sum_le_sum
        intro d hd
        exact_mod_cast (primitiveCharacter_card_le_totient_basic d (mem_Icc.mp hd).1).trans
          ((Nat.totient_le d).trans (mem_Icc.mp hd).2)
      _ = _ := by simp [nsmul_eq_mul,pow_two]
  exact_mod_cast hs

end
end ImbalancedChen.P3BSubhalfLowBox
