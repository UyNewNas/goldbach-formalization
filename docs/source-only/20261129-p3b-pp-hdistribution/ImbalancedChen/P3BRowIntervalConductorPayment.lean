import ImbalancedChen.P3BRowIntervalPrimitiveLS
import MathlibNt.AnalyticNumberTheory.LargeSieve.DirectConductorWeight
import MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVCharacterOrthogonality

/-! Exact change of level for row intervals. The extra cofactor r of the
physical modulus d*r is imposed on BOTH original coefficient rows. This
keeps the primitive coprime mean correct and avoids a false imprimitive
replacement. The logarithmic multiplicity is paid with the existing
inverse totient sum. -/
namespace ImbalancedChen.P3BRowPrefixPrimitiveLS
noncomputable section
open Classical Finset AnalyticNumberTheory.LargeSieve
open scoped BigOperators

def coprimeMask (r : ℕ) (a : ℤ→ℂ) (m : ℤ) : ℂ :=
  if IsCoprime m (r:ℤ) then a m else 0

def levelIntervalRow (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na : ℕ) (Y Z : ℤ→ℕ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ m ∈ Icc (Ma+1) (Ma+Na), a m*χ (m:ZMod q) *
    ∑ n ∈ Ioc (Y m) (Z m), b (Mb+n)*χ ((Mb+n:ℤ):ZMod q)

private theorem induced_value {q : ℕ} (_hq : 0<q) (χ : DirichletCharacter ℂ q)
    (n : ℤ) :
    χ (n:ZMod q) =
      if IsCoprime n ((q/χ.conductor:ℕ):ℤ) then
        (conductorPrimitiveCharacter χ).1 (n:ZMod χ.conductor) else 0 := by
  have hd := χ.conductor_dvd_level
  have hqeq : χ.conductor*(q/χ.conductor)=q := Nat.mul_div_cancel' hd
  have hcop : IsCoprime n (q:ℤ) ↔
      IsCoprime n (χ.conductor:ℤ) ∧ IsCoprime n ((q/χ.conductor:ℕ):ℤ) := by
    conv_lhs => rw [←hqeq,Int.natCast_mul]
    exact IsCoprime.mul_right_iff
  by_cases hr : IsCoprime n ((q/χ.conductor:ℕ):ℤ)
  · rw [if_pos hr]
    by_cases hc : IsCoprime n (χ.conductor:ℤ)
    · have he := changeLevel_conductorPrimitiveCharacter χ
      calc
        _ = (DirichletCharacter.changeLevel hd (conductorPrimitiveCharacter χ).1) (n:ZMod q) :=
          congrArg (fun c : DirichletCharacter ℂ q=>c (n:ZMod q)) he.symm
        _ = _ := DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hd (hcop.mpr ⟨hc,hr⟩)
    · rw [(χ.apply_eq_zero_iff n).mpr (fun h=>(hc (hcop.mp h).1)),
        ((conductorPrimitiveCharacter χ).1.apply_eq_zero_iff n).mpr hc]
  · rw [if_neg hr]
    exact (χ.apply_eq_zero_iff n).mpr (fun h=>hr (hcop.mp h).2)

/-- A literal full-modulus character is its primitive conductor
character with the remaining cofactor removed in both rows. -/
theorem levelIntervalRow_eq_masked {q : ℕ} (hq : 0<q)
    (χ : DirichletCharacter ℂ q) (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na : ℕ)
    (Y Z : ℤ→ℕ) :
    levelIntervalRow a b Ma Mb Na Y Z χ =
      intervalRow (coprimeMask (q/χ.conductor) a) (coprimeMask (q/χ.conductor) b)
        Ma Mb Na Y Z (conductorPrimitiveCharacter χ) := by
  unfold levelIntervalRow intervalRow
  apply sum_congr rfl
  intro m hm
  rw [induced_value hq χ m]
  have heq : (a m*(if IsCoprime m ((q/χ.conductor:ℕ):ℤ) then
        (conductorPrimitiveCharacter χ).1 (m:ZMod χ.conductor) else 0)) =
      coprimeMask (q/χ.conductor) a m*(conductorPrimitiveCharacter χ).1 (m:ZMod χ.conductor) := by
    unfold coprimeMask
    split_ifs <;> simp
  rw [heq]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [induced_value hq χ (Mb+n)]
  unfold coprimeMask
  split_ifs <;> simp

private def primitiveLane (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na : ℕ) (Y Z : ℤ→ℕ)
    (r d : ℕ) : ℝ :=
  ∑ χ : PrimitiveCharacter d, ‖intervalRow (coprimeMask r a) (coprimeMask r b) Ma Mb Na Y Z χ‖

private theorem lane_nonneg (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na : ℕ) (Y Z : ℤ→ℕ)
    (r d : ℕ) : 0 ≤ primitiveLane a b Ma Mb Na Y Z r d :=
  sum_nonneg fun _ _=>norm_nonneg _

def levelShellMean (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na : ℕ)
    (Y Z : ℤ→ℕ) (Q D : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (q.totient:ℝ)⁻¹ *
    ∑ χ ∈ (nonprincipalCharacters q).filter (fun χ => D ≤ χ.conductor ∧ χ.conductor ≤ 2*D),
      ‖levelIntervalRow a b Ma Mb Na Y Z χ‖

/-- Exact finite conductor rearrangement, including the condition d*r<=Q. -/
private theorem levelShellMean_eq (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na : ℕ)
    (Y Z : ℤ→ℕ) (Q D : ℕ) (hD : 2 ≤ D) :
    levelShellMean a b Ma Mb Na Y Z Q D =
      ∑ d ∈ Icc D (2*D), ∑ r ∈ Icc 1 (Q/d),
        ((d*r).totient:ℝ)⁻¹*primitiveLane a b Ma Mb Na Y Z r d := by
  let F (q d : ℕ) := primitiveLane a b Ma Mb Na Y Z (q/d) d
  have hrow (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ χ ∈ (nonprincipalCharacters q).filter (fun χ=>D ≤ χ.conductor ∧ χ.conductor ≤ 2*D),
        ‖levelIntervalRow a b Ma Mb Na Y Z χ‖) =
        ∑ d ∈ (Icc D (2*D)).filter (fun d=>d∣q),F q d := by
    have hq0 : 0<q := (mem_Icc.mp hq).1
    rw [sum_filter]
    have he := sum_nonprincipal_by_conductor hq0
      (fun d ψ=> if D ≤ d ∧ d ≤ 2*D then
        ‖intervalRow (coprimeMask (q/d) a) (coprimeMask (q/d) b) Ma Mb Na Y Z ψ‖ else 0)
    calc
      _ = ∑ χ ∈ nonprincipalCharacters q,
          if D ≤ χ.conductor ∧ χ.conductor ≤ 2*D then
            ‖intervalRow (coprimeMask (q/χ.conductor) a) (coprimeMask (q/χ.conductor) b)
                Ma Mb Na Y Z (conductorPrimitiveCharacter χ)‖ else 0 := by
        apply sum_congr rfl
        intro χ hχ
        rw [levelIntervalRow_eq_masked hq0 χ]
      _ = _ := by
        rw [he]
        have hs : (Icc D (2*D)).filter (fun d=>d∣q) =
            (nonprincipalConductors q).filter (fun d=>D ≤ d ∧ d ≤ 2*D) := by
          ext d
          simp only [mem_filter,mem_Icc,nonprincipalConductors,Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd1,hd2⟩,hdq⟩
            exact ⟨⟨⟨hdq,hq0.ne'⟩,hD.trans hd1⟩,hd1,hd2⟩
          · rintro ⟨⟨⟨hdq,_⟩,_⟩,hd1,hd2⟩
            exact ⟨⟨hd1,hd2⟩,hdq⟩
        rw [hs,sum_filter]
        apply sum_congr rfl
        intro d hd
        unfold F primitiveLane
        split_ifs <;> simp
  unfold levelShellMean
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ d ∈ Icc D (2*D),
        if d∣q then (q.totient:ℝ)⁻¹*F q d else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [hrow q hq,mul_sum,sum_filter]
    _ = ∑ d ∈ Icc D (2*D), ∑ q ∈ Icc 1 Q,
        if d∣q then (q.totient:ℝ)⁻¹*F q d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hd0 : 0<d := by have := (mem_Icc.mp hd).1; omega
      rw [←sum_filter]
      symm
      refine sum_bij (fun r _=>d*r) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 hr1,
          (Nat.mul_le_mul_left d hr2).trans (Nat.mul_div_le Q d)⟩,dvd_mul_right d r⟩
      · intro r1 hr1 r2 hr2 heq
        exact Nat.eq_of_mul_eq_mul_left hd0 heq
      · intro q hq
        obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
        refine ⟨q/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hq).1 hdiv) hd0,
          Nat.div_le_div_right (mem_Icc.mp hq).2⟩,Nat.mul_div_cancel' hdiv⟩
      · intro r hr
        dsimp only [F]
        rw [Nat.mul_div_cancel_left r hd0]

private theorem invTotient_mul_le {d r : ℕ} (hd : 0<d) (hr : 0<r) :
    ((d*r).totient:ℝ)⁻¹ ≤ (d.totient:ℝ)⁻¹*(r.totient:ℝ)⁻¹ := by
  rw [←mul_inv]
  apply (inv_le_inv₀ (by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hd hr))
    (by have h1 := Nat.totient_pos.mpr hd; have h2 := Nat.totient_pos.mpr hr; positivity)).mpr
  exact_mod_cast Nat.totient_super_multiplicative d r

private theorem mask_norm_le (r : ℕ) (a : ℤ→ℂ) (n : ℤ) :
    ‖coprimeMask r a n‖ ≤ ‖a n‖ := by
  unfold coprimeMask
  split_ifs <;> simp

/-- A physical modulus pool has the same high-conductor shell bound as the
primitive interval, multiplied only by the inverse-totient harmonic square.
The coefficients are allowed to depend on r solely through the exact mask. -/
theorem levelShellMean_le (a b : ℤ→ℂ) (Ma Mb : ℤ) (Na Nb Q D : ℕ)
    (hD : 2 ≤ D) (Y Z : ℤ→ℕ)
    (hYZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Y m ≤ Z m)
    (hZ : ∀ m ∈ Icc (Ma+1) (Ma+Na), Z m ≤ Nb)
    (ha : ∀ n ∈ Icc (Ma+1) (Ma+Na), ‖a n‖ ≤ 1)
    (hb : ∀ n ∈ Icc (Mb+1) (Mb+Nb), ‖b n‖ ≤ 1) :
    levelShellMean a b Ma Mb Na Y Z Q D ≤ conductorHarmonicFactor Q^2 *
        ((2*((Nat.log2 Nb+1:ℕ):ℝ)/(D:ℝ)) *
          (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*(Na:ℝ)) *
           Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*(Nb:ℝ)))) := by
  let F := primitiveLane a b Ma Mb Na Y Z
  let E := (2*((Nat.log2 Nb+1:ℕ):ℝ)/(D:ℝ)) *
          (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*(Na:ℝ)) *
           Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*(Nb:ℝ)))
  have hD0 : 0<D := by omega
  have hE : 0 ≤ E := by dsimp [E]; positivity
  rw [levelShellMean_eq a b Ma Mb Na Y Z Q D hD]
  change (∑ d ∈ Icc D (2*D), ∑ r ∈ Icc 1 (Q/d), ((d*r).totient:ℝ)⁻¹*F r d) ≤ _
  calc
    _ ≤ ∑ d ∈ Icc D (2*D), ∑ r ∈ Icc 1 (Q/d),
        (r.totient:ℝ)⁻¹*((d.totient:ℝ)⁻¹*F r d) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro r hr
      have h := invTotient_mul_le (hD0.trans_le (mem_Icc.mp hd).1) (mem_Icc.mp hr).1
      calc
        _ ≤ ((d.totient:ℝ)⁻¹*(r.totient:ℝ)⁻¹)*F r d :=
          mul_le_mul_of_nonneg_right h (lane_nonneg _ _ _ _ _ _ _ _ _)
        _ = _ := by ring
    _ ≤ ∑ d ∈ Icc D (2*D), ∑ r ∈ Icc 1 Q,
        (r.totient:ℝ)⁻¹*((d.totient:ℝ)⁻¹*F r d) := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self Q d))
      intro r hr _
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (lane_nonneg _ _ _ _ _ _ _ _ _))
    _ = ∑ r ∈ Icc 1 Q, (r.totient:ℝ)⁻¹*
        ∑ d ∈ Icc D (2*D),(d.totient:ℝ)⁻¹*F r d := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ r ∈ Icc 1 Q,(r.totient:ℝ)⁻¹*E := by
      apply sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact intervalMean_invTotient_shell_le (coprimeMask r a) (coprimeMask r b)
        Ma Mb Na Nb D hD0 Y Z hYZ hZ
        (fun n hn=>(mask_norm_le _ _ _).trans (ha n hn))
        (fun n hn=>(mask_norm_le _ _ _).trans (hb n hn)) _ (by rfl)
    _ = (∑ r ∈ Icc 1 Q,(r.totient:ℝ)⁻¹)*E := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_inv_totient_le_harmonic_sq Q) hE

end
end ImbalancedChen.P3BRowPrefixPrimitiveLS
