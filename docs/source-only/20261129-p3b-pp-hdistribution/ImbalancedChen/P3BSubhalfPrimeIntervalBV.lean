import ImbalancedChen.P3BSubhalfHighGlobal
import ImbalancedChen.Part3PrimeAPDistribution
import MathlibNt.AnalyticNumberTheory.LargeSieve.PrimitiveCharacterElementaryPeriodBound

/-! Low primitive conductors: derive interval character cancellation
from the pinned ordinary prime BV theorem at the second prime's scale.
The ordinary log-integral centre cancels in the nonprincipal transform;
the actual PP primitive mean is not changed. -/
namespace ImbalancedChen.P3BSubhalfPrimeIntervalBV
noncomputable section
open Classical Finset Filter AnalyticNumberTheory.LargeSieve
open scoped BigOperators Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open P3BSubhalfHighGlobal P3BActualPairRowInterval P3BRowPrefixPrimitiveLS

def primePrefixChar (Y d : ℕ) (χ : PrimitiveCharacter d) : ℂ :=
  ∑ p ∈ chenPrimePrefix Y,χ.1 (p:ZMod d)

/-- Exact residue grouping before subtracting the ordinary prime main
term. All residues, including nonunits, are allowed in the grouping. -/
theorem primePrefixChar_eq_AP (Y d : ℕ) (hd : 0<d) (χ : PrimitiveCharacter d) :
    primePrefixChar Y d χ =
      ∑ c ∈ range d,χ.1 (c:ZMod d)*(chenPrimeAPCount Y c d:ℂ) := by
  unfold primePrefixChar
  symm
  have h := sum_fiberwise_of_maps_to (s:=chenPrimePrefix Y) (t:=range d)
    (g:=fun p=>p%d) (fun p hp=>mem_range.mpr (Nat.mod_lt p hd))
    (fun p=>χ.1 (p:ZMod d))
  rw [←h]
  apply sum_congr rfl
  intro c hc
  have hs : (chenPrimePrefix Y).filter (fun p=>Nat.ModEq d p c) =
      (chenPrimePrefix Y).filter (fun p=>p%d=c) := by
    ext p
    simp only [mem_filter,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hc)]
  unfold chenPrimeAPCount
  rw [hs]
  push_cast
  calc
    _ = ∑ p ∈ (chenPrimePrefix Y).filter (fun p=>p%d=c),χ.1 (c:ZMod d) := by
      simp [nsmul_eq_mul,mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      have he : Nat.ModEq d p c := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt (mem_range.mp hc)]
        exact (mem_filter.mp hp).2
      rw [(ZMod.natCast_eq_natCast_iff p c d).mpr he]

/-- All actual prime prefixes at a given nonprincipal primitive
conductor are bounded by the supplied ordinary AP error envelope. -/
theorem primePrefixChar_norm_le (Y d : ℕ) (hd : 1<d) (χ : PrimitiveCharacter d)
    (E : ℝ) (hE : 0 ≤ E)
    (hAP : ∀ c<d,c.Coprime d → |part3PrimeAPError Y c d| ≤ E) :
    ‖primePrefixChar Y d χ‖ ≤ (d:ℝ)*E := by
  have hz := primitiveCharacter_sum_range_period_eq_zero hd χ
  have hmain : (∑ c ∈ range d,χ.1 (c:ZMod d)*
      ((trueLogarithmicIntegral Y/(d.totient:ℝ):ℝ):ℂ))=0 := by
    rw [←sum_mul,hz,zero_mul]
  have hdiff : primePrefixChar Y d χ =
      ∑ c ∈ range d,χ.1 (c:ZMod d)*(part3PrimeAPError Y c d:ℂ) := by
    rw [primePrefixChar_eq_AP Y d (by omega) χ]
    simp only [part3PrimeAPError,Complex.ofReal_sub,mul_sub,sum_sub_distrib,hmain,sub_zero]
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ range d,E := by
      apply sum_le_sum
      intro c hc
      by_cases hcop : c.Coprime d
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (abs_nonneg _) (χ.1.norm_le_one _)).trans
          (hAP c (mem_range.mp hc) hcop)
      · have hz : χ.1 (c:ZMod d)=0 := by
          have hnc : ¬IsCoprime (c:ℤ) (d:ℤ) := by
            simpa [Int.isCoprime_iff_nat_coprime] using hcop
          exact_mod_cast (χ.1.apply_eq_zero_iff (c:ℤ)).mpr hnc
        simp [hz,hE]
    _ = _ := by simp [nsmul_eq_mul]

def primeIntervalChar (l u d : ℕ) (χ : PrimitiveCharacter d) : ℂ :=
  ∑ p ∈ (Ioc l u).filter Nat.Prime,χ.1 (p:ZMod d)

theorem primeIntervalChar_eq_sub (l u d : ℕ) (hlu : l ≤ u) (χ : PrimitiveCharacter d) :
    primeIntervalChar l u d χ=primePrefixChar u d χ-primePrefixChar l d χ := by
  have hpart : (chenPrimePrefix u).filter (fun p=>p ≤ l)=chenPrimePrefix l := by
    ext p
    simp only [mem_filter,mem_chenPrimePrefix]
    constructor
    · rintro ⟨⟨_,hp⟩,hpl⟩
      exact ⟨hpl,hp⟩
    · rintro ⟨hpl,hp⟩
      exact ⟨⟨hpl.trans hlu,hp⟩,hpl⟩
  have hpart' : (chenPrimePrefix u).filter (fun p=>¬p ≤ l)=(Ioc l u).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_chenPrimePrefix,mem_Ioc,not_le]
    tauto
  have h := sum_filter_add_sum_filter_not (chenPrimePrefix u) (fun p=>p ≤ l) (fun p=>χ.1 (p:ZMod d))
  rw [hpart,hpart'] at h
  unfold primeIntervalChar primePrefixChar
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h)

/-- Genuine arbitrary moving endpoints, paid by the same AP envelope. -/
theorem primeIntervalChar_norm_le (l u d X : ℕ) (hlu : l ≤ u) (hu : u ≤ X)
    (hd : 1<d) (χ : PrimitiveCharacter d) (E : ℝ) (hE : 0 ≤ E)
    (hAP : ∀ Y ≤ X,∀ c<d,c.Coprime d → |part3PrimeAPError Y c d| ≤ E) :
    ‖primeIntervalChar l u d χ‖ ≤ 2*(d:ℝ)*E := by
  rw [primeIntervalChar_eq_sub l u d hlu]
  exact (norm_sub_le _ _).trans (by
    have h1 := primePrefixChar_norm_le u d hd χ E hE (hAP u hu)
    have h2 := primePrefixChar_norm_le l d hd χ E hE (hAP l (hlu.trans hu))
    linarith only [h1,h2])

/-- Uniform ordinary BV input at the literal endpoint X=2V.
Threshold chosen before V, d, residue and prefix; no separate SW input. -/
theorem exists_low_AP_uniform (K B0 : ℕ) (a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ V : ℕ, (N:ℝ)^a ≤ V → V ≤ N →
      ∀ d : ℕ, 0<d → (d:ℝ) ≤ 2*Real.log (N:ℝ)^B0 →
      ∀ Y ≤ 2*V,∀ c : ℕ,c.Coprime d →
        |part3PrimeAPError Y c d| ≤ C*(V:ℝ)/Real.log (N:ℝ)^K := by
  -- K=0 is harmless; obtain a positive BV exponent K+1.
  obtain ⟨B,hB,C,hC,hBV⟩ := part3_sum_abs_primeAPError_log_saving
    ((K+1:ℕ):ℝ) (by positivity)
  let C' := 2*C/a^(K+1)
  have hC' : 0<C' := by positivity
  refine ⟨C',hC',?_⟩
  obtain ⟨X0,hX0⟩ := eventually_atTop.mp hBV
  have hVgrow : ∀ᶠ N : ℕ in atTop, (X0:ℝ) ≤ (N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hcut : ∀ᶠ N : ℕ in atTop,
      (2:ℝ)^(B+1)*Real.log (N:ℝ)^((B0:ℝ)+B) ≤ (N:ℝ)^(a/2) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((B0:ℝ)+B) (half_pos ha)).bound
      (show 0<((2:ℝ)^(B+1))⁻¹ by positivity)
    have hnat := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [hnat,eventually_ge_atTop (2:ℕ)] with N hN hn
    have hL : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ N) _)] at hN
    exact (le_inv_mul_iff₀ (by positivity : 0<(2:ℝ)^(B+1))).mp hN
  filter_upwards [hVgrow,hlog,hcut,eventually_ge_atTop (2:ℕ)] with N hX hl hcutN hn
  intro V hV hv d hd hD Y hy c hc
  let L := Real.log (N:ℝ)
  have hn0 : (0:ℝ)<N := by positivity
  have hn1 : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hV0 : (0:ℝ)<V := (Real.rpow_pos_of_pos hn0 _).trans_le hV
  have hX0' : X0 ≤ 2*V := by
    have hh : (X0:ℝ) ≤ V := hX.trans hV
    have hh' : X0 ≤ V := by exact_mod_cast hh
    omega
  have hloglow : a*L ≤ Real.log ((2*V:ℕ):ℝ) := by
    rw [←Real.log_rpow hn0]
    apply Real.log_le_log (Real.rpow_pos_of_pos hn0 _)
    exact hV.trans (by push_cast; linarith)
  have hloghigh : Real.log ((2*V:ℕ):ℝ) ≤ 2*L := by
    have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hn
    have hvR : (V:ℝ) ≤ N := by exact_mod_cast hv
    calc
      _ ≤ Real.log ((N:ℝ)^2) := by
        apply Real.log_le_log (show 0 < ((2*V:ℕ):ℝ) by push_cast; positivity)
        push_cast
        nlinarith only [mul_le_mul hN2 hvR hV0.le (by positivity)]
      _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hlogpos : 0<Real.log ((2*V:ℕ):ℝ) := (mul_pos ha (by linarith : 0<L)).trans_le hloglow
  have hdcut : d ≤ panModulusCutoff (2*V) B := by
    unfold panModulusCutoff
    apply Nat.le_floor
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos _)).mpr
    calc
      _ ≤ (2*L^B0)*((2*L)^B) :=
        mul_le_mul hD (Real.rpow_le_rpow hlogpos.le hloghigh hB) (by positivity) (by positivity)
      _ = (2:ℝ)^(B+1)*L^((B0:ℝ)+B) := by
        rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ L),Real.rpow_add (by norm_num : 0<(2:ℝ)),
          Real.rpow_one,Real.rpow_add (by linarith : 0<L),Real.rpow_natCast]
        ring
      _ ≤ (N:ℝ)^(a/2) := hcutN
      _ = ((N:ℝ)^a)^(1/2:ℝ) := by rw [←Real.rpow_mul hn0.le]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (hV.trans (by push_cast; linarith)) (by norm_num)
  have hbnd := hX0 _ hX0' d hdcut {d} (by
    intro j hj
    have : j=d := mem_singleton.mp hj
    subst j
    exact mem_Icc.mpr ⟨hd,le_rfl⟩) Y hy (fun _=>c) (by
    intro j hj
    rw [mem_singleton.mp hj]
    exact hc)
  simp only [sum_singleton,Real.rpow_natCast] at hbnd
  have hden : (a*L)^(K+1) ≤ Real.log ((2*V:ℕ):ℝ)^(K+1) :=
    pow_le_pow_left₀ (by positivity) hloglow _
  calc
    _ ≤ C*((2*V:ℕ):ℝ)/Real.log ((2*V:ℕ):ℝ)^(K+1) := hbnd
    _ ≤ C*((2*V:ℕ):ℝ)/(a*L)^(K+1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = C'*(V:ℝ)/L^(K+1) := by
      unfold C'
      rw [mul_pow]
      push_cast
      field_simp [ha.ne',show L≠0 from ne_of_gt (by linarith)]
      <;> ring
    _ ≤ C'*(V:ℝ)/L^K := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) hl

end
end ImbalancedChen.P3BSubhalfPrimeIntervalBV
