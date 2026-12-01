import ImbalancedChen.P3BM001ShiftedDivisorMoment

/-!
The mixed divisor moment on the full positive product interval used by
the near-diagonal S3 deletion. The translated progression is counted at
multiplier one, and the original signed equality stays excluded.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators

private abbrev nearDivisorCount (v : ℕ) : ℝ := (v.divisors.card : ℝ)
local notation "τ" => nearDivisorCount

private abbrev nearOffDiagonalCarrier (N : ℕ) (a : ℤ) : Finset ℕ :=
  (Ioc 0 N).filter (fun v : ℕ => (v : ℤ) ≠ a)

private theorem nearOffDiagonal_shiftedMoment_le
    {H K N : ℕ} (hH : 1 < H) (hHN : H^2 ≤ N) (a : ℤ)
    (hsize : ∀ v ∈ nearOffDiagonalCarrier N a, (a-(v:ℤ)).natAbs ≤ H^K) (r : ℕ) :
    (∑ v ∈ nearOffDiagonalCarrier N a, τ (a-(v:ℤ)).natAbs^r) ≤
      (2 : ℝ)^((K+1)*r)*(2*N)*(1+Real.log ((H^2 : ℕ) : ℝ))^(2^((K+1)*r) : ℕ) := by
  let V := nearOffDiagonalCarrier N a
  let T := H^2
  let C : ℝ := (2:ℝ)^((K+1)*r)
  let E : ℕ := 2^((K+1)*r)
  let w (d : ℕ) := (fouvryTau E d : ℝ)
  have hPoint (v : ℕ) (hv : v ∈ V) :
      τ (a-(v:ℤ)).natAbs^r ≤ C * ∑ d ∈ Ioc 0 T,
        if d ∣ (a-(v:ℤ)).natAbs then w d else 0 := by
    have hv' := (mem_filter.mp hv).2
    have hpos : 0 < (a-(v:ℤ)).natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hv'.symm))
    exact divisorMoment_le_short_divisors hH hpos (hsize v hv) r
  have hRow (d : ℕ) (hd : d ∈ Ioc 0 T) :
      (∑ v ∈ V, if d ∣ (a-(v:ℤ)).natAbs then w d else 0) ≤
        (2*(N:ℝ))*(w d/d) := by
    let D : Finset ℕ := V.filter (fun v : ℕ => d ∣ (a-(v:ℤ)).natAbs)
    have hsub : D ⊆ (Icc (0:ℕ) N).filter (fun v : ℕ => Int.ModEq d ((v:ℤ)*1) a) := by
      intro v hv
      obtain ⟨hv,hdv⟩ := mem_filter.mp hv
      have hvN := (mem_Ioc.mp (mem_filter.mp hv).1).2
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hvN⟩, ?_⟩
      simpa only [mul_one] using (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr hdv) :
        Int.ModEq d (v:ℤ) a)
    have hc : D.card ≤ N/d+1 :=
      (card_le_card hsub).trans (card_product_modEq_le N d 1 a (Nat.coprime_one_left d))
    have hd0 : (0:ℝ)<d := by exact_mod_cast (mem_Ioc.mp hd).1
    have hdN : (d:ℝ)≤N := by exact_mod_cast (mem_Ioc.mp hd).2.trans hHN
    have hCard : (D.card:ℝ)≤2*(N:ℝ)/d := by
      have hdiv : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := Nat.cast_div_le
      have hr : (D.card:ℝ) ≤ ((N/d:ℕ):ℝ)+1 := by exact_mod_cast hc
      have h1 : (1:ℝ) ≤ (N:ℝ)/d := (le_div_iff₀ hd0).mpr (by simpa only [one_mul] using hdN)
      rw [mul_div_assoc]
      linarith
    calc
      _ = (D.card:ℝ)*w d := by
        rw [←sum_filter]
        simp only [D,sum_const,nsmul_eq_mul]
      _ ≤ (2*(N:ℝ)/d)*w d := mul_le_mul_of_nonneg_right hCard (by dsimp [w]; positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ V, C * ∑ d ∈ Ioc 0 T, if d ∣ (a-(v:ℤ)).natAbs then w d else 0 :=
      sum_le_sum hPoint
    _ = C * ∑ d ∈ Ioc 0 T, ∑ v ∈ V, if d ∣ (a-(v:ℤ)).natAbs then w d else 0 := by
      rw [←mul_sum,sum_comm]
    _ ≤ C * ∑ d ∈ Ioc 0 T, (2*(N:ℝ))*(w d/d) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hRow) (by dsimp [C]; positivity)
    _ = (C*(2*(N:ℝ))) * ∑ d ∈ Ioc 0 T, w d/d := by rw [←mul_sum,←mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_fouvryTau_div_le E T) (by dsimp [C]; positivity)

/-- A finite mixed shifted moment over the actual off-diagonal product interval. -/
theorem mixedShiftedDivisorMoment_offDiagonal_le
    {H K N : ℕ} (hH : 1 < H) (hHN : H^2 ≤ N) (a : ℤ)
    (hsize : ∀ v ∈ nearOffDiagonalCarrier N a, (a-(v:ℤ)).natAbs ≤ H^K) (b r : ℕ) :
    (∑ v ∈ nearOffDiagonalCarrier N a, τ v^b*τ (a-(v:ℤ)).natAbs^r) ≤
      ((2:ℝ)^((K+1)*(2*r))*2) * N*
        (1+Real.log N)^((2^(2*b)-1)+2^((K+1)*(2*r)) : ℕ) := by
  let V := nearOffDiagonalCarrier N a
  let L := 1+Real.log (N:ℝ)
  let m := (K+1)*(2*r)
  let E : ℕ := 2^m
  let F : ℕ := 2^(2*b)-1
  let C : ℝ := (2:ℝ)^m*2
  have hN : 1 ≤ N := (by positivity : 0 < H^2).trans_le hHN
  have hNr : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hH2r : 1 ≤ ((H^2:ℕ):ℝ) := by exact_mod_cast (show 0 < H^2 by positivity)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hNr]
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans
      (le_mul_of_one_le_right (by positivity) (by norm_num))
  have hFirst : (∑ v ∈ V, (τ v^b)^2) ≤ (N:ℝ)*L^F := by
    simp_rw [←pow_mul,Nat.mul_comm b 2]
    have hsub : V ⊆ Ioc 0 N := filter_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simpa only [L,F,Nat.floor_natCast,fouvryTau_two] using
      (sum_fouvryTau_pow_le_real (k := 2) (by decide : 1≤(2:ℕ)) (2*b) hNr)
  have hSecond : (∑ v ∈ V, (τ (a-(v:ℤ)).natAbs^r)^2) ≤ (N:ℝ)*(C*L^E) := by
    have hLsmall : 1+Real.log ((H^2:ℕ):ℝ) ≤ L := by
      dsimp only [L]
      linarith [Real.log_le_log (zero_lt_one.trans_le hH2r) (by exact_mod_cast hHN : ((H^2:ℕ):ℝ)≤N)]
    have hLsmall0 : 0 ≤ 1+Real.log ((H^2:ℕ):ℝ) := by linarith [Real.log_nonneg hH2r]
    simp_rw [←pow_mul,Nat.mul_comm r 2]
    calc
      _ ≤ (2:ℝ)^m*(2*N)*(1+Real.log ((H^2:ℕ):ℝ))^E :=
        nearOffDiagonal_shiftedMoment_le hH hHN a hsize (2*r)
      _ ≤ (2:ℝ)^m*(2*N)*L^E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLsmall0 hLsmall E) (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hF1 : 1 ≤ L^F := one_le_pow₀ hL
  have hG1 : 1 ≤ C*L^E := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  calc
    _ ≤ Real.sqrt (∑ v ∈ V, (τ v^b)^2) *
        Real.sqrt (∑ v ∈ V, (τ (a-(v:ℤ)).natAbs^r)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt ((N:ℝ)*L^F) * Real.sqrt ((N:ℝ)*(C*L^E)) :=
      mul_le_mul (Real.sqrt_le_sqrt hFirst) (Real.sqrt_le_sqrt hSecond)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (N:ℝ)*(Real.sqrt (L^F) * Real.sqrt (C*L^E)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg N),Real.sqrt_mul (Nat.cast_nonneg N)]
      calc
        _ = (Real.sqrt N*Real.sqrt N)*(Real.sqrt (L^F)*Real.sqrt (C*L^E)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
    _ ≤ (N:ℝ)*(L^F*(C*L^E)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.sqrt_le_self_iff.mpr (Or.inr hF1))
          (Real.sqrt_le_self_iff.mpr (Or.inr hG1)) (Real.sqrt_nonneg _) (by linarith))
        (by positivity)
    _ = _ := by change _ = C*(N:ℝ)*L^(F+E); rw [pow_add]; ring

/-- Uniform mixed divisor powers in the positive product window after
excluding the signed exact equality. Constants precede the residue. -/
theorem eventually_mixedShiftedDivisorPowers_offDiagonal_le (kappa : ℝ) (b r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ℕ, ∀ᶠ x : ℝ in atTop, ∀ a : ℤ,
      (a.natAbs : ℝ) ≤ x^kappa →
      (∑ v ∈ (Ioc 0 ⌊5*x⌋₊).filter (fun v : ℕ => (v:ℤ) ≠ a),
        (v.divisors.card : ℝ)^b * ((a-(v:ℤ)).natAbs.divisors.card : ℝ)^r) ≤
        C*x*(Real.log x)^E := by
  let M : ℝ := max 1 kappa
  let K : ℕ := ⌈4*(1+M)⌉₊
  let E : ℕ := (2^(2*b)-1)+2^((K+1)*(2*r))
  let D : ℝ := (2:ℝ)^((K+1)*(2*r))*2
  let C : ℝ := 5*D*(2+Real.log 5)^E
  have hlog5 : 0 ≤ Real.log (5 : ℝ) := Real.log_nonneg (by norm_num)
  have hK : 1+M ≤ (1/4:ℝ)*K := by
    have h := Nat.le_ceil (4*(1+M))
    change 4*(1+M) ≤ (K:ℝ) at h
    linarith
  refine ⟨C, by dsimp only [C,D]; positivity, E, ?_⟩
  filter_upwards [eventually_ge_atTop (max (6:ℝ) (Real.exp 1)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop (2:ℝ)]
    with x hx hroot
  intro a ha
  let H : ℕ := ⌊x^(1/2:ℝ)⌋₊
  let N : ℕ := ⌊5*x⌋₊
  have hx6 : 6 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hrootSq : x^(1/2:ℝ) = (x^(1/4:ℝ))^2 := by
    rw [←Real.rpow_two,←Real.rpow_mul hx0.le]
    norm_num
  have hHlo : x^(1/4:ℝ) ≤ (H:ℝ) := by
    change x^(1/4:ℝ) ≤ (⌊x^(1/2:ℝ)⌋₊:ℝ)
    have hf := Nat.lt_floor_add_one (x^(1/2:ℝ))
    rw [hrootSq] at hf ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hroot) (show 0 ≤ x^(1/4:ℝ) by positivity)]
  have hHhi : (H:ℝ) ≤ x^(1/2:ℝ) := Nat.floor_le (by positivity)
  have hH : 1 < H := by exact_mod_cast (show (1:ℝ) < (H:ℝ) by linarith)
  have hNlo : x ≤ (N:ℝ) := by
    have h := Nat.lt_floor_add_one (5*x)
    change x ≤ (⌊5*x⌋₊:ℝ)
    linarith
  have hNhi : (N:ℝ) ≤ 5*x := Nat.floor_le (by positivity)
  have hHN : H^2 ≤ N := by
    have h : ((H^2:ℕ):ℝ) ≤ (N:ℝ) := by
      rw [Nat.cast_pow]
      calc
        _ ≤ (x^(1/2:ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHhi 2
        _ = x := by rw [←Real.rpow_two,←Real.rpow_mul hx0.le]; norm_num
        _ ≤ _ := hNlo
    exact_mod_cast h
  have hSize (v : ℕ) (hv : v ∈ nearOffDiagonalCarrier N a) :
      (a-(v:ℤ)).natAbs ≤ H^K := by
    have hvX : (v:ℝ) ≤ 5*x :=
      (show (v:ℝ) ≤ (N:ℝ) by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hv).1).2).trans hNhi
    have hshift : ((a-(v:ℤ)).natAbs:ℝ) ≤ (a.natAbs:ℝ)+v := by
      exact_mod_cast (by
        simpa only [sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_natCast] using
          (Int.natAbs_add_le a (-(v:ℤ))))
    have hxM : x ≤ x^M := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left 1 kappa)
    have h : ((a-(v:ℤ)).natAbs:ℝ) ≤ ((H^K:ℕ):ℝ) := by
      calc
        _ ≤ (a.natAbs:ℝ)+v := hshift
        _ ≤ x^M+5*x := add_le_add
          (ha.trans (Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right 1 kappa))) hvX
        _ ≤ 6*x^M := by linarith [hxM]
        _ ≤ x*x^M := mul_le_mul_of_nonneg_right hx6 (by positivity)
        _ = x^(1+M) := by rw [Real.rpow_add hx0,Real.rpow_one]
        _ ≤ x^((1/4:ℝ)*(K:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 hK
        _ = (x^(1/4:ℝ))^K := by rw [Real.rpow_mul hx0.le,Real.rpow_natCast]
        _ ≤ _ := by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hHlo _
    exact_mod_cast h
  have hN1 : 1 ≤ (N:ℝ) := hx1.trans hNlo
  have hlogN : 1+Real.log N ≤ (2+Real.log 5)*Real.log x := by
    have h := Real.log_le_log (zero_lt_one.trans_le hN1) hNhi
    rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) hx0.ne'] at h
    have hm := le_mul_of_one_le_right (show 0 ≤ 1+Real.log (5:ℝ) by linarith) hlogx
    calc
      _ ≤ (1+Real.log 5)+Real.log x := by linarith
      _ ≤ (1+Real.log 5)*Real.log x+Real.log x := add_le_add hm le_rfl
      _ = _ := by ring
  have hlogN0 : 0 ≤ 1+Real.log N := by linarith [Real.log_nonneg hN1]
  calc
    _ ≤ D*(N:ℝ)*(1+Real.log N)^E := mixedShiftedDivisorMoment_offDiagonal_le hH hHN a hSize b r
    _ ≤ D*(5*x)*((2+Real.log 5)*Real.log x)^E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hNhi (by dsimp only [D]; positivity))
        (pow_le_pow_left₀ hlogN0 hlogN E) (by positivity) (by dsimp only [D]; positivity)
    _ = _ := by rw [mul_pow]; dsimp only [C]; ring

/-- Product order one, as required in the near-diagonal S3 bound. -/
theorem eventually_mixedShiftedDivisorMoment_offDiagonal_le (kappa : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ℕ, ∀ᶠ x : ℝ in atTop, ∀ a : ℤ,
      (a.natAbs : ℝ) ≤ x^kappa →
      (∑ v ∈ (Ioc 0 ⌊5*x⌋₊).filter (fun v : ℕ => (v:ℤ) ≠ a),
        (v.divisors.card : ℝ) * ((a-(v:ℤ)).natAbs.divisors.card : ℝ)^r) ≤
        C*x*(Real.log x)^E := by
  simpa only [pow_one] using eventually_mixedShiftedDivisorPowers_offDiagonal_le kappa 1 r

/-- The shifted moment without a product weight. -/
theorem eventually_shiftedDivisorMoment_offDiagonal_le (kappa : ℝ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ℕ, ∀ᶠ x : ℝ in atTop, ∀ a : ℤ,
      (a.natAbs : ℝ) ≤ x^kappa →
      (∑ v ∈ (Ioc 0 ⌊5*x⌋₊).filter (fun v : ℕ => (v:ℤ) ≠ a),
        ((a-(v:ℤ)).natAbs.divisors.card : ℝ)^r) ≤ C*x*(Real.log x)^E := by
  simpa only [pow_zero,one_mul] using eventually_mixedShiftedDivisorPowers_offDiagonal_le kappa 0 r

end
end ImbalancedChen.Part3.M001
