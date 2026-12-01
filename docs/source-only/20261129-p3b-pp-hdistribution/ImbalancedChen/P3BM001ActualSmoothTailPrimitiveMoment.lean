import ImbalancedChen.P3BM001ShiftedDivisorMoment

/-!
# A primitive progression divisor moment for the actual smooth tail

The ordinary divisor power is bounded by its existing short-divisor
majorant. Primitivity forces each occurring short divisor to be coprime
to the modulus, so its positive cofactors lie in one residue class.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Topology

private abbrev smoothTailPrimitiveAP (N ell : ℕ) (a : ℤ) : Finset ℕ :=
  (Ioc 0 N).filter (fun v : ℕ => Int.ModEq (ell : ℤ) (v : ℤ) a)

private theorem smoothTailPrimitiveAP_divisor_card_le (N ell d : ℕ) (a : ℤ)
    (hprim : ell.Coprime a.natAbs) :
    ((smoothTailPrimitiveAP N ell a).filter (fun v => d ∣ v)).card ≤ N / d / ell + 1 := by
  let V := smoothTailPrimitiveAP N ell a
  let D := V.filter (fun v => d ∣ v)
  by_cases hcop : d.Coprime ell
  · let J := (Icc 0 (N / d)).filter
      (fun j : ℕ => Int.ModEq (ell : ℤ) ((j : ℤ) * (d : ℤ)) a)
    have hDJ : D.card ≤ J.card := by
      apply card_le_card_of_injOn (fun v : ℕ => v / d)
      · intro v hv
        obtain ⟨hvV, hvd⟩ := mem_filter.mp hv
        obtain ⟨hvN, hvm⟩ := mem_filter.mp hvV
        refine mem_filter.mpr
          ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (mem_Ioc.mp hvN).2⟩, ?_⟩
        simpa only [← Nat.cast_mul, Nat.div_mul_cancel hvd] using hvm
      · intro v hv w hw hEq
        have hvd := (mem_filter.mp hv).2
        have hwd := (mem_filter.mp hw).2
        change v / d = w / d at hEq
        calc
          v = v / d * d := (Nat.div_mul_cancel hvd).symm
          _ = w / d * d := congrArg (fun t : ℕ => t * d) hEq
          _ = w := Nat.div_mul_cancel hwd
    exact hDJ.trans (card_product_modEq_le (N / d) ell d a hcop)
  · have ha : Int.gcd a (ell : ℤ) = 1 := by
      simpa only [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] using hprim.gcd_eq_one
    have hzero : D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hvV, hvd⟩ := mem_filter.mp hv
      have hvmod := (mem_filter.mp hvV).2
      have hg : Int.gcd (v : ℤ) (ell : ℤ) = 1 := by
        rw [← Int.gcd_emod (v : ℤ) ell, hvmod.eq, Int.gcd_emod, ha]
      have hvCop : v.Coprime ell := by
        simpa only [Int.gcd, Int.natAbs_natCast] using hg
      exact hcop (hvCop.of_dvd_left hvd)
    change D.card ≤ _
    rw [hzero, card_empty]
    exact Nat.zero_le _

private theorem smoothTailPrimitiveDivisorMoment_finite
    {x : ℝ} {N ell B k : ℕ} (a : ℤ) (r : ℕ)
    (hx : 0 ≤ x) (hell : 0 < ell) (hprim : ell.Coprime a.natAbs)
    (hB : 1 < B) (hsize : N ≤ B^k)
    (hN : (N : ℝ) ≤ 4*x) (hcut : ((B^2 : ℕ) : ℝ) * (ell : ℝ) ≤ x) :
    (∑ v ∈ smoothTailPrimitiveAP N ell a, (v.divisors.card : ℝ)^r) ≤
      ((2 : ℝ)^((k+1)*r) * 5) * (x/(ell : ℝ)) *
        (1 + Real.log ((B^2 : ℕ) : ℝ))^(2^((k+1)*r) : ℕ) := by
  let V := smoothTailPrimitiveAP N ell a
  let T := B^2
  let C : ℝ := (2 : ℝ)^((k+1)*r)
  let E : ℕ := 2^((k+1)*r)
  let w (d : ℕ) := (fouvryTau E d : ℝ)
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hpoint (v : ℕ) (hv : v ∈ V) :
      (v.divisors.card : ℝ)^r ≤ C * ∑ d ∈ Ioc 0 T, if d ∣ v then w d else 0 := by
    have hV := mem_Ioc.mp (mem_filter.mp hv).1
    exact divisorMoment_le_short_divisors hB hV.1 (hV.2.trans hsize) r
  have hrow (d : ℕ) (hd : d ∈ Ioc 0 T) :
      (∑ v ∈ V, if d ∣ v then w d else 0) ≤
        (5 * (x / (ell : ℝ))) * (w d / d) := by
    let D := V.filter (fun v => d ∣ v)
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_Ioc.mp hd).1
    have hdT : (d : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (mem_Ioc.mp hd).2
    have hdell : (d : ℝ) * ell ≤ x :=
      (mul_le_mul_of_nonneg_right hdT hellR.le).trans hcut
    have hunit : (1 : ℝ) ≤ x / (ell : ℝ) / (d : ℝ) := by
      apply (le_div_iff₀ hdR).mpr
      rw [one_mul]
      exact (le_div_iff₀ hellR).mpr hdell
    have hcard : (D.card : ℝ) ≤ 5 * (x / (ell : ℝ) / (d : ℝ)) := by
      have hdiv : ((N / d : ℕ) : ℝ) ≤ (4*x) / (d : ℝ) :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right hN hdR.le)
      calc
        _ ≤ (((N / d / ell : ℕ) : ℝ)) + 1 := by
          exact_mod_cast smoothTailPrimitiveAP_divisor_card_le N ell d a hprim
        _ ≤ ((N / d : ℕ) : ℝ) / (ell : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
        _ ≤ ((4*x) / (d : ℝ)) / (ell : ℝ) + 1 :=
          add_le_add (div_le_div_of_nonneg_right hdiv hellR.le) le_rfl
        _ = 4 * (x / (ell : ℝ) / (d : ℝ)) + 1 := by ring
        _ ≤ _ := by linarith only [hunit]
    calc
      _ = (D.card : ℝ) * w d := by
        rw [← sum_filter]
        simp only [D, sum_const, nsmul_eq_mul]
      _ ≤ (5 * (x / (ell : ℝ) / (d : ℝ))) * w d :=
        mul_le_mul_of_nonneg_right hcard (by dsimp [w]; positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ v ∈ V, C * ∑ d ∈ Ioc 0 T, if d ∣ v then w d else 0 := sum_le_sum hpoint
    _ = C * ∑ d ∈ Ioc 0 T, ∑ v ∈ V, if d ∣ v then w d else 0 := by
      rw [← mul_sum, sum_comm]
    _ ≤ C * ∑ d ∈ Ioc 0 T, (5 * (x / (ell : ℝ))) * (w d / d) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hrow) (by dsimp [C]; positivity)
    _ = (C * 5 * (x/(ell : ℝ))) * ∑ d ∈ Ioc 0 T, w d / d := by
      rw [← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_fouvryTau_div_le E T)
      (by positivity)

/-- Uniform ordinary divisor-power moment in a primitive signed residue
class, in the range needed by the actual smooth tail. -/
theorem exists_smoothTailPrimitiveDivisorMoment (r : ℕ) {delta : ℝ}
    (hδ : 0 < delta) (hδ1 : delta ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ aexp : ℕ, ∀ᶠ x : ℝ in atTop,
      ∀ (ell : ℕ) (a : ℤ), 0 < ell → (ell : ℝ) ≤ x^(1-delta) →
        ell.Coprime a.natAbs →
        (∑ v ∈ (Ioc 0 ⌊4*x⌋₊).filter (fun v : ℕ => Int.ModEq (ell : ℤ) (v : ℤ) a),
          (v.divisors.card : ℝ)^r) ≤ C * (x/(ell : ℝ)) * (Real.log x)^aexp := by
  let theta := delta / 8
  have htheta : 0 < theta := by dsimp only [theta]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / theta)
  have hK : (2 : ℝ) ≤ theta * (k : ℝ) := by
    simpa only [mul_comm] using ((div_lt_iff₀ htheta).mp hk).le
  let E : ℕ := 2^((k+1)*r)
  let C : ℝ := ((2 : ℝ)^((k+1)*r) * 5)*(2 : ℝ)^E
  refine ⟨C, by dsimp only [C]; positivity, E, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop htheta).eventually_ge_atTop (2 : ℝ)] with x hx4 hxlog hθx
  intro ell a hell hellx hprim
  let N := Nat.floor (4*x)
  let B := Nat.floor (x^(2*theta))
  have hx1 : 1 ≤ x := by linarith only [hx4]
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hxθ0 : 0 ≤ x^theta := Real.rpow_nonneg hx0.le _
  have hBhi : (B : ℝ) ≤ x^(2*theta) := Nat.floor_le (by positivity)
  have hBlo : x^theta ≤ (B : ℝ) := by
    have hf := Nat.lt_floor_add_one (x^(2*theta))
    change x^(2*theta) < (B : ℝ) + 1 at hf
    have hsq : (x^theta)^2 = x^(2*theta) := by
      rw [pow_two, ← Real.rpow_add hx0, show theta+theta=2*theta by ring]
    have hlarge : x^theta + 1 ≤ (x^theta)^2 := by
      nlinarith only [hθx, mul_le_mul_of_nonneg_right hθx hxθ0]
    linarith only [hf, hsq, hlarge]
  have hB : 1 < B := by
    have h2 : (2 : ℝ) ≤ (B : ℝ) := hθx.trans hBlo
    exact Nat.succ_le_iff.mp (by exact_mod_cast h2 : 2 ≤ B)
  have hN : (N : ℝ) ≤ 4*x := Nat.floor_le (by positivity)
  have hsize : N ≤ B^k := by
    have hs : (N : ℝ) ≤ ((B^k : ℕ) : ℝ) := by
      calc
        _ ≤ 4*x := hN
        _ ≤ x*x := mul_le_mul_of_nonneg_right hx4 hx0.le
        _ = x^(2 : ℝ) := by rw [Real.rpow_ofNat, pow_two]
        _ ≤ x^(theta * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 hK
        _ = (x^theta)^k := by rw [Real.rpow_mul hx0.le, Real.rpow_natCast]
        _ ≤ _ := by rw [Nat.cast_pow]; exact pow_le_pow_left₀ hxθ0 hBlo _
    exact_mod_cast hs
  have hTcap : ((B^2 : ℕ) : ℝ) ≤ x^(4*theta) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ (x^(2*theta))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hBhi _
      _ = _ := by rw [pow_two, ← Real.rpow_add hx0, show 2*theta+2*theta=4*theta by ring]
  have hcut : ((B^2 : ℕ) : ℝ) * (ell : ℝ) ≤ x := by
    calc
      _ ≤ x^(4*theta) * x^(1-delta) := mul_le_mul hTcap hellx hellR.le (by positivity)
      _ = x^(4*theta+1-delta) := by
        rw [← Real.rpow_add hx0, show 4*theta+(1-delta)=4*theta+1-delta by ring]
      _ ≤ x^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [theta]; linarith)
      _ = _ := Real.rpow_one x
  have hT1 : (1 : ℝ) ≤ ((B^2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ B^2 from pow_pos (by omega : 0 < B) 2)
  have hTx : ((B^2 : ℕ) : ℝ) ≤ x := by
    refine hTcap.trans ?_
    have h : x^(4*theta) ≤ x^(1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp only [theta]; linarith)
    simpa only [Real.rpow_one] using h
  have hLog : 1 + Real.log ((B^2 : ℕ) : ℝ) ≤ 2 * Real.log x := by
    linarith only [Real.log_le_log (zero_lt_one.trans_le hT1) hTx, hxlog]
  have hLog0 : 0 ≤ 1 + Real.log ((B^2 : ℕ) : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg hT1)
  refine (smoothTailPrimitiveDivisorMoment_finite a r hx0.le hell hprim hB hsize hN hcut).trans ?_
  change ((2 : ℝ)^((k+1)*r) * 5)*(x/(ell : ℝ))*(1+Real.log ((B^2 : ℕ) : ℝ))^E ≤
    C * (x/(ell : ℝ)) * (Real.log x)^E
  calc
    _ ≤ ((2 : ℝ)^((k+1)*r) * 5)*(x/(ell : ℝ))*(2*Real.log x)^E :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog0 hLog E) (by positivity)
    _ = _ := by dsimp only [C]; rw [mul_pow]; ring

end
end ImbalancedChen.Part3.M001
