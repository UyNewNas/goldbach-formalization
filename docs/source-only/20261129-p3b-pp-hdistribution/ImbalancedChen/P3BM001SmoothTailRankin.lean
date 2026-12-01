import ImbalancedChen.P3BM001SmoothRoughSplit
import AnalyticNumberTheory.Mertens.PartialSummation
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

/-!
# Finite Rankin reduction of the original smooth tail

The weight is split at the actual smooth and rough parts of each positive
integer. The Rankin multiplier is evaluated at the original cutoffs.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Classical Finset Filter Asymptotics ArithmeticFunction AnalyticNumberTheory.Mertens
open scoped BigOperators Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private abbrev rankinTau (n : ℕ) : ℝ := (n.divisors.card : ℝ)
local notation "τ" => rankinTau

private theorem rankin_tau_mul_le (s r : ℕ) : τ (s*r) ≤ τ s*τ r := by
  have h : (s*r).divisors.card ≤ s.divisors.card * r.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  exact_mod_cast h

/-- The original finite smooth-tail sum is at most the Rankin weight
times the product of the tilted smooth sum and the unrestricted
harmonic divisor moment. -/
theorem smoothTailRankin_finite (K N : ℕ) {z y alpha : ℝ} (hy : 0 < y) (hAlpha : 0 ≤ alpha) :
    (∑ n ∈ (Ioc 0 N).filter (fun n : ℕ => y < (smoothPart z n : ℝ)),
      τ n^K/(n : ℝ)) ≤
      y^(-alpha) *
        (∑ s ∈ (Ioc 0 N).filter (IsSmooth z), τ s^K*(s : ℝ)^alpha/(s : ℝ)) *
        (∑ r ∈ Ioc 0 N, τ r^K/(r : ℝ)) := by
  let P := (Ioc 0 N).filter (fun n : ℕ => y < (smoothPart z n : ℝ))
  let S := (Ioc 0 N).filter (IsSmooth z)
  let T := S ×ˢ Ioc 0 N
  let g (n : ℕ) : ℕ × ℕ := (smoothPart z n, roughPart z n)
  let f (p : ℕ × ℕ) : ℝ :=
    (τ p.1^K*(p.1 : ℝ)^alpha/(p.1 : ℝ))*(τ p.2^K/(p.2 : ℝ))
  have hF (p : ℕ × ℕ) : 0 ≤ f p := by dsimp only [f]; positivity
  have hmap : P.image g ⊆ T := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    obtain ⟨hnI, _⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hnI
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨smoothPart_pos z n, (smoothPart_le z hn0).trans hnN⟩,
        smoothPart_isSmooth z n⟩,
      mem_Ioc.mpr ⟨roughPart_pos z n, (roughPart_le z hn0).trans hnN⟩⟩
  have hInj : Set.InjOn g (↑P : Set ℕ) := by
    intro n hn m hm hnm
    have hn0 := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hm0 := (mem_Ioc.mp (mem_filter.mp hm).1).1
    calc
      n = (g n).1 * (g n).2 := (smoothPart_mul_roughPart z hn0).symm
      _ = (g m).1 * (g m).2 := by rw [hnm]
      _ = m := smoothPart_mul_roughPart z hm0
  have hterm (n : ℕ) (hn : n ∈ P) : τ n^K/(n : ℝ) ≤ y^(-alpha)*f (g n) := by
    let s := smoothPart z n
    let r := roughPart z n
    have hn0 := (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hprod : s*r = n := smoothPart_mul_roughPart z hn0
    have hden : (n : ℝ) = (s : ℝ)*(r : ℝ) := by exact_mod_cast hprod.symm
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (smoothPart_pos z n)
    have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr (roughPart_pos z n)
    have hTau : τ n^K ≤ τ s^K * τ r^K := by
      rw [← hprod, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (rankin_tau_mul_le s r) K
    have htilt : 1 ≤ y^(-alpha)*(s : ℝ)^alpha := by
      rw [Real.rpow_neg hy.le, ← div_eq_inv_mul]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hy _)).mpr
      rw [one_mul]
      exact Real.rpow_le_rpow hy.le (mem_filter.mp hn).2.le hAlpha
    calc
      _ = τ n^K/((s : ℝ)*(r : ℝ)) := by rw [← hden]
      _ ≤ (τ s^K*τ r^K)/((s : ℝ)*(r : ℝ)) :=
        div_le_div_of_nonneg_right hTau (by positivity)
      _ ≤ ((τ s^K*τ r^K)/((s : ℝ)*(r : ℝ)))*(y^(-alpha)*(s : ℝ)^alpha) :=
        le_mul_of_one_le_right (by positivity) htilt
      _ = _ := by
        change _ = y^(-alpha)*((τ s ^ K * (s : ℝ)^alpha / (s : ℝ))*(τ r^K/(r : ℝ)))
        field_simp [hs0.ne', hr0.ne']
  calc
    _ ≤ ∑ n ∈ P, y^(-alpha)*f (g n) := sum_le_sum hterm
    _ = y^(-alpha)*(∑ p ∈ P.image g, f p) := by
      rw [mul_sum, sum_image hInj]
    _ ≤ y^(-alpha)*(∑ p ∈ T, f p) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hmap (fun p _ _ => hF p)) (by positivity)
    _ = _ := by
      simp only [T, sum_product, f]
      rw [mul_assoc]
      apply congrArg (y^(-alpha) * ·)
      rw [sum_mul]
      exact sum_congr rfl (fun s _ => (mul_sum _ _ _).symm)

/-- The unrestricted divisor moment needed in the Rankin reduction. -/
theorem smoothTailRankin_harmonic_le (K N : ℕ) :
    (∑ r ∈ Ioc 0 N, τ r^K/(r : ℝ)) ≤ (1+Real.log (N : ℝ))^(2^K) := by
  refine (sum_le_sum (fun r hr => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg r))).trans
    (sum_fouvryTau_div_le (2^K) N)
  have h := fouvryTau_pow_le 2 K (mem_Ioc.mp hr).1.ne'
  rw [fouvryTau_two] at h
  exact_mod_cast h

/-- The exact Rankin multiplier at the two original cutoffs. -/
theorem smoothTailRankin_original_multiplier (x : ℝ)
    (hx : Real.exp (Real.exp 1) < x) :
    (x^(1/Real.log (Real.log x))) ^
        (-(1/Real.log (x^(1/(Real.log (Real.log x))^3)))) =
      Real.exp (-(Real.log (Real.log x))^2) := by
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have hlog : Real.exp 1 < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
  have hlog0 : 0 < Real.log x := (Real.exp_pos _).trans hlog
  have hw : 1 < Real.log (Real.log x) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlog
  have hw0 : 0 < Real.log (Real.log x) := by linarith
  rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0, Real.log_rpow hx0]
  apply congrArg Real.exp
  field_simp [hlog0.ne', hw0.ne']

private def rankinEulerWeight (K : ℕ) (alpha : ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (n.divisors.card : ℝ)^K * (n : ℝ)^(alpha-1)
  map_zero' := if_pos rfl

private theorem rankinEulerWeight_multiplicative (K : ℕ) (alpha : ℝ) :
    (rankinEulerWeight K alpha).IsMultiplicative := by
  refine ⟨by simp [rankinEulerWeight], ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · simp [rankinEulerWeight, hm]
  by_cases hn : n = 0
  · simp [rankinEulerWeight, hn]
  have hTau : ((m*n).divisors.card : ℝ) = (m.divisors.card : ℝ)*(n.divisors.card : ℝ) := by
    exact_mod_cast hmn.card_divisors_mul
  simp only [rankinEulerWeight, coe_mk, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn),
    hTau, Nat.cast_mul, mul_pow, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem smoothTailRankin_euler_le (K N : ℕ) (z alpha : ℝ) :
    (∑ n ∈ (Ioc 0 N).filter (IsSmooth z),
        (n.divisors.card : ℝ)^K*(n:ℝ)^alpha/n) ≤
      ∏ p ∈ (Ioc 0 (Nat.floor z)).filter Nat.Prime,
        ∑ e ∈ range (N+1), ((p^e).divisors.card : ℝ)^K*((p:ℝ)^(alpha-1))^e := by
  let P := (Ioc 0 (Nat.floor z)).filter Nat.Prime
  let M := ∏ p ∈ P, p^N
  let f := rankinEulerWeight K alpha
  let g := f * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have hM0 : M ≠ 0 := by
    dsimp only [M]
    exact prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hprime p hp).ne_zero
  have hsub : (Ioc 0 N).filter (IsSmooth z) ⊆ M.divisors := by
    intro n hn
    obtain ⟨hnI, hs⟩ := mem_filter.mp hn
    have hn0 := (mem_Ioc.mp hnI).1.ne'
    have hnN := (mem_Ioc.mp hnI).2
    have hpSub : n.primeFactors ⊆ P := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos,
        Nat.le_floor (hs.2 p hpp (Nat.dvd_of_mem_primeFactors hp))⟩, hpp⟩
    refine Nat.mem_divisors.mpr ⟨?_, hM0⟩
    dsimp only [M]
    rw [Nat.prod_primeFactors_pow_factorization hn0]
    exact (prod_dvd_prod_of_dvd _ _ (fun p _ => pow_dvd_pow p ((Nat.factorization_lt p hn0).le.trans hnN))).trans
      (prod_dvd_prod_of_subset _ _ _ hpSub)
  have hg : g.IsMultiplicative :=
    (rankinEulerWeight_multiplicative K alpha).mul isMultiplicative_zeta.natCast
  calc
    _ = ∑ n ∈ (Ioc 0 N).filter (IsSmooth z), f n := by
      apply sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := (mem_Ioc.mp (mem_filter.mp hn).1).1.ne'
      simp only [f, rankinEulerWeight, coe_mk, if_neg hn0, Real.rpow_sub_one (Nat.cast_ne_zero.mpr hn0),
        mul_div_assoc]
    _ ≤ ∑ n ∈ M.divisors, f n := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro n _ _
      change 0 ≤ if n = 0 then 0 else _
      split_ifs <;> positivity
    _ = g M := ArithmeticFunction.coe_mul_zeta_apply.symm
    _ = ∏ p ∈ P, g (p^N) := by
      apply hg.map_prod
      intro p hp q hq hpq
      exact (((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq).pow_left _).pow_right _
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      change (f * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (p^N) = _
      rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow (hprime p hp)]
      apply sum_congr rfl
      intro e _
      have hp0 := (hprime p hp).ne_zero
      have he : (((p:ℝ)^e))^(alpha-1) = ((p:ℝ)^(alpha-1))^e := by
        calc
          _ = ((p : ℝ)^(e:ℝ))^(alpha-1) := by rw [Real.rpow_natCast]
          _ = (p:ℝ)^((e:ℝ)*(alpha-1)) := (Real.rpow_mul (Nat.cast_nonneg p) _ _).symm
          _ = _ := by rw [mul_comm (e:ℝ), Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
      simp only [f, rankinEulerWeight, coe_mk, if_neg (pow_ne_zero _ hp0), Nat.cast_pow, he]


private theorem rankinEuler_local_generating_le (K N p : ℕ) (hp : p.Prime)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 3/4) :
    (∑ e ∈ range (N+1), τ (p^e)^K*t^e) ≤ Real.exp (4*(2 : ℝ)^K*t) := by
  let k : ℕ := 2^K-1
  have hpositive : 0 < (2 : ℕ)^K := by positivity
  have hk : k+1 = 2^K := by dsimp only [k]; omega
  have hcoe (e : ℕ) : (fouvryTau (2^K) (p^e) : ℝ) = ((e+k).choose k : ℝ) := by
    rw [← hk, fouvryTau_prime_pow hp, Nat.multichoose_eq,
      show k+1+e-1 = e+k by omega]
    exact_mod_cast (Nat.choose_symm_of_eq_add rfl : (e+k).choose e = (e+k).choose k)
  have ht1 : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg ht0]; linarith
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one k ht1
  have hden : 0 < 1-t := by linarith
  have hInv : (1-t)⁻¹ ≤ Real.exp (4*t) := by
    calc
      _ = 1+t/(1-t) := by field_simp; ring
      _ ≤ 1+4*t := by
        refine add_le_add le_rfl ((div_le_iff₀ hden).mpr ?_)
        nlinarith only [mul_le_mul_of_nonneg_left ht ht0]
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (4*t)
  calc
    _ ≤ ∑ e ∈ range (N+1), ((e+k).choose k : ℝ)*t^e := by
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0 _)
      rw [← hcoe]
      have h := fouvryTau_pow_le 2 K (pow_ne_zero e hp.ne_zero)
      rw [fouvryTau_two] at h
      exact_mod_cast h
    _ ≤ ∑' e : ℕ, ((e+k).choose k : ℝ)*t^e :=
      hs.summable.sum_le_tsum _ (fun e _ => by positivity)
    _ = ((1-t)⁻¹)^(k+1) := by rw [hs.tsum_eq, one_div, inv_pow]
    _ ≤ (Real.exp (4*t))^(k+1) := pow_le_pow_left₀ (inv_nonneg.mpr hden.le) hInv _
    _ = _ := by
      rw [← Real.exp_nat_mul, hk, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      ring

private theorem rankinEuler_ratio_le (p : ℕ) (hp : p.Prime)
    {z : ℝ} (hpz : (p : ℝ) ≤ z) (hlog : 2 ≤ Real.log z) :
    (p : ℝ)^(1/Real.log z-1) ≤ 3/4 ∧
      (p : ℝ)^(1/Real.log z-1) ≤ Real.exp 1/(p : ℝ) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hlog0 : 0 < Real.log z := by linarith
  have hhalf : 1/Real.log z ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ hlog0).mpr
    linarith
  constructor
  · have hPower : (p : ℝ)^(1/Real.log z-1) ≤ (p : ℝ)^(-(1/2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    refine hPower.trans ?_
    rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, ← one_div]
    have hRoot : (4/3 : ℝ) ≤ Real.sqrt p :=
      (Real.le_sqrt (by norm_num) hp0.le).mpr (by linarith)
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hp0)).mpr (by linarith)
  · have hVal : (p : ℝ)^(1/Real.log z) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      rw [mul_one_div]
      exact (div_le_one hlog0).mpr (Real.log_le_log hp0 hpz)
    rw [Real.rpow_sub hp0, Real.rpow_one]
    exact div_le_div_of_nonneg_right hVal hp0.le

private theorem rankinEuler_local_log_bound (K N p : ℕ) (hp : p.Prime)
    {z : ℝ} (hpz : (p : ℝ) ≤ z) (hlog : 2 ≤ Real.log z) :
    (∑ e ∈ range (N+1), τ (p^e)^K * ((p : ℝ)^(1/Real.log z-1))^e) ≤
      Real.exp ((4*(2 : ℝ)^K*Real.exp 1)*(p : ℝ)⁻¹) := by
  obtain ⟨hThree, hE⟩ := rankinEuler_ratio_le p hp hpz hlog
  refine (rankinEuler_local_generating_le K N p hp (by positivity) hThree).trans ?_
  apply Real.exp_le_exp.mpr
  rw [← div_eq_mul_inv, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

private theorem rankinEuler_eventually_prime_harmonic_le_logLog :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ P : Finset ℕ,
      P ⊆ primesUpTo ⌊x⌋₊ → (∑ p ∈ P, (p : ℝ)⁻¹) ≤ C * Real.log (Real.log x) := by
  obtain ⟨C, hC, hmertens⟩ := mertensSecond_eventually
  refine ⟨1 + |mertensSecondConstant| + C, by positivity, ?_⟩
  filter_upwards [hmertens, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1]
    with x hM hlog hloglog
  intro P hP
  have hsmall : C / Real.log x ≤ C := div_le_self hC.le hlog
  have hc : mertensSecondConstant ≤ |mertensSecondConstant| := le_abs_self _
  have htop := (abs_le.mp hM).2
  have hsubset : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ primeReciprocalSum ⌊x⌋₊ := by
    simp only [primeReciprocalSum, one_div]
    apply Finset.sum_le_sum_of_subset_of_nonneg hP
    intro p _ _
    exact inv_nonneg.mpr (Nat.cast_nonneg p)
  change 1 ≤ Real.log (Real.log x) at hloglog
  calc
    _ ≤ primeReciprocalSum ⌊x⌋₊ := hsubset
    _ ≤ Real.log (Real.log x) + |mertensSecondConstant| + C := by linarith
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hloglog (abs_nonneg mertensSecondConstant),
        mul_le_mul_of_nonneg_left hloglog hC.le]

/-- The tilted smooth sum is bounded by the reciprocal-prime exponential
on the same smoothness cutoff. -/
theorem smoothTailRankin_tiltedSmooth_exp_le (K N : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hlog : 2 ≤ Real.log z) :
    (∑ s ∈ (Ioc 0 N).filter (IsSmooth z),
      τ s^K * (s : ℝ)^(1/Real.log z)/(s : ℝ)) ≤
        Real.exp ((4*(2 : ℝ)^K*Real.exp 1) *
          ∑ p ∈ (Ioc 0 ⌊z⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) := by
  let P := (Ioc 0 ⌊z⌋₊).filter Nat.Prime
  refine (smoothTailRankin_euler_le K N z (1/Real.log z)).trans ?_
  calc
    _ ≤ ∏ p ∈ P, Real.exp ((4*(2 : ℝ)^K*Real.exp 1)*(p : ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · exact fun p _ => sum_nonneg (fun e _ => by positivity)
      · intro p hp
        obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
        have hpz := (Nat.cast_le.mpr (mem_Ioc.mp hpI).2).trans (Nat.floor_le hz)
        exact rankinEuler_local_log_bound K N p hpPrime hpz hlog
    _ = _ := by rw [mul_sum, Real.exp_sum]

private theorem rankinEuler_logZ_lower (x : ℝ) (hx0 : 0 < x) (hL0 : 0 < Real.log x)
    (hW : 48 ≤ Real.log (Real.log x)) :
    2 ≤ Real.log (x^(1/(Real.log (Real.log x))^3)) := by
  let w := Real.log (Real.log x)
  have hw0 : 0 < w := by linarith
  have h := Real.pow_div_factorial_le_exp w hw0.le 4
  have he : Real.exp w = Real.log x := Real.exp_log hL0
  have h24 : (((4:ℕ).factorial) : ℝ) = 24 := by norm_num [Nat.factorial_succ]
  rw [he, h24] at h
  rw [Real.log_rpow hx0]
  change 2 ≤ (1/w^3)*Real.log x
  rw [mul_comm, mul_one_div]
  apply (le_div_iff₀ (pow_pos hw0 3)).mpr
  calc
    _ = (48*w^3)/24 := by ring
    _ ≤ (w*w^3)/24 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hW (pow_nonneg hw0.le 3)) (by norm_num)
    _ = w^4/24 := by ring
    _ ≤ _ := h

/-- For the literal smooth part at the two manuscript cutoffs, the
positive modulus sum has arbitrary logarithmic saving. -/
theorem eventually_smoothTailRankin_log_saving (K A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      let z := x^(1/(Real.log (Real.log x))^3)
      let y := x^(1/Real.log (Real.log x))
      (∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => y < (smoothPart z n : ℝ)),
        τ n^K/(n : ℝ)) ≤ C/(Real.log x)^A := by
  obtain ⟨Cp, hCp, hPrime⟩ := rankinEuler_eventually_prime_harmonic_le_logLog
  let k : ℕ := (2:ℕ)^K
  let D : ℝ := 4*(2:ℝ)^K*Real.exp 1
  let G := D*Cp
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hG : 0 ≤ G := mul_nonneg hD hCp.le
  refine ⟨(2:ℝ)^k, by positivity, ?_⟩
  filter_upwards [hPrime, eventually_ge_atTop (Real.exp (Real.exp 1) + 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (max 48 (G + (k : ℝ) + (A : ℝ)))] with x hP hx hW
  let L := Real.log x
  let w := Real.log L
  let z := x^(1/w^3)
  let y := x^(1/w)
  let N := ⌊x⌋₊
  let P := (Ioc 0 ⌊z⌋₊).filter Nat.Prime
  let S := ∑ s ∈ (Ioc 0 N).filter (IsSmooth z), τ s^K*(s : ℝ)^(1/Real.log z)/(s : ℝ)
  let H := ∑ r ∈ Ioc 0 N, τ r^K/(r : ℝ)
  have hxbig : Real.exp (Real.exp 1) < x := by linarith
  have hx1 : 1 ≤ x := by
    have h := Real.exp_pos (Real.exp 1)
    linarith
  have hx0 := zero_lt_one.trans_le hx1
  have hLbig : Real.exp 1 < L := by
    simpa only [L, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hxbig
  have hL0 : 0 < L := (Real.exp_pos _).trans hLbig
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hLbig.le
  have hw48 : 48 ≤ w := (le_max_left _ _).trans hW
  have hw : 0 ≤ w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hw3 : 1 ≤ w^3 := one_le_pow₀ hw1
  have hz0 : 0 < z := Real.rpow_pos_of_pos hx0 _
  have hzlog : 2 ≤ Real.log z := rankinEuler_logZ_lower x hx0 hL0 hw48
  have hzle : z ≤ x := by
    calc
      _ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1
        ((div_le_one (zero_lt_one.trans_le hw3)).mpr hw3)
      _ = _ := Real.rpow_one x
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hAlpha : 0 ≤ 1/Real.log z := one_div_nonneg.mpr (by linarith)
  have hPsub : P ⊆ AnalyticNumberTheory.Mertens.primesUpTo N := by
    intro p hp
    obtain ⟨hpI, hpPrime⟩ := mem_filter.mp hp
    exact AnalyticNumberTheory.Mertens.mem_primesUpTo.mpr ⟨hpPrime,
      Nat.le_floor (((Nat.cast_le.mpr (mem_Ioc.mp hpI).2).trans
        (Nat.floor_le hz0.le)).trans hzle)⟩
  have hPrimeBound : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ Cp*w := hP P hPsub
  have hS : S ≤ Real.exp (G*w) := by
    refine (smoothTailRankin_tiltedSmooth_exp_le K N hz0.le hzlog).trans ?_
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hPrimeBound hD).trans_eq (by dsimp only [G]; ring)
  have hNnat : 1 ≤ N := Nat.le_floor (by simpa only [Nat.cast_one] using hx1)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hNnat
  have hNle : (N:ℝ) ≤ x := Nat.floor_le hx0.le
  have hNlog : Real.log (N:ℝ) ≤ L := Real.log_le_log (zero_lt_one.trans_le hN1) hNle
  have hH : H ≤ (2*L)^k := by
    refine (smoothTailRankin_harmonic_le K N).trans ?_
    exact pow_le_pow_left₀ (by have := Real.log_nonneg hN1; positivity)
      (by linarith) k
  have hRankin : y^(-(1/Real.log z)) = Real.exp (-(w^2)) :=
    smoothTailRankin_original_multiplier x hxbig
  have hEnd : -(w^2)+G*w+(k:ℝ)*w ≤ -((A:ℝ)*w) := by
    have hh : G+(k:ℝ)+(A:ℝ) ≤ w := (le_max_right _ _).trans hW
    nlinarith only [mul_le_mul_of_nonneg_right hh hw]
  have hH0 : 0 ≤ H := sum_nonneg (fun _ _ => by positivity)
  change (∑ n ∈ (Ioc 0 N).filter (fun n : ℕ => y < (smoothPart z n : ℝ)),
    τ n^K/(n : ℝ)) ≤ (2:ℝ)^k/L^A
  refine (smoothTailRankin_finite K N hy0 hAlpha).trans ?_
  change y^(-(1/Real.log z))*S*H ≤ _
  calc
    _ ≤ Real.exp (-(w^2))*Real.exp (G*w)*(2*L)^k := by
      rw [hRankin]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le) hH hH0
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = (2:ℝ)^k*Real.exp (-(w^2)+G*w+(k:ℝ)*w) := by
      rw [mul_pow, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
        show Real.exp w = L from Real.exp_log hL0]
      ring
    _ ≤ (2:ℝ)^k*Real.exp (-((A:ℝ)*w)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hEnd) (by positivity)
    _ = _ := by
      rw [Real.exp_neg, Real.exp_nat_mul, show Real.exp w = L from Real.exp_log hL0,
        div_eq_mul_inv]

end

end ImbalancedChen.Part3.M001
