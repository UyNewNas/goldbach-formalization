import ImbalancedChen.P5OriginalStartsSingletonMangoldtReduction

/-!
The actual smooth singleton has a one-bounded full von Mangoldt weight.
Its literal primitive discrepancy pays all three terms of coef:collision:
the progression count, the inclusive centre, and the coprime mean.
The zero arithmetic weight removes zero from the mean's source mass.
No prime-product or distribution estimate is assumed.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open scoped Classical BigOperators

/-- The full actual arithmetic weight, including primes and proper powers,
is nonnegative and one-bounded at every natural number. -/
theorem singletonSmoothMangoldtWeight_mem_Icc (kappa : ℝ) (N n : ℕ) :
    singletonSmoothMangoldtWeight kappa N n ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : IsPrimePow n
  · have hl : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast hp.one_lt)
    have hm0 : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl.le
    have hm1 : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
      (div_le_one hl).mpr ArithmeticFunction.vonMangoldt_le_log
    exact ⟨mul_nonneg (singletonSmoothProfile_bounds kappa N n).1 hm0,
      (mul_le_mul (singletonSmoothProfile_bounds kappa N n).2 hm1 hm0 zero_le_one).trans_eq
        (one_mul _)⟩
  · simp only [singletonSmoothMangoldtWeight,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp, zero_div, mul_zero,
      Set.mem_Icc]
    exact ⟨le_rfl, zero_le_one⟩

/-- The complete physical modulus remains in both denominators. The +1
retains an exact source product equal to N. This also covers q=0 using
the existing total definitions; applications use positive rough moduli. -/
theorem abs_singletonSmoothMangoldtDiscrepancy_le_collision_invoice
    (kappa : ℝ) (N q : ℕ) :
    |finitePrimitiveDiscrepancy (Finset.range (2 * N + 1))
      (singletonSmoothMangoldtWeight kappa N) N q| ≤
      2 * (N : ℝ) / (q : ℝ) + 1 + 2 * (N : ℝ) / (Nat.totient q : ℝ) := by
  let S := Finset.range (2 * N + 1)
  let w := singletonSmoothMangoldtWeight kappa N
  let J := S.filter (fun n => Nat.ModEq q n N)
  have hw (n : ℕ) : 0 ≤ w n ∧ w n ≤ 1 :=
    singletonSmoothMangoldtWeight_mem_Icc kappa N n
  have hw0 : w 0 = 0 := by
    simp [w, singletonSmoothMangoldtWeight]
  have hzero : 0 ∈ S := Finset.mem_range.mpr (by omega)
  have hcard : J.card ≤ 2 * N / q + 1 := by
    calc
      _ ≤ (Finset.range (2 * N / q + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun n : ℕ => n / q)
        · intro n hn
          have hnN : n ≤ 2 * N :=
            Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
          exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right hnN))
        · intro n hn m hm hnm
          have hnR : n % q = N % q := (Finset.mem_filter.mp hn).2
          have hmR : m % q = N % q := (Finset.mem_filter.mp hm).2
          change n / q = m / q at hnm
          calc
            n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
            _ = m % q + q * (m / q) := by rw [hnR, hmR, hnm]
            _ = m := Nat.mod_add_div m q
      _ = _ := Finset.card_range _
  have hAP : finiteCongruenceMass S w N q ≤ 2 * (N : ℝ) / (q : ℝ) + 1 := by
    calc
      _ ≤ ∑ _n ∈ J, (1 : ℝ) := Finset.sum_le_sum (fun n _ => (hw n).2)
      _ = (J.card : ℝ) := by simp
      _ ≤ ((2 * N / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      _ ≤ ((2 * N : ℕ) : ℝ) / (q : ℝ) + 1 :=
        add_le_add (Nat.cast_div_le (m := 2 * N) (n := q) (α := ℝ)) (le_refl 1)
      _ = _ := by push_cast; ring
  have hmass : finiteSourceMass S w ≤ 2 * (N : ℝ) := by
    have heq := Finset.sum_erase_add S w hzero
    rw [hw0, add_zero] at heq
    have hc : (S.erase 0).card = 2 * N := by
      rw [Finset.card_erase_of_mem hzero, Finset.card_range]
      omega
    change (∑ n ∈ S, w n) ≤ _
    rw [← heq]
    calc
      _ ≤ ∑ _n ∈ S.erase 0, (1 : ℝ) := Finset.sum_le_sum (fun n _ => (hw n).2)
      _ = 2 * (N : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc,
          Nat.cast_mul, Nat.cast_ofNat]
  have hmean : finiteCoprimeMass S w q / (Nat.totient q : ℝ) ≤
      2 * (N : ℝ) / (Nat.totient q : ℝ) :=
    div_le_div_of_nonneg_right
      ((finiteCoprimeMass_le_sourceMass S w q (fun n _ => (hw n).1)).trans hmass)
      (Nat.cast_nonneg _)
  have hAP0 : 0 ≤ finiteCongruenceMass S w N q :=
    finiteCongruenceMass_nonneg S w N q (fun n _ => (hw n).1)
  have hmean0 : 0 ≤ finiteCoprimeMass S w q / (Nat.totient q : ℝ) :=
    div_nonneg (finiteCoprimeMass_nonneg S w q (fun n _ => (hw n).1))
      (Nat.cast_nonneg _)
  change |finiteCongruenceMass S w N q -
    finiteCoprimeMass S w q / (Nat.totient q : ℝ)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [hAP, hmean, hAP0, hmean0]

end

end ImbalancedChen.P5OriginalStartsSmoothTail
