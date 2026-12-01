import ImbalancedChen.P3BM001DyadicOwnership

/-!
# Finite geometry of the actual occupied Lambda blocks

Nonzero literal Lambda coefficients supply their original smooth/rough
factors and physical modulus supports. These witnesses bound the dyadic
scales by the actual smooth truncation and the original Q2,Q3 lengths.
The first-modulus carrier is the literal support of the smooth majorant.
All bounds below are finite arithmetic consequences of these carriers.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section
open Classical Finset
open scoped BigOperators

/-- A nonzero signed Lambda has an occupied original factor tuple. -/
theorem literalLambda_nonzero_factors (a : MediumAtom)
    (Is It Iu Iv : Finset ℕ) (d r : ℕ)
    (h : literalLambda a Is It Iu Iv d r ≠ 0) :
    ∃ p ∈ d.divisorsAntidiagonal, ∃ w ∈ r.divisorsAntidiagonal,
      p.1 ∈ Is ∧ p.2 ∈ It ∧ w.1 ∈ Iu ∧ w.2 ∈ Iv ∧
        w.1 * p.1 ∈ factorCarrier a.Q2 ∧
        w.2 * p.2 ∈ factorCarrier a.Q3 := by
  by_contra hnone
  apply h
  unfold literalLambda
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro w hw
  split_ifs with hmem
  · exact False.elim (hnone ⟨p, hp, w, hw, hmem⟩)
  · rfl

theorem dyadicCarrier_real_bounds {j n : ℕ} (hn : n ∈ dyadicCarrier j) :
    (2 : ℝ) ^ j ≤ (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) ^ (j + 1) := by
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

theorem dyadicCarrier_subset (j : ℕ) :
    dyadicCarrier j ⊆ Icc 1 (Nat.floor (2 * (2 : ℝ) ^ j)) := by
  intro n hn
  refine mem_Icc.mpr ⟨dyadicCarrier_pos hn, Nat.le_floor ?_⟩
  calc
    (n : ℝ) ≤ (2 : ℝ) ^ (j + 1) := (dyadicCarrier_real_bounds hn).2.le
    _ = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring

/-- Occupancy proves the two scale caps from the actual original supports. -/
theorem actualBlock_scale_bounds (a : MediumAtom) (z y : ℝ) (j k : ℕ)
    (hQ2 : 1 ≤ a.Q2) (hQ3 : 1 ≤ a.Q3)
    (hocc : ∃ d ∈ dyadicCarrier j, ∃ r ∈ dyadicCarrier k,
      literalLambda a (actualSmoothSupport z y a.Q2) (actualSmoothSupport z y a.Q3)
        (actualRoughSupport z a.Q2) (actualRoughSupport z a.Q3) d r ≠ 0) :
    (2 : ℝ) ^ j ≤ y ^ 2 ∧ (2 : ℝ) ^ k ≤ 4 * a.Q2 * a.Q3 := by
  obtain ⟨d, hd, r, hr, hΛ⟩ := hocc
  obtain ⟨⟨s, t⟩, hst, ⟨u, v⟩, huv, hs, ht, _hu, _hv, hq2, hq3⟩ :=
    literalLambda_nonzero_factors a _ _ _ _ d r hΛ
  have hdprod : s * t = d := (Nat.mem_divisorsAntidiagonal.mp hst).1
  have hrprod : u * v = r := (Nat.mem_divisorsAntidiagonal.mp huv).1
  have hsy : (s : ℝ) ≤ y := (mem_filter.mp hs).2.2
  have hty : (t : ℝ) ≤ y := (mem_filter.mp ht).2.2
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast (actualSmoothSupport_isSmooth z y a.Q2 hs).1
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (actualSmoothSupport_isSmooth z y a.Q3 ht).1
  have hy : 0 ≤ y := (Nat.cast_nonneg s).trans hsy
  have hdle : (d : ℝ) ≤ y ^ 2 := by
    calc
      (d : ℝ) = (s : ℝ) * t := by exact_mod_cast hdprod.symm
      _ ≤ y * y := mul_le_mul hsy hty (Nat.cast_nonneg t) hy
      _ = y ^ 2 := by ring
  have hq2hi : (u : ℝ) * s ≤ 2 * a.Q2 := by
    calc
      (u : ℝ) * s = ((u * s : ℕ) : ℝ) := by simp only [Nat.cast_mul]
      _ ≤ (Nat.floor (2 * a.Q2) : ℝ) := by exact_mod_cast (mem_Icc.mp hq2).2
      _ ≤ 2 * a.Q2 := Nat.floor_le (by linarith)
  have hq3hi : (v : ℝ) * t ≤ 2 * a.Q3 := by
    calc
      (v : ℝ) * t = ((v * t : ℕ) : ℝ) := by simp only [Nat.cast_mul]
      _ ≤ (Nat.floor (2 * a.Q3) : ℝ) := by exact_mod_cast (mem_Icc.mp hq3).2
      _ ≤ 2 * a.Q3 := Nat.floor_le (by linarith)
  have huQ : (u : ℝ) ≤ 2 * a.Q2 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg u) hs1).trans hq2hi
  have hvQ : (v : ℝ) ≤ 2 * a.Q3 :=
    (le_mul_of_one_le_right (Nat.cast_nonneg v) ht1).trans hq3hi
  have hrle : (r : ℝ) ≤ 4 * a.Q2 * a.Q3 := by
    calc
      (r : ℝ) = (u : ℝ) * v := by exact_mod_cast hrprod.symm
      _ ≤ (2 * a.Q2) * (2 * a.Q3) :=
        mul_le_mul huQ hvQ (Nat.cast_nonneg v) (by linarith)
      _ = 4 * a.Q2 * a.Q3 := by ring
  exact ⟨(dyadicCarrier_real_bounds hd).1.trans hdle,
    (dyadicCarrier_real_bounds hr).1.trans hrle⟩

/-- The original first-modulus smooth majorant is supported on [Q/2,5Q/2]. -/
def smoothMajorantCarrier (Q : ℝ) : Finset ℕ :=
  Icc (Nat.ceil (Q / 2)) (Nat.floor (5 * Q / 2))

theorem smoothMajorantCarrier_bounds {Q : ℝ} (hQ : 1 ≤ Q) {q : ℕ}
    (hq : q ∈ smoothMajorantCarrier Q) :
    Q / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 5 * Q / 2 := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hq
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  exact ⟨(Nat.le_ceil (Q / 2)).trans (Nat.cast_le.mpr hlo),
    (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))⟩

theorem smoothMajorantCarrier_pos {Q : ℝ} (hQ : 1 ≤ Q) {q : ℕ}
    (hq : q ∈ smoothMajorantCarrier Q) : 0 < q := by
  have hqlo := (smoothMajorantCarrier_bounds hQ hq).1
  have hqpos : (0 : ℝ) < q := by linarith
  exact_mod_cast hqpos

/-- The displayed q,d carriers meet the exact finite-level gate of BDH. -/
theorem smoothMajorant_dyadic_product_bounds {Q : ℝ} (hQ : 1 ≤ Q)
    {j q d : ℕ} (hq : q ∈ smoothMajorantCarrier Q) (hd : d ∈ dyadicCarrier j) :
    (Q * (2 : ℝ) ^ j) / 2 ≤ ((q * d : ℕ) : ℝ) ∧
      q * d ≤ Nat.floor (8 * (Q * (2 : ℝ) ^ j)) := by
  have hqb := smoothMajorantCarrier_bounds hQ hq
  have hdb := dyadicCarrier_real_bounds hd
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hY0 : 0 ≤ Q * (2 : ℝ) ^ j := by positivity
  have hlo : (Q * (2 : ℝ) ^ j) / 2 ≤ (q : ℝ) * d := by
    calc
      _ = (Q / 2) * (2 : ℝ) ^ j := by ring
      _ ≤ (q : ℝ) * d := mul_le_mul hqb.1 hdb.1 (by positivity) (Nat.cast_nonneg q)
  have hhi : (q : ℝ) * d ≤ 5 * (Q * (2 : ℝ) ^ j) := by
    calc
      _ ≤ (5 * Q / 2) * (2 : ℝ) ^ (j + 1) :=
        mul_le_mul hqb.2 hdb.2.le (Nat.cast_nonneg d) (by positivity)
      _ = 5 * (Q * (2 : ℝ) ^ j) := by rw [pow_succ]; ring
  refine ⟨by simpa only [Nat.cast_mul] using hlo, Nat.le_floor ?_⟩
  have h := hhi.trans (show 5 * (Q * (2 : ℝ) ^ j) ≤
    8 * (Q * (2 : ℝ) ^ j) by linarith only [hY0])
  simpa only [Nat.cast_mul] using h

end

end ImbalancedChen.Part3.M001
