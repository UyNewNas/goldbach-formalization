import ImbalancedChen.P3BM001ActualSquareE2W4PoissonDecomposition
import ImbalancedChen.Part3CommonIntervalFourier

/-! The actual nonzero Poisson kernel partitioned into common signed dyadic intervals. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier CommonSmoothCutoff OriginalSmoothPoissonTail
open scoped BigOperators

private theorem sum_retained_nonzero_eq_sum_magnitudes (J : ℕ) (f : ℤ → ℂ) :
    (∑ m ∈ (f041RetainedPoissonFrequency J).erase 0, f m) =
      ∑ n ∈ Ioc 0 J, (f (n : ℤ) + f (-(n : ℤ))) := by
  let pos : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    exact_mod_cast h⟩
  let neg : ℕ ↪ ℤ := ⟨fun n => -(n : ℤ), by
    intro a b h
    exact_mod_cast neg_injective h⟩
  let U := Ioc 0 J
  have hd : Disjoint (U.map pos) (U.map neg) := by
    apply disjoint_left.mpr
    intro m hp hn
    obtain ⟨r, hr, hmr⟩ := mem_map.mp hp
    obtain ⟨s, hs, hms⟩ := mem_map.mp hn
    have hr0 := (mem_Ioc.mp hr).1
    have hs0 := (mem_Ioc.mp hs).1
    change (r : ℤ) = m at hmr
    change -(s : ℤ) = m at hms
    omega
  have hsplit : (f041RetainedPoissonFrequency J).erase 0 = U.map pos ∪ U.map neg := by
    ext m
    rw [mem_erase, f041_mem_retainedPoissonFrequency, mem_union, mem_map, mem_map]
    constructor
    · rintro ⟨hm0, hmJ⟩
      have hmU : m.natAbs ∈ U := mem_Ioc.mpr
        ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm0), hmJ⟩
      by_cases hm : 0 ≤ m
      · exact Or.inl ⟨m.natAbs, hmU, Int.natAbs_of_nonneg hm⟩
      · exact Or.inr ⟨m.natAbs, hmU, (Int.eq_neg_natAbs_of_nonpos (by omega)).symm⟩
    · rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩)
      · obtain ⟨hn0, hnJ⟩ := mem_Ioc.mp hn
        change (n : ℤ) = m at h
        subst m
        exact ⟨by omega, by simpa using hnJ⟩
      · obtain ⟨hn0, hnJ⟩ := mem_Ioc.mp hn
        change -(n : ℤ) = m at h
        subst m
        exact ⟨by omega, by simpa using hnJ⟩
  rw [hsplit, sum_union hd, sum_map, sum_map, ← sum_add_distrib]
  rfl

private theorem sum_magnitudes_eq_sum_common_blocks (J : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 J, f n) =
      ∑ j ∈ range (Nat.log 2 J + 1), ∑ n ∈ commonBlock J j, f n := by
  have hmaps : ∀ n ∈ Ioc 0 J, Nat.log 2 n ∈ range (Nat.log 2 J + 1) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Ioc.mp hn).2))
  have hfibre (j : ℕ) : (Ioc 0 J).filter (fun n => Nat.log 2 n = j) = commonBlock J j := by
    ext n
    rw [mem_filter, mem_Ioc, commonBlock, mem_Ico, lt_min_iff]
    constructor
    · rintro ⟨⟨hn0, hnJ⟩, hj⟩
      have hlo := Nat.pow_log_le_self 2 hn0.ne'
      have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n
      rw [hj] at hlo hhi
      exact ⟨hlo, hhi, Nat.lt_succ_of_le hnJ⟩
    · rintro ⟨hlo, hhi, hnJ⟩
      exact ⟨⟨(pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hlo, Nat.le_of_lt_succ hnJ⟩,
        Nat.log_eq_of_pow_le_of_lt_pow hlo hhi⟩
  simpa only [hfibre] using (sum_fiberwise_of_maps_to hmaps f).symm

/-- The original complete sums on one signed frequency interval. Its positive
magnitudes depend only on the common cutoff and the dyadic index. -/
def f041BetaKernelSignedPoissonBlock (a : MediumAtom) (p : F041W4Block)
    (q : F041BetaKey) (X : ℝ) (j : ℕ) (negative : Bool) : ℂ :=
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  ∑ c ∈ smoothMajorantCarrier C,
    if q.2.Coprime c then (scaledDyadicCutoff C c : ℂ) *
      ∑ n ∈ commonBlock (f041CommonPoissonCutoff D C X) j,
        frequency D c a.residue q.1 (q.2 : ℤ) (if negative then -(n : ℤ) else (n : ℤ))
    else 0

/-- Both signs of the actual nonzero Poisson remainder are exhausted once.
In particular an empty cutoff gives only empty blocks. -/
theorem f041BetaKernelCommonNonzeroPoisson_eq_sum_signed_dyadic
    (a : MediumAtom) (p : F041W4Block) (q : F041BetaKey) (X : ℝ) :
    let J := f041CommonPoissonCutoff ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2.1) X
    f041BetaKernelCommonNonzeroPoisson a p q X =
      ∑ j ∈ range (Nat.log 2 J + 1), (f041BetaKernelSignedPoissonBlock a p q X j false +
        f041BetaKernelSignedPoissonBlock a p q X j true) := by
  intro J
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  let F (c : ℕ) (m : ℤ) := frequency D c a.residue q.1 (q.2 : ℤ) m
  let row (j c : ℕ) := if q.2.Coprime c then (scaledDyadicCutoff C c : ℂ) *
    ∑ n ∈ commonBlock J j, (F c (n : ℤ) + F c (-(n : ℤ))) else 0
  change (∑ c ∈ smoothMajorantCarrier C, if q.2.Coprime c then
    (scaledDyadicCutoff C c : ℂ) * ∑ m ∈ (f041RetainedPoissonFrequency J).erase 0, F c m
    else 0) = _
  calc
    _ = ∑ c ∈ smoothMajorantCarrier C, ∑ j ∈ range (Nat.log 2 J + 1), row j c := by
      apply sum_congr rfl
      intro c _
      by_cases hc : q.2.Coprime c
      · simp only [row, if_pos hc, sum_retained_nonzero_eq_sum_magnitudes,
          sum_magnitudes_eq_sum_common_blocks, mul_sum]
      · simp [row, hc]
    _ = ∑ j ∈ range (Nat.log 2 J + 1), ∑ c ∈ smoothMajorantCarrier C, row j c := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp only [f041BetaKernelSignedPoissonBlock, Bool.false_eq_true, if_false, if_true,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      by_cases hc : q.2.Coprime c
      · simp only [row, F, D, C, J, if_pos hc, sum_add_distrib, mul_add]
      · simp [row, hc]

/-- Every occupied interval has the physical normalized Fourier scale `P*D/C`
inside the same allowance used to truncate the actual kernel. -/
theorem f041_occupied_commonPoissonBlock_scale (p : F041W4Block) {X : ℝ} (hX : 0 ≤ X)
    (j : ℕ) (hj : (commonBlock
      (f041CommonPoissonCutoff ((2 : ℝ) ^ p.1) ((2 : ℝ) ^ p.2.1) X) j).Nonempty) :
    0 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j * (2 : ℝ) ^ p.1 / (2 : ℝ) ^ p.2.1 ≤ X := by
  let D : ℝ := 2 ^ p.1
  let C : ℝ := 2 ^ p.2.1
  let J := f041CommonPoissonCutoff D C X
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨n, hn⟩ := hj
  have hn' : n ∈ Ico (2 ^ j) (min (2 ^ (j + 1)) (J + 1)) := hn
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn'
  have hPJ : (2 : ℝ) ^ j ≤ (J : ℝ) := by
    exact_mod_cast hlo.trans (Nat.le_of_lt_succ ((lt_min_iff.mp hhi).2))
  have hP := hPJ.trans (Nat.floor_le (mul_nonneg (div_nonneg hC.le hD.le) hX))
  refine ⟨by positivity, ?_⟩
  change (2 : ℝ) ^ j * D / C ≤ X
  calc
    _ ≤ ((C / D) * X) * D / C :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hP hD.le) hC.le
    _ = _ := by field_simp [hD.ne', hC.ne']

end
end ImbalancedChen.Part3.M001
