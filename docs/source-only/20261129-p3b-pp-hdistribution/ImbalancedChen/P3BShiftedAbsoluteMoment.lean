import ImbalancedChen.Part3ProperPowerLogSaving

/-!
# The true off-diagonal distance moment

The two sides of the physical target give injective distance maps on
their own carriers. This preserves the excluded diagonal and avoids an
independent shifted-interval estimate for the absolute Fourier envelope.
-/

namespace ImbalancedChen.P3BShiftedAbsoluteMoment

noncomputable section
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem sum_dist_le_two_unshifted (B : Finset ℕ) (N Y : ℕ) (f : ℕ → ℝ)
    (hF : ∀ d, 0 ≤ f d) (hCap : ∀ m ∈ B, Nat.dist m N ≤ Y) :
    (∑ m ∈ B.erase N, f (Nat.dist m N)) ≤
      2 * ∑ d ∈ Finset.Icc 1 Y, f d := by
  let S := B.erase N
  let L := S.filter (fun m => m < N)
  let R := S.filter (fun m => ¬m < N)
  have hLeftInj : Set.InjOn (fun m => Nat.dist m N) (↑L) := by
    intro m hm n hn h
    have hmN := (Finset.mem_filter.mp hm).2
    have hnN := (Finset.mem_filter.mp hn).2
    change m - N + (N - m) = n - N + (N - n) at h
    omega
  have hRightInj : Set.InjOn (fun m => Nat.dist m N) (↑R) := by
    intro m hm n hn h
    have hmN := (Finset.mem_filter.mp hm).2
    have hnN := (Finset.mem_filter.mp hn).2
    change m - N + (N - m) = n - N + (N - n) at h
    omega
  have hSide (T : Finset ℕ) (hT : T ⊆ S)
      (hInj : Set.InjOn (fun m => Nat.dist m N) (↑T)) :
      (∑ m ∈ T, f (Nat.dist m N)) ≤ ∑ d ∈ Finset.Icc 1 Y, f d := by
    have hImage : (∑ d ∈ T.image (fun m => Nat.dist m N), f d) =
        ∑ m ∈ T, f (Nat.dist m N) := Finset.sum_image hInj
    rw [← hImage]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => hF d)
    intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hne, hB⟩ := Finset.mem_erase.mp (hT hm)
    exact Finset.mem_Icc.mpr ⟨Nat.dist_pos_of_ne hne, hCap m hB⟩
  have hSplit :
      (∑ m ∈ L, f (Nat.dist m N)) + (∑ m ∈ R, f (Nat.dist m N)) =
        ∑ m ∈ S, f (Nat.dist m N) :=
    Finset.sum_filter_add_sum_filter_not S (fun m => m < N) _
  change (∑ m ∈ S, f (Nat.dist m N)) ≤ _
  rw [← hSplit]
  calc
    _ ≤ (∑ d ∈ Finset.Icc 1 Y, f d) + ∑ d ∈ Finset.Icc 1 Y, f d :=
      add_le_add (hSide L (Finset.filter_subset _ _) hLeftInj)
        (hSide R (Finset.filter_subset _ _) hRightInj)
    _ = _ := by ring

/-- The shifted divisor-power mean on the literal off-diagonal carrier. -/
theorem sum_dist_divisor_pow_le (B : Finset ℕ) (N Y r : ℕ) (hY : 1 ≤ Y)
    (hCap : ∀ m ∈ B, Nat.dist m N ≤ Y) :
    (∑ m ∈ B.erase N, ((Nat.dist m N).divisors.card : ℝ)^r) ≤
      2 * ((Y : ℝ) * (1 + Real.log (Y : ℝ)) ^ (2^r - 1)) := by
  have hIcc : Finset.Icc 1 Y = Finset.Ioc 0 Y := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  refine (sum_dist_le_two_unshifted B N Y
    (fun d => (d.divisors.card : ℝ)^r) (fun d => by positivity) hCap).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [hIcc]
  simpa only [Nat.floor_natCast, fouvryTau_two] using
    sum_fouvryTau_pow_le_real (k := 2) (by norm_num) r
      (show (1 : ℝ) ≤ (Y : ℝ) by exact_mod_cast hY)

end
end ImbalancedChen.P3BShiftedAbsoluteMoment
