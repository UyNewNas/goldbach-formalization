import ImbalancedChen.Part3PrimeProductChartTransfer

/-!
# Positive divisor pairs on the original coordinate cap

The divisor fibres of the original coordinates are exactly the
independent selected-factor and complementary-product carriers, cut
by their original product cap.
-/

namespace ImbalancedChen.P3BBoundedDivisorFibres

noncomputable section
open scoped BigOperators Pointwise

def factorPairBank (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun d => d.1 * d.2 ≤ N)

def groupProduct (N : ℕ) (d : ℕ × ℕ) : Fin (N + 1) :=
  Fin.ofNat (N + 1) (d.1 * d.2)

theorem groupProduct_val {N : ℕ} {d : ℕ × ℕ} (hd : d ∈ factorPairBank N) :
    (groupProduct N d).val = d.1 * d.2 := by
  exact Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hd).2)

private theorem factorPairBank_fibre (N : ℕ) (n : Fin (N + 1)) :
    (factorPairBank N).filter (fun d => groupProduct N d = n) =
      n.val.divisorsAntidiagonal := by
  ext d
  constructor
  · intro hd'
    obtain ⟨hd, hprod⟩ := Finset.mem_filter.mp hd'
    have hprod' : d.1 * d.2 = n.val := (groupProduct_val hd).symm.trans (congrArg Fin.val hprod)
    obtain ⟨hleft, hright⟩ :=
      Finset.mem_product.mp (Finset.mem_filter.mp hd).1
    have hpos : 0 < d.1 * d.2 :=
      Nat.mul_pos (Finset.mem_Icc.mp hleft).1 (Finset.mem_Icc.mp hright).1
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨hprod', (hprod' ▸ hpos).ne'⟩
  · intro hd
    obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hpos : 0 < n.val := Nat.pos_of_ne_zero hn
    have hpl : 0 < d.1 := Nat.pos_of_ne_zero (by
      intro h
      apply hn
      simpa only [h, zero_mul] using hprod.symm)
    have hpr : 0 < d.2 := Nat.pos_of_ne_zero (by
      intro h
      apply hn
      simpa only [h, mul_zero] using hprod.symm)
    have hcap := Nat.le_of_lt_succ n.isLt
    have hd1 : d.1 ≤ N := (Nat.le_of_dvd hpos ⟨d.2, hprod.symm⟩).trans hcap
    have hd2 : d.2 ≤ N := (Nat.le_of_dvd hpos ⟨d.1, by rw [Nat.mul_comm]; exact hprod.symm⟩).trans hcap
    have hmem : d ∈ factorPairBank N := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpl, hd1⟩, Finset.mem_Icc.mpr ⟨hpr, hd2⟩⟩,
        by simpa only [hprod] using hcap⟩
    exact Finset.mem_filter.mpr ⟨hmem, Fin.ext ((groupProduct_val hmem).trans hprod)⟩

/-- Ordered divisor pairs are counted once, including equal factors,
with the original group coordinate available to the weight. -/
theorem sum_boundedDivisorFibres (N : ℕ) (W : Fin (N + 1) → ℕ × ℕ → ℂ) :
    (∑ n : Fin (N + 1), ∑ d ∈ n.val.divisorsAntidiagonal, W n d) =
      ∑ d ∈ factorPairBank N, W (groupProduct N d) d := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := factorPairBank N) (t := Finset.univ) (g := groupProduct N)
    (fun _ _ => Finset.mem_univ _) (fun d => W (groupProduct N d) d)]
  apply Finset.sum_congr rfl
  intro n _
  rw [← factorPairBank_fibre]
  apply Finset.sum_congr rfl
  intro d hd
  rw [(Finset.mem_filter.mp hd).2]

/-- Reindex both groups while preserving any weight which depends on
both original products and both selected/complementary factor pairs. -/
theorem sum_two_boundedDivisorFibres (N : ℕ)
    (W : Fin (N + 1) → Fin (N + 1) → (ℕ × ℕ) → (ℕ × ℕ) → ℂ) :
    (∑ n₀ : Fin (N + 1), ∑ n₁ : Fin (N + 1),
      ∑ d₀ ∈ n₀.val.divisorsAntidiagonal, ∑ d₁ ∈ n₁.val.divisorsAntidiagonal,
        W n₀ n₁ d₀ d₁) =
      ∑ d₀ ∈ factorPairBank N, ∑ d₁ ∈ factorPairBank N,
        W (groupProduct N d₀) (groupProduct N d₁) d₀ d₁ := by
  classical
  calc
    _ = ∑ n₀ : Fin (N + 1), ∑ d₀ ∈ n₀.val.divisorsAntidiagonal,
        ∑ n₁ : Fin (N + 1), ∑ d₁ ∈ n₁.val.divisorsAntidiagonal, W n₀ n₁ d₀ d₁ := by
      apply Finset.sum_congr rfl
      intro n₀ _
      exact Finset.sum_comm
    _ = ∑ n₀ : Fin (N + 1), ∑ d₀ ∈ n₀.val.divisorsAntidiagonal,
        ∑ d₁ ∈ factorPairBank N, W n₀ (groupProduct N d₁) d₀ d₁ := by
      apply Finset.sum_congr rfl
      intro n₀ _
      apply Finset.sum_congr rfl
      intro d₀ _
      exact sum_boundedDivisorFibres N (fun n₁ d₁ => W n₀ n₁ d₀ d₁)
    _ = _ := sum_boundedDivisorFibres N _

end
end ImbalancedChen.P3BBoundedDivisorFibres
