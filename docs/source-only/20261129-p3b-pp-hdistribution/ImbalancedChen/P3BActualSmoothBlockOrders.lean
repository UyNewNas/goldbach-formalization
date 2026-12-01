import ImbalancedChen.P3BActualSmoothProjectedOrderWords
import ImbalancedChen.P5ActualHBMediumBranchPartition

/-!
# Fixed occurrence banks for the actual projected orders

The two banks are fixed from the prime-coordinate cap before summing the
complete-product fibres. Concatenation determines the first medium
occurrence without changing either original group product.
-/

namespace ImbalancedChen.P3BActualSmoothBlockOrders

noncomputable section
open scoped BigOperators Pointwise
open Part3
open P5Z.LiteralHeathBrownOccurrenceWords P5Z.ActualRoughHeathBrownWords
open P5Z.HBRightClosedDyadicRoles P5Z.ActualHBDyadicOccurrenceFamily
open P5Z.ActualHBMediumBranchPartition
open P3BActualSmoothChartPartition P3BActualSmoothRoughCutoff P3BActualSmoothProjectedCharts
open P3BActualSmoothProjectedOrderWords

def blockPairBank (N : ℕ) (order : Fin 2 → Fin 3) : Finset (List Block × List Block) :=
  blockWords N (2 * ((order 0).val + 1)) ×ˢ blockWords N (2 * ((order 1).val + 1))

private def blockOrderQuotient (z y : ℝ) (order : Fin 3) (n : ℕ) (bs : List Block) : ℂ :=
  (((-1 : ℝ) ^ order.val * (Nat.choose 3 (order.val + 1) : ℝ) : ℝ) : ℂ) *
    blockCoefficient z y order.val n bs / (Real.log n : ℂ)

/-- Both original real cutoffs and logarithmic denominators are evaluated
at their own group coordinates. -/
def blockPairWeight (K : ℕ) (b kappa width : ℝ) (N : ℕ)
    (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    (t : Fin 2 → Fin (N + 1)) : ℂ :=
  let z := chartRoughness K j
  let y (i : Fin 2) : ℝ := (2 * (2 : ℝ) ^ j i) ^ (1 / 3 : ℝ)
  (chartWeight b kappa width N j t : ℂ) *
    (blockOrderQuotient z (y 0) (order 0) (t 0).val pair.1 *
      blockOrderQuotient z (y 1) (order 1) (t 1).val pair.2)

def blockPairMass (K : ℕ) (b kappa width : ℝ) (N : ℕ)
    (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block) : ℕ → ℂ :=
  finiteProductMass Finset.univ labelledProduct (blockPairWeight K b kappa width N j order pair)

private theorem roughOrderWordSum_div_eq_fixedBank
    (z y : ℝ) (order : Fin 3) {n P : ℕ} (hn : n ≤ P) :
    roughOrderWordSum z y order n / (Real.log n : ℂ) =
      ∑ bs ∈ blockWords P (2 * (order.val + 1)), blockOrderQuotient z y order n bs := by
  have hTerm :
      (∑ ps ∈ factorTuples (2 * (order.val + 1)) n, roughTupleWeight z y (roles order.val) ps) =
        ∑ bs ∈ blockWords P (2 * (order.val + 1)), blockCoefficient z y order.val n bs := by
    calc
      _ = ∑ ps ∈ factorTuples (2 * (order.val + 1)) n,
          ∑ bs ∈ blockWords P (2 * (order.val + 1)), assignedWeight z y (roles order.val) bs ps := by
        apply Finset.sum_congr rfl
        intro ps hps
        have hbound p (hp : p ∈ ps) : 0 < p ∧ p ≤ P :=
          let h := actual_factor_bound hps hp
          ⟨h.1, h.2.trans hn⟩
        simpa only [roles_length] using (occurrence_reconstruct P z y (roles order.val) ps hbound).symm
      _ = _ := Finset.sum_comm
  unfold roughOrderWordSum blockOrderQuotient
  rw [hTerm, Finset.mul_sum, Finset.sum_div]

/-- The individual projected order agrees coefficient by coefficient
with the fixed pair bank, even when two occurrences or products coincide. -/
theorem projectedChartOrderMass_eq_sum_fixedBlocks
    (K : ℕ) (b kappa width : ℝ) (N m : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) :
    labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
        (projectedChartWeight K b kappa width N j) order m =
      ∑ pair ∈ blockPairBank N order, blockPairMass K b kappa width N j order pair m := by
  classical
  rw [projectedChartOrderMass_eq_sum_rough_order_words]
  simp only [blockPairMass, finiteProductMass]
  rw [Finset.sum_comm (s := blockPairBank N order)]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : labelledProduct t = m
  · simp only [if_pos ht, Fin.prod_univ_two]
    rw [roughOrderWordSum_div_eq_fixedBank _ _ _ (Nat.le_of_lt_succ (t 0).isLt),
      roughOrderWordSum_div_eq_fixedBank _ _ _ (Nat.le_of_lt_succ (t 1).isLt),
      Finset.sum_mul]
    simp only [blockPairBank, Finset.sum_product, Finset.mul_sum, blockPairWeight]
  · simp only [if_neg ht, Finset.sum_const_zero]

theorem blockPairBank_card_le (N : ℕ) (order : Fin 2 → Fin 3) :
    (blockPairBank N order).card ≤ (Nat.log2 (N - 1) + 2) ^ 12 := by
  have h (i : Fin 2) : (order i).val ∈ Finset.range 3 :=
    Finset.mem_range.mpr (order i).isLt
  unfold blockPairBank
  rw [Finset.card_product]
  calc
    _ ≤ (Nat.log2 (N - 1) + 2)^6 * (Nat.log2 (N - 1) + 2)^6 :=
      Nat.mul_le_mul (actual_family_card_le_six N (h 0)) (actual_family_card_le_six N (h 1))
    _ = _ := by rw [← pow_add]

theorem blockPairBank_card_le_log {N : ℕ} (hlog : 1 ≤ Real.log (N : ℝ))
    (order : Fin 2 → Fin 3) :
    ((blockPairBank N order).card : ℝ) ≤
      (1 / Real.log 2 + 2)^12 * Real.log (N : ℝ)^12 := by
  have hNat : Nat.log2 (N - 1) ≤ Nat.log2 N := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.sub_le _ _)
  have hNatReal : (Nat.log2 (N - 1) : ℝ) ≤ (Nat.log2 N : ℝ) := by exact_mod_cast hNat
  have hlog2 : (Nat.log2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    simpa only [Real.logb] using Real.log2_le_logb N
  have hbase : ((Nat.log2 (N - 1) + 2 : ℕ) : ℝ) ≤
      (1 / Real.log 2 + 2) * Real.log (N : ℝ) := by
    calc
      _ = (Nat.log2 (N - 1) : ℝ) + 2 := by push_cast; rfl
      _ ≤ Real.log (N : ℝ) / Real.log 2 + 2 * Real.log (N : ℝ) :=
        add_le_add (hNatReal.trans hlog2) (by linarith only [hlog])
      _ = _ := by ring
  have hcard : ((blockPairBank N order).card : ℝ) ≤
      ((Nat.log2 (N - 1) + 2 : ℕ) : ℝ)^12 := by exact_mod_cast blockPairBank_card_le N order
  rw [← mul_pow]
  exact hcard.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 12)

/-- Finite regrouping before the analytic charge. Every term retains
the same physical carrier, shift, signed coefficients and primitive mean. -/
theorem projectedChartSignedError_eq_sum_fixedBlocks
    (K : ℕ) (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (B Q : Finset ℕ) (rho : ℕ → ℂ) :
    finiteProductSignedError B Q N rho
        (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
          (projectedChartWeight K b kappa width N j) order) =
      ∑ pair ∈ blockPairBank N order,
        finiteProductSignedError B Q N rho (blockPairMass K b kappa width N j order pair) := by
  simp only [finiteProductSignedError, projectedChartOrderMass_eq_sum_fixedBlocks, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := B) (t := blockPairBank N order)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Q) (t := blockPairBank N order)]

/-- Every occurrence pair contributes to exactly one branch. The first
medium test uses their ordered concatenation. -/
theorem projectedChartSignedError_eq_medium_add_noMedium
    (K : ℕ) (b kappa width low high : ℝ) (N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (B Q : Finset ℕ) (rho : ℕ → ℂ) :
    let J := blockPairBank N order
    let noMedium (pair : List Block × List Block) :=
      firstMedium low high (pair.1 ++ pair.2) = none
    let E pair := finiteProductSignedError B Q N rho (blockPairMass K b kappa width N j order pair)
    finiteProductSignedError B Q N rho
        (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
          (projectedChartWeight K b kappa width N j) order) =
      (∑ pair ∈ J.filter (fun pair => ¬noMedium pair), E pair) +
        ∑ pair ∈ J.filter noMedium, E pair := by
  classical
  intro J noMedium E
  rw [projectedChartSignedError_eq_sum_fixedBlocks, add_comm]
  exact (Finset.sum_filter_add_sum_filter_not J noMedium E).symm

/-- A uniform block-pair estimate pays the twelve extra logarithms from
the fixed occurrence bank. It delivers the bound needed per chart order. -/
theorem projectedChartSignedError_le_logFifth_of_blocks
    (K : ℕ) (b kappa width : ℝ) (N : ℕ) (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (B Q : Finset ℕ) (rho : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hlog : 1 ≤ Real.log (N : ℝ))
    (hBlocks : ∀ pair ∈ blockPairBank N order,
      ‖finiteProductSignedError B Q N rho (blockPairMass K b kappa width N j order pair)‖ ≤
        C * (N : ℝ) / Real.log (N : ℝ) ^ (17 : ℕ)) :
    ‖finiteProductSignedError B Q N rho
        (labelledHeathBrownOrderMass 2 N (fun i => (2 : ℝ) ^ j i)
          (projectedChartWeight K b kappa width N j) order)‖ ≤
      ((1 / Real.log 2 + 2)^12 * C) * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ) := by
  rw [projectedChartSignedError_eq_sum_fixedBlocks]
  let L := Real.log (N : ℝ)
  let D : ℝ := (1 / Real.log 2 + 2)^12
  let E := C * (N : ℝ) / L ^ (17 : ℕ)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hE : 0 ≤ E := div_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (pow_nonneg hL.le _)
  calc
    _ ≤ ∑ pair ∈ blockPairBank N order,
        ‖finiteProductSignedError B Q N rho (blockPairMass K b kappa width N j order pair)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _pair ∈ blockPairBank N order, E := Finset.sum_le_sum hBlocks
    _ = ((blockPairBank N order).card : ℝ) * E := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D * L ^ (12 : ℕ)) * E :=
      mul_le_mul_of_nonneg_right (blockPairBank_card_le_log hlog order) hE
    _ = _ := by
      change (D * L ^ (12 : ℕ)) * E = (D * C) * (N : ℝ) / L ^ (5 : ℕ)
      dsimp only [E]
      field_simp [hL.ne']

end
end ImbalancedChen.P3BActualSmoothBlockOrders
