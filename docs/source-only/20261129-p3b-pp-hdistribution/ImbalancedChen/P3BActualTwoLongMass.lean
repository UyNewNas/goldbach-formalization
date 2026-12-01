import ImbalancedChen.P3BActualTwoLongFibres
import ImbalancedChen.P3BActualBlockFibreDivisorMass
import ImbalancedChen.P3BActualNoMediumSelectedSupport
import Batteries.Tactic.OpenPrivate

/-! Absolute mass of the literal short-pair coefficient. Use the number
of positions in each original block before summing the convolution, so
the two long endpoints and the short mass use one complete product. -/
namespace ImbalancedChen.P3BActualTwoLongMass
noncomputable section
open Classical Finset Filter Part3
open scoped BigOperators ArithmeticFunction Topology
open P3BActualTwoLongFibres P3BActualHBSelectedOccurrence
open P3BActualSmoothFourierInsertion P3BActualSmoothBlockOrders
open P3BActualSmoothRoughCutoff P3BActualSmoothCarrierWidening
open P5Z.ActualRoughHeathBrownWords P5Z.HBRightClosedDyadicRoles
open P5Z.ActualHBDyadicOccurrenceFamily P5Z.ActualHBDyadicProductWindow
open P5Z.ActualHBMediumBranchPartition
open private norm_blockValue_le from ImbalancedChen.P3BActualHBBlockNorm
open private orderScalar_norm_le from ImbalancedChen.P3BActualBlockFibreDivisorMass
open private raw_eraseIdx from ImbalancedChen.P3BSelectedFibreSupport
open private weighted_nonzero_parts arithmetic_nonzero_rows chartRoughness_nonneg chartWeight_ne_zero_geometry from ImbalancedChen.P3BActualSmoothCarrierWidening

private def mass (N : ℕ) (f : ℕ → ℂ) : ℝ := ∑ n ∈ Icc 1 N, ‖f n‖

private theorem mass_nonneg (N : ℕ) (f : ℕ → ℂ) : 0 ≤ mass N f :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem antidiagonal_subset_rectangle {n N : ℕ} (hn : n ∈ Icc 1 N) :
    n.divisorsAntidiagonal ⊆ Icc 1 N ×ˢ Icc 1 N := by
  intro d hd
  obtain ⟨he, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hd
  have hpos₁ : 0 < d.1 := by
    by_contra h
    have : d.1 = 0 := by omega
    simp [this] at he
    exact hne he.symm
  have hpos₂ : 0 < d.2 := by
    by_contra h
    have : d.2 = 0 := by omega
    simp [this] at he
    exact hne he.symm
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hpos₁, (Nat.le_mul_of_pos_right _ hpos₂).trans
    (he ▸ (mem_Icc.mp hn).2)⟩, mem_Icc.mpr ⟨hpos₂,
    (Nat.le_mul_of_pos_left _ hpos₁).trans (he ▸ (mem_Icc.mp hn).2)⟩⟩

private theorem sum_antidiagonal_le (N : ℕ) (f g : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisorsAntidiagonal, ‖f d.1‖ * ‖g d.2‖) ≤
      mass N f * mass N g := by
  let S := Icc 1 N
  let T := S ×ˢ S
  have hrow (n : ℕ) (hn : n ∈ S) :
      (∑ d ∈ n.divisorsAntidiagonal, ‖f d.1‖ * ‖g d.2‖) =
      ∑ d ∈ T, if d.1*d.2 = n then ‖f d.1‖ * ‖g d.2‖ else 0 := by
    rw [← sum_filter]
    congr 1
    ext d
    constructor
    · intro hd
      exact mem_filter.mpr ⟨antidiagonal_subset_rectangle hn hd,
        (Nat.mem_divisorsAntidiagonal.mp hd).1⟩
    · intro hd
      exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp hd).2,
        Nat.ne_of_gt (mem_Icc.mp hn).1⟩
  change (∑ n ∈ S, ∑ d ∈ n.divisorsAntidiagonal, ‖f d.1‖ * ‖g d.2‖) ≤ _
  rw [sum_congr rfl hrow]
  rw [sum_comm]
  calc
    _ ≤ ∑ d ∈ T, ‖f d.1‖ * ‖g d.2‖ := by
      apply sum_le_sum
      intro d _
      rw [sum_ite_eq]
      split_ifs <;> simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    _ = _ := by
      rw [sum_product]
      simp only [mass, ← mul_sum, ← sum_mul, S]

private theorem mass_mul_le (N : ℕ) (f g : ArithmeticFunction ℂ) :
    mass N ⇑(f*g) ≤ mass N f * mass N g := by
  unfold mass
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisorsAntidiagonal, ‖f d.1‖ * ‖g d.2‖ := by
      apply sum_le_sum
      intro n _
      rw [ArithmeticFunction.mul_apply]
      simpa only [norm_mul] using norm_sum_le n.divisorsAntidiagonal
        (fun d => f d.1 * g d.2)
    _ ≤ _ := sum_antidiagonal_le N f g

private theorem card_selectedCarrier (b : Block) : (selectedCarrier b).card = lower b := by
  cases b with
  | unit => simp [selectedCarrier, lower]
  | dyadic k => simp [selectedCarrier, lower, pow_succ]; omega

private theorem mass_occurrence_le (N : ℕ) (z y : ℝ) (r : Role) (b : Block) :
    mass N (occurrenceFactor z y r b) ≤ (1 + Real.log (N:ℝ)) * (lower b : ℝ) := by
  let L := 1 + Real.log (N:ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  let S := (Icc 1 N).filter (fun n => Owns b n)
  have he : mass N (occurrenceFactor z y r b) =
      ∑ n ∈ S, ‖occurrenceFactor z y r b n‖ := by
    unfold mass
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    have ho : ¬ Owns b n := fun h => hnot (mem_filter.mpr ⟨hn,h⟩)
    change ‖blockValue z y r b n‖ = 0
    simp [blockValue, ho]
  rw [he]
  calc
    _ ≤ ∑ _n ∈ S, L := by
      apply sum_le_sum
      intro n hn
      have hn' := mem_Icc.mp (mem_filter.mp hn).1
      have hp : Real.log (n:ℝ) ≤ L := by
        have h0 := Real.log_le_log (show (0:ℝ) < (n:ℝ) by exact_mod_cast (show 0 < n by omega))
          (show (n:ℝ) ≤ (N:ℝ) by exact_mod_cast hn'.2)
        linarith only [h0]
      change ‖blockValue z y r b n‖ ≤ L
      refine (norm_blockValue_le z y L hL r b n hp).trans ?_
      split_ifs <;> first | exact le_rfl | exact hL
    _ = (S.card:ℝ)*L := by simp
    _ ≤ _ := by
      have hs : S ⊆ selectedCarrier b := fun n hn => mem_selectedCarrier.mpr (mem_filter.mp hn).2
      have hcard := card_le_card hs
      rw [card_selectedCarrier] at hcard
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (zero_le_one.trans hL)

private theorem mass_occurrences_le (N : ℕ) (z y : ℝ) (rs : List Role) (bs : List Block)
    (hlen : rs.length = bs.length) :
    mass N (occurrenceFactors z y rs bs).prod ≤
      (1+Real.log (N:ℝ))^bs.length * ((bs.map lower).prod : ℝ) := by
  induction rs generalizing bs with
  | nil =>
    have hb : bs = [] := by simpa using hlen.symm
    subst bs
    simp only [occurrenceFactors, List.zipWith_nil_left, List.prod_nil, List.length_nil, pow_zero, List.map_nil, Nat.cast_one, mul_one]
    change mass N ⇑(1 : ArithmeticFunction ℂ) ≤ 1
    unfold mass
    simp only [ArithmeticFunction.one_apply]
    simp [apply_ite norm, sum_ite_eq']; split_ifs <;> norm_num
  | cons r rs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have ht : rs.length = bs.length := by simpa using hlen
      change mass N ⇑(occurrenceFactor z y r b * (occurrenceFactors z y rs bs).prod) ≤ _
      calc
        _ ≤ mass N (occurrenceFactor z y r b) * mass N (occurrenceFactors z y rs bs).prod :=
          mass_mul_le _ _ _
        _ ≤ ((1+Real.log (N:ℝ))*(lower b:ℝ)) *
            ((1+Real.log (N:ℝ))^bs.length * ((bs.map lower).prod:ℝ)) :=
          mul_le_mul (mass_occurrence_le _ _ _ _ _) (ih bs ht) (mass_nonneg _ _) (by positivity)
        _ = _ := by simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.cast_mul, pow_succ]; ring

private theorem mass_selectedShort_le (N : ℕ) (z y eta : ℝ) (order : Fin 3)
    (row : List Block) (hlen : row.length = 2 * (order.val+1)) (i : Fin row.length) :
    mass N (selectedShortCoefficient z y eta order row i) ≤
      3*(1+Real.log (N:ℝ))^(row.length-1)*(((row.eraseIdx i.val).map lower).prod:ℝ) := by
  let F := (occurrenceFactors z y (roles order.val) row).eraseIdx i.val
  have hNorm (n : ℕ) (hn : n ∈ Icc 1 N) :
      ‖selectedShortCoefficient z y eta order row i n‖ ≤ 3*‖F.prod n‖ := by
    have hp : (0:ℝ) < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hu : ‖(n:ℂ)^(Complex.I*(eta:ℂ))‖ = 1 := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hp (Complex.I * (eta:ℂ))
    simp only [selectedShortCoefficient, F, norm_mul, hu, mul_one]
    exact mul_le_mul_of_nonneg_right (orderScalar_norm_le order) (norm_nonneg _)
  calc
    _ ≤ 3*mass N F.prod := by
      unfold mass
      rw [mul_sum]
      exact sum_le_sum hNorm
    _ ≤ _ := by
      rw [show F = occurrenceFactors z y ((roles order.val).eraseIdx i.val) (row.eraseIdx i.val) from
        raw_eraseIdx _ _ _ _ _]
      have hr : (roles order.val).length = row.length := (roles_length order.val).trans hlen.symm
      have hi : i.val < (roles order.val).length := hr.symm ▸ i.isLt
      have hlen' : ((roles order.val).eraseIdx i.val).length = (row.eraseIdx i.val).length := by
        rw [List.length_eraseIdx_of_lt hi, List.length_eraseIdx_of_lt i.isLt, hr]
      have h := mass_occurrences_le N z y _ _ hlen'
      rw [List.length_eraseIdx_of_lt i.isLt] at h
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)

/-- The finite compressed short coefficient keeps the actual two
complementary masses, even in the presence of cancellation. -/
theorem shortPair_mass_le_product (N : ℕ) (c d : ℕ → ℂ) :
    mass (N*N) (shortPairCoefficient N c d) ≤ mass N c * mass N d := by
  unfold mass shortPairCoefficient finiteProductMass
  calc
    _ ≤ ∑ m ∈ Icc 1 (N*N), ∑ p ∈ Icc 1 N ×ˢ Icc 1 N,
        if p.1*p.2 = m then ‖c p.1‖*‖d p.2‖ else 0 := by
      apply sum_le_sum
      intro m _
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro p _
      split_ifs <;> simp
    _ = _ := by
      rw [sum_comm]
      simp only [sum_ite_eq]
      have h (p : ℕ × ℕ) (hp : p ∈ Icc 1 N ×ˢ Icc 1 N) :
          p.1*p.2 ∈ Icc 1 (N*N) := by
        obtain ⟨h₁,h₂⟩ := mem_product.mp hp
        exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp h₁).1 (mem_Icc.mp h₂).1,
          Nat.mul_le_mul (mem_Icc.mp h₁).2 (mem_Icc.mp h₂).2⟩
      rw [sum_congr rfl (fun p hp => if_pos (h p hp)), sum_product]
      simp only [← mul_sum, ← sum_mul]

/-- The actual complementary coefficient mass is paid by the product
of the surviving block lengths. This bound is uniform in both frequencies. -/
theorem selected_shortPair_mass_le (N : ℕ) (z y₀ y₁ eta₀ eta₁ : ℝ)
    (o₀ o₁ : Fin 3) (r₀ r₁ : List Block)
    (h₀ : r₀.length = 2*(o₀.val+1)) (h₁ : r₁.length = 2*(o₁.val+1))
    (i₀ : Fin r₀.length) (i₁ : Fin r₁.length) :
    (∑ m ∈ Icc 1 (N*N), ‖shortPairCoefficient N
      (selectedShortCoefficient z y₀ eta₀ o₀ r₀ i₀)
      (selectedShortCoefficient z y₁ eta₁ o₁ r₁ i₁) m‖) ≤
      9*(1+Real.log (N:ℝ))^10 *
      (((r₀.eraseIdx i₀.val).map lower).prod:ℝ) *
      (((r₁.eraseIdx i₁.val).map lower).prod:ℝ) := by
  let L := 1+Real.log (N:ℝ)
  let c := selectedShortCoefficient z y₀ eta₀ o₀ r₀ i₀
  let d := selectedShortCoefficient z y₁ eta₁ o₁ r₁ i₁
  let U : ℝ := ((r₀.eraseIdx i₀.val).map lower).prod
  let V : ℝ := ((r₁.eraseIdx i₁.val).map lower).prod
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hlen : (r₀.length-1)+(r₁.length-1) ≤ 10 := by
    have ho₀ := o₀.isLt
    have ho₁ := o₁.isLt
    omega
  change mass (N*N) (shortPairCoefficient N c d) ≤ 9*L^10*U*V
  calc
    _ ≤ mass N c * mass N d := shortPair_mass_le_product _ _ _
    _ ≤ (3*L^(r₀.length-1)*U)*(3*L^(r₁.length-1)*V) :=
      mul_le_mul (mass_selectedShort_le _ _ _ _ _ _ h₀ _)
        (mass_selectedShort_le _ _ _ _ _ _ h₁ _) (mass_nonneg _ _) (by positivity)
    _ = 9*L^((r₀.length-1)+(r₁.length-1))*U*V := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

private theorem lower_mul_erased (r : List Block) (i : Fin r.length) :
    lower (r[i.val]'i.isLt) * ((r.eraseIdx i.val).map lower).prod = (r.map lower).prod := by
  have hp := (List.getElem_cons_eraseIdx_perm i.isLt).map lower
  simpa only [List.map_cons, List.prod_cons] using hp.prod_eq

/-- Joint absolute mass on an occupied pair: both long upper endpoints
are charged against the same original complete-product witness. No
independent power bound on the complementary mass is used. -/
theorem occupied_shortPair_joint_mass_le
    (K N : ℕ) {b kappa width : ℝ} (hN : 2 ≤ N) (hwidth : 0 < width)
    (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3)
    (pair : List Block × List Block) (t : Fin 2 → Fin (N+1))
    (hOcc : blockPairWeight K b kappa width N j order pair t ≠ 0)
    (h₀ : pair.1.length = 2*((order 0).val+1))
    (h₁ : pair.2.length = 2*((order 1).val+1))
    (i₀ : Fin pair.1.length) (i₁ : Fin pair.2.length) (eta₀ eta₁ : ℝ) :
    let z := chartRoughness K j
    let y (i : Fin 2) := (2*(2:ℝ)^j i)^(1/3:ℝ)
    let J := ∑ m ∈ Icc 1 (N*N), ‖shortPairCoefficient N
      (selectedShortCoefficient z (y 0) eta₀ (order 0) pair.1 i₀)
      (selectedShortCoefficient z (y 1) eta₁ (order 1) pair.2 i₁) m‖
    J * (2*lower (pair.1[i₀.val]'i₀.isLt):ℝ) *
      (2*lower (pair.2[i₁.val]'i₁.isLt):ℝ) ≤
      36*Real.exp width*(N:ℝ)*(1+Real.log (N:ℝ))^10 := by
  intro z y J
  have hJ := selected_shortPair_mass_le N z (y 0) (y 1) eta₀ eta₁
    (order 0) (order 1) pair.1 pair.2 h₀ h₁ i₀ i₁
  obtain ⟨hChart, hArith⟩ := weighted_nonzero_parts hOcc
  obtain ⟨hR₀,hR₁⟩ := arithmetic_nonzero_rows hArith
  have hP₀ := (actual_block_product_window (chartRoughness_nonneg K j) hR₀).2.1
  have hP₁ := (actual_block_product_window (chartRoughness_nonneg K j) hR₁).2.1
  have hCap := (chartWeight_ne_zero_geometry hN hwidth hChart).2.2.le
  change ((t 0).val:ℝ)*((t 1).val:ℝ) ≤ Real.exp width*(N:ℝ) at hCap
  let L := 1+Real.log (N:ℝ)
  let U : ℝ := ((pair.1.eraseIdx i₀.val).map lower).prod
  let V : ℝ := ((pair.2.eraseIdx i₁.val).map lower).prod
  let H : ℝ := lower (pair.1[i₀.val]'i₀.isLt)
  let W : ℝ := lower (pair.2[i₁.val]'i₁.isLt)
  have hU : H*U = ((pair.1.map lower).prod:ℝ) := by
    dsimp [H,U]
    rw [← Nat.cast_mul, lower_mul_erased]
  have hV : W*V = ((pair.2.map lower).prod:ℝ) := by
    dsimp [W,V]
    rw [← Nat.cast_mul, lower_mul_erased]
  change J*(2*H)*(2*W) ≤ 36*Real.exp width*(N:ℝ)*L^10
  calc
    _ ≤ (9*L^10*U*V)*(2*H)*(2*W) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (by positivity)) (by positivity)
    _ = 36*L^10*(H*U)*(W*V) := by ring
    _ = 36*L^10*((pair.1.map lower).prod:ℝ)*((pair.2.map lower).prod:ℝ) := by rw [hU,hV]
    _ ≤ 36*L^10*((t 0).val:ℝ)*((t 1).val:ℝ) := by
      gcongr
    _ = 36*L^10*(((t 0).val:ℝ)*((t 1).val:ℝ)) := by ring
    _ ≤ 36*L^10*(Real.exp width*(N:ℝ)) :=
      mul_le_mul_of_nonneg_left hCap (by positivity)
    _ = _ := by ring

end
end ImbalancedChen.P3BActualTwoLongMass

