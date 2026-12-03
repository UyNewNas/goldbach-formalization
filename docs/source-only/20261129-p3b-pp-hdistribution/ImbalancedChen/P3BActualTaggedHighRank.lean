import ImbalancedChen.P3BActualTaggedRankTwo

/-! F043: the unpaid physical signed sum on the original tagged compiler,
indexed by its actual logarithmic cells with the original Rosser choice. -/
namespace ImbalancedChen.P3BActualTaggedHighRank

noncomputable section
open Classical Finset
open scoped BigOperators List
open P4AUpperTaggedParityCompiler P3BActualTaggedRankTwo

private theorem label_length (tag : ℕ → List Bool) (N : ℕ) (tau : ℝ) (d : ℕ) :
    (label tag N tau d).2.length = d.primeFactorsList.length := by
  simp [label, primeWordLabel, P2LowerFiniteCellRounding.label]

private theorem moebius_eq_rank_sign {N cap d : ℕ} {w z : ℝ}
    (hd : d ∈ «universe» N cap w z) :
    (ArithmeticFunction.moebius d : ℝ) = (-1 : ℝ) ^ d.primeFactorsList.length := by
  have hs := P2LowerFiniteCellRounding.universe_squarefree N cap w z hd
  have h := moebius_list_prod_eq_negOnePow_length d.primeFactorsList
    hs.nodup_primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList hs.ne_zero] at h
  exact_mod_cast h

private theorem coefficient_eq_rank_sign {N cap d : ℕ} {w z tau : ℝ}
    {keep : List ℕ → Bool} {tag : ℕ → List Bool}
    (hd : d ∈ «universe» N cap w z)
    (hne : coefficient keep tag N cap w z tau d ≠ 0) :
    coefficient keep tag N cap w z tau d = (-1 : ℝ) ^ d.primeFactorsList.length := by
  rw [← moebius_eq_rank_sign hd]
  unfold coefficient at hne ⊢
  split_ifs at hne ⊢ <;> (first | rfl | contradiction)

private theorem coefficient_congr_label {N cap d e : ℕ} {w z tau : ℝ}
    (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (hd : d ∈ «universe» N cap w z) (he : e ∈ «universe» N cap w z)
    (hkey : label tag N tau d = label tag N tau e) :
    coefficient keep tag N cap w z tau d = coefficient keep tag N cap w z tau e := by
  have hrank := congrArg (fun key : List Bool × List ℤ => key.2.length) hkey
  rw [label_length, label_length] at hrank
  have hmu := (moebius_eq_rank_sign hd).trans
    (hrank ▸ (moebius_eq_rank_sign he).symm)
  have hcell : cell tag N cap w z tau d = cell tag N cap w z tau e := by
    simp only [cell, hkey]
  simp only [coefficient, if_pos hd, if_pos he, hmu, P4AUpperTaggedParityCompiler.inner,
    outer, hcell]
  split_ifs <;> simp [*]

private def activeHighRough (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (N cap : ℕ) (w z tau : ℝ) : Finset ℕ :=
  («universe» N cap w z).filter fun d =>
    3 ≤ d.primeFactorsList.length ∧ coefficient keep tag N cap w z tau d ≠ 0

/-- Full original tag and all ordered logarithmic prime coordinates. -/
def highCells (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (N cap : ℕ) (w z tau : ℝ) : Finset (List Bool × List ℤ) :=
  (activeHighRough keep tag N cap w z tau).image (label tag N tau)

private theorem high_cell_eq {N cap : ℕ} {w z tau : ℝ}
    {keep : List ℕ → Bool} {tag : ℕ → List Bool} {key : List Bool × List ℤ}
    (hk : key ∈ highCells keep tag N cap w z tau) :
    (activeHighRough keep tag N cap w z tau).filter (fun d => label tag N tau d = key) =
      («universe» N cap w z).filter (fun d => label tag N tau d = key) := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hk
  obtain ⟨heU, heRank, heCoeff⟩ := mem_filter.mp he
  ext d
  simp only [activeHighRough, mem_filter]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hd, hkey⟩ => ⟨⟨hd, ?_, ?_⟩, hkey⟩⟩
  · rw [cell_rank_preserved tag N cap w z tau (mem_filter.mpr ⟨hd, hkey⟩)]
    exact heRank
  · rw [coefficient_congr_label keep tag hd heU hkey]
    exact heCoeff

/-- The exact F043 remainder of the paid physical sum. Each surviving
cell carries one rank sign and its original choice of small coefficient.
The sharp modulus cut stays on the product inside the cell. -/
theorem sum_nonpaid_tagged_eq_cells {N cap : ℕ} (hN : 2 ≤ N)
    {w tau ell : ℝ} (hell : ell ≤ 1/1000)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) (F : ℕ → ℂ) :
    let z := (N : ℝ) ^ (19 / 96 : ℝ)
    let L := (N : ℝ) ^ ell
    let S := actualSmallRosserSupport N cap w
    let U := «universe» N cap w z
    let Q := P4AUpperTaggedBetaAttachment.support N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    (∑ q ∈ Q \ paidModuli N cap w z, (ρ q : ℂ) * F q) =
      ∑ key ∈ highCells keep tag N cap w z tau, ∑ a ∈ S,
        ∑ d ∈ U with label tag N tau d = key,
          if (N : ℝ) ^ (21 / 100 : ℝ) < (↑(a * d) : ℝ) then
            (signAttachedCoefficient ((-1 : ℝ) ^ key.2.length)
              (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) : ℂ) *
              F (a * d)
          else 0 := by
  intro z L S U Q ρ
  let R := activeHighRough keep tag N cap w z tau
  let C := highCells keep tag N cap w z tau
  let T := (N : ℝ) ^ (21 / 100 : ℝ)
  have hprod (a d : ℕ) (ha : a ∈ S) (hd : d ∈ U) : a * d ∈ Q :=
    mem_image.mpr ⟨(a, d), mem_product.mpr ⟨ha, hd⟩, rfl⟩
  have hnotShort {a d : ℕ} (ha : a ∈ S) (hd : d ∈ U)
      (hnot : a * d ∉ paidModuli N cap w z) : T < (↑(a * d) : ℝ) := by
    apply lt_of_not_ge
    intro h
    have hr : a * d ∉ rankTwoModuli N cap w z := fun h₂ => hnot (mem_union_left _ h₂)
    exact hnot (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hprod a d ha hd, h⟩, hr⟩))
  have hnotPaid {a d : ℕ} (ha : a ∈ S) (hd : d ∈ U)
      (hr : 3 ≤ d.primeFactorsList.length) (ht : T < (↑(a * d) : ℝ)) :
      a * d ∉ paidModuli N cap w z := by
    intro h
    rcases mem_union.mp h with htwo | hshort
    · obtain ⟨⟨a', d'⟩, hp, he⟩ := mem_image.mp htwo
      obtain ⟨ha', hd'⟩ := mem_product.mp hp
      obtain ⟨hd', hlen⟩ := mem_filter.mp hd'
      have he' := (P4AUpperTaggedBetaAttachment.product_unique N cap w z ha hd ha' hd' he.symm).2
      rw [← he'] at hlen
      omega
    · exact (not_le_of_gt ht) (mem_filter.mp (mem_sdiff.mp hshort).1).2
  have hactive {a d : ℕ} (ha : a ∈ S) (hd : d ∈ U)
      (hne : ρ (a * d) ≠ 0) (hnot : a * d ∉ paidModuli N cap w z) : d ∈ R := by
    obtain ⟨a', ha', d', hd', he, _, hr⟩ :=
      nonpaid_active_factors hN hell keep tag (hprod a d ha hd) hne hnot
    have hdEq := (P4AUpperTaggedBetaAttachment.product_unique N cap w z ha hd ha' hd' he).2
    refine mem_filter.mpr ⟨hd, hdEq ▸ hr, ?_⟩
    intro hzero
    apply hne
    change P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L (a * d) = 0
    rw [P4AUpperTaggedBetaAttachment.rho_at_product keep tag N cap w z tau L ha hd,
      hzero, zero_mul]
  have hmul := smallRough_mul_injOn (small := S) (rough := U)
    (fun a ha => actualSmallRosserSupport_smallPrimeSupportedAt N cap w ha)
    (fun d hd => P2LowerFiniteCellRounding.universe_rough N cap w z hd)
  have hfilter : Q \ paidModuli N cap w z = Q.filter (fun q => q ∉ paidModuli N cap w z) := by
    ext q
    simp only [mem_sdiff, mem_filter]
  let G (a d : ℕ) : ℂ := if T < (↑(a * d) : ℝ) then (ρ (a * d) : ℂ) * F (a * d) else 0
  rw [hfilter, sum_filter]
  change (∑ q ∈ smallRoughModuli S U,
    if q ∉ paidModuli N cap w z then (ρ q : ℂ) * F q else 0) = _
  rw [smallRoughModuli, sum_image hmul, smallRoughPairs, sum_product]
  calc
    _ = ∑ a ∈ S, ∑ d ∈ R, G a d := by
      apply sum_congr rfl
      intro a ha
      change _ = ∑ d ∈ U.filter _, G a d
      rw [sum_filter]
      apply sum_congr rfl
      intro d hd
      by_cases hzero : ρ (a * d) = 0
      · simp [G, hzero]
      by_cases hnot : a * d ∉ paidModuli N cap w z
      · have hm := (mem_filter.mp (hactive ha hd hzero hnot)).2
        simp only [G, if_pos hnot, if_pos hm, if_pos (hnotShort ha hd hnot)]
      · rw [if_neg hnot]
        by_cases hr : 3 ≤ d.primeFactorsList.length ∧ coefficient keep tag N cap w z tau d ≠ 0
        · have ht : ¬ T < (↑(a * d) : ℝ) := fun ht => hnot (hnotPaid ha hd hr.1 ht)
          simp only [G, if_pos hr, if_neg ht]
        · simp only [if_neg hr]
    _ = ∑ a ∈ S, ∑ key ∈ C, ∑ d ∈ R with label tag N tau d = key, G a d := by
      exact sum_congr rfl fun a _ =>
        (sum_fiberwise_of_maps_to (s := R) (t := C) (g := label tag N tau)
          (fun d hd => mem_image_of_mem _ hd) (G a)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro key hkey
      apply sum_congr rfl
      intro a ha
      rw [high_cell_eq hkey]
      apply sum_congr rfl
      intro d hd
      have hdU := (mem_filter.mp hd).1
      have hdR := mem_filter.mp (high_cell_eq hkey ▸ hd)
      have hcoeff := coefficient_eq_rank_sign hdU (mem_filter.mp hdR.1).2.2
      have hlen := label_length tag N tau d
      rw [(mem_filter.mp hd).2] at hlen
      have hρ := P4AUpperTaggedBetaAttachment.rho_at_product keep tag N cap w z tau L ha hdU
      change ρ (a * d) = _ at hρ
      simp only [G, T, hρ, hcoeff, hlen, signAttachedCoefficient]


private theorem upper_endpoint_product {N : ℕ} (hN : 2 ≤ N) {tau : ℝ} (htau : 0 < tau)
    (ps : List ℕ) (hp : ∀ p ∈ ps, 0 < p) :
    ((ps.map fun p => (N : ℝ) ^ (((primeLabel N tau p : ℝ) + 1) * tau)).prod) ≤
      ((N : ℝ) ^ tau) ^ ps.length * (ps.prod : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp := zero_lt_one.trans hN1
  induction ps with
  | nil => simp
  | cons p ps ih =>
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp p (by simp)
      have hlow := (P2LowerFiniteCellRounding.primeLabel_halfopen N htau p).1
      have hexp : ((primeLabel N tau p : ℝ) + 1) * tau ≤
          tau + Real.log (p : ℝ) / Real.log (N : ℝ) := by
        change (primeLabel N tau p : ℝ) * tau ≤ _ at hlow
        linarith
      have hhead := Real.rpow_le_rpow_of_exponent_le hN1.le hexp
      rw [Real.rpow_add hNp] at hhead
      have hrp : (N : ℝ) ^ (Real.log (p : ℝ) / Real.log (N : ℝ)) = (p : ℝ) := by
        rw [Real.rpow_def_of_pos hNp, mul_div_cancel₀ _ (Real.log_pos hN1).ne',
          Real.exp_log hp0]
      rw [hrp] at hhead
      have htail := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
      have htailNonneg : 0 ≤
          (List.map (fun q => (N : ℝ) ^ (((primeLabel N tau q : ℝ) + 1) * tau)) ps).prod :=
        List.prod_nonneg (fun x hx => by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
          exact Real.rpow_nonneg hNp.le _)
      have h := mul_le_mul hhead htail htailNonneg
        (mul_nonneg (Real.rpow_nonneg hNp.le _) hp0.le)
      simpa only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul, pow_succ,
        mul_assoc, mul_comm, mul_left_comm] using h

/-- Whole-box upper endpoints for the very same active high-rank tags.
The reference product is an original retained rough modulus in that box. -/
theorem high_cell_upper_endpoint {N cap : ℕ} (hN : 2 ≤ N) {w z tau : ℝ} (htau : 0 < tau)
    {keep : List ℕ → Bool} {tag : ℕ → List Bool} {key : List Bool × List ℤ}
    (hk : key ∈ highCells keep tag N cap w z tau) :
    ∃ e ∈ rawSupport keep N cap w z, label tag N tau e = key ∧
      (key.2.map fun (j : ℤ) => (N : ℝ) ^ (((j : ℝ) + 1) * tau)).prod ≤
        (N : ℝ) ^ (tau * (key.2.length : ℝ)) * (e : ℝ) := by
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
  obtain ⟨e, he, hcell, ht, hword⟩ :=
    active_has_raw_witness keep tag N cap w z tau (mem_filter.mp hd).2.2
  have heq : label tag N tau e = label tag N tau d := Prod.ext ht hword
  refine ⟨e, he, heq, ?_⟩
  rw [← heq, label_length]
  have hpos := (P2LowerFiniteCellRounding.universe_squarefree N cap w z
    (mem_filter.mp hcell).1).ne_zero
  have h := upper_endpoint_product hN htau e.primeFactorsList.reverse
    (fun p hp => (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp)).pos)
  rw [List.prod_reverse, Nat.prod_primeFactorsList hpos, List.length_reverse] at h
  rw [Real.rpow_mul (Nat.cast_nonneg N), Real.rpow_natCast]
  simpa only [label, primeWordLabel, P2LowerFiniteCellRounding.label, List.map_map,
    Function.comp_def] using h

end
end ImbalancedChen.P3BActualTaggedHighRank
