import ImbalancedChen.P3BActualCompactPresieveAlignment
import ImbalancedChen.OrdinaryRosserFirstExitPolicy

/-! The actual compact high-rank coefficient on one owned third cell.
Every later odd cube keeps that cell's precise physical threshold. The
aligned presieve places each retained high-rank word in such a cell. -/
namespace ImbalancedChen.P5Z.ActualCompactWordCoefficient

noncomputable section
open Classical Finset Part3.ActualCompactAllRankSupport
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open scoped BigOperators List
open private physicalLevel_le_bufferedCap from ImbalancedChen.P3BActualCompactPresieveAlignment

private theorem upper_set_iff_indexed {Q : ℝ} (ps : List ℕ)
    (horder : ps.Pairwise (· > ·)) :
    UpperAdmissibleSet Q ps.toFinset ↔ CubicPrefixBound true (fun p : ℕ => (p : ℝ)) Q ps := by
  refine ⟨upper_set_indexed_cubes ps horder, ?_⟩
  intro hc p hp hodd
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
  subst p
  have hf := decreasing_filter_eq_take ps horder i hi
  have hnd := horder.nodup.sublist (List.take_sublist (i + 1) ps)
  have hcard : (ps.toFinset.filter (fun q => ps[i] ≤ q)).card = i+1 := by
    rw [hf, List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left (by omega)]
  have hpar : i % 2 = 0 := by rw [hcard, Nat.even_iff] at hodd; omega
  have hc' := hc i hi hpar
  have hprod : (ps.take (i+1)).toFinset.prod id = (ps.take (i+1)).prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) hnd
  rw [hf, hprod, List.take_succ_eq_append_getElem hi]
  simpa only [List.prod_append, List.prod_singleton, Nat.cast_mul, actualNatList_cast_prod,
    pow_succ, mul_assoc, mul_comm, mul_left_comm] using hc'

/-- On the actual ordered word, the compact policy is exactly the full
product test and the literal odd cubes at its owned third-cell level. -/
theorem compact_word_valid_iff_cubes
    {e h : ℝ} {m N p₀ p₁ p₂ : ℕ} {tail : List ℕ}
    (hN : 1 < N) (he₀ : 0 < e) (he : e ≤ 1/384)
    (hm : actualExtendedThirdDyadicStep m ≤ e/2)
    {j : ActualExtendedThirdDyadicLabel m} (hj : j ∈ actualExtendedThirdCompactCells e h m)
    (ht : primeHistoryLogCoordinates N 3 [p₂,p₁,p₀] ∈ actualExtendedThirdOwnedCell m j)
    (hprime : ∀ p ∈ p₀ :: p₁ :: p₂ :: tail, p.Prime)
    (horder : (p₀ :: p₁ :: p₂ :: tail).Pairwise (· > ·)) :
    let ps := p₀ :: p₁ :: p₂ :: tail
    let Q := (N : ℝ)^actualExtendedThirdPhysicalLevel e m j
    FirstExitValidSelection (actualExtendedThirdCompactUpperPolicy e h m N) [] true ps ↔
      (ps.prod : ℝ) < Q ∧ CubicPrefixBound true (fun p : ℕ => (p : ℝ)) Q ps := by
  intro ps Q
  let retain := actualExtendedThirdCompactUpperPolicy e h m N
  let ordinary := ordinaryParityRosserPolicy false Q
  have hp₀ := (hprime p₀ List.mem_cons_self).pos
  have hFirstCube := actualExtendedThirdCompactCell_prime_firstCube hN he₀ he hm p₀ p₁ p₂ hp₀ hj ht
  have hp₁ : (1 : ℝ) ≤ p₀ := by exact_mod_cast hp₀
  have hpCube : (p₀ : ℝ) ≤ (p₀ : ℝ)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (sq_nonneg (p₀ : ℝ))]
  have hQ : 1 < Q := hp₁.trans_lt (hpCube.trans_lt hFirstCube)
  have hRoot : retain false [p₀] = true :=
    (actualExtendedThirdCompactUpperPolicy_through_two e h m N false [p₀] (by simp)).trans
      (actualExtendedThirdCompactInitialPolicy_first_of_cell hN he₀ he hm p₀ p₁ p₂ hp₀ hj ht)
  have hOrdinary : ordinary false [p₀] = true := by
    change decide (ordinaryRosserPrefixAdmissible false Q [p₀]) = true
    apply decide_eq_true
    refine ⟨by simpa using hpCube.trans_lt hFirstCube, ?_⟩
    simpa [UpperAdmissibleSet, Finset.filter_singleton, pow_succ, mul_comm] using hFirstCube
  have hTail (xs : List ℕ) : ∀ (pre : List ℕ) (b : Bool), 3 ≤ pre.length →
      rosserAncestor 3 pre = [p₂,p₁,p₀] →
      (FirstExitValidSelection retain pre b xs ↔ FirstExitValidSelection ordinary pre b xs) := by
    induction xs with
    | nil => intros; rfl
    | cons p xs ih =>
      intro pre b hlen hAnc
      have hlen' : 3 ≤ (p :: pre).length := by simp only [List.length_cons]; omega
      have hAnc' : rosserAncestor 3 (p :: pre) = [p₂,p₁,p₀] := by
        rw [rosserAncestor_cons 3 p pre hlen, hAnc]
      have hEq : retain (!b) (p :: pre) = ordinary (!b) (p :: pre) :=
        actualExtendedThirdCompactUpperPolicy_on_cell _ _ hlen' hj (by rwa [hAnc'])
      simpa only [FirstExitValidSelection, hEq] using
        and_congr (Iff.rfl : ordinary (!b) (p :: pre) = true ↔ _) (ih _ _ hlen' hAnc')
  have hAnc : rosserAncestor 3 [p₂,p₁,p₀] = [p₂,p₁,p₀] := by simp [rosserAncestor]
  have hThird : retain false [p₂,p₁,p₀] = ordinary false [p₂,p₁,p₀] :=
    actualExtendedThirdCompactUpperPolicy_on_cell _ _ (by simp) hj (by rwa [hAnc])
  have hSame : FirstExitValidSelection retain [] true ps ↔
      FirstExitValidSelection ordinary [] true ps := by
    change (retain false [p₀] = true ∧ retain true [p₁,p₀] = true ∧
      retain false [p₂,p₁,p₀] = true ∧ FirstExitValidSelection retain [p₂,p₁,p₀] false tail) ↔
      (ordinary false [p₀] = true ∧ ordinary true [p₁,p₀] = true ∧
        ordinary false [p₂,p₁,p₀] = true ∧ FirstExitValidSelection ordinary [p₂,p₁,p₀] false tail)
    have hSecond : retain true [p₁,p₀] = true :=
      actualExtendedThirdCompactUpperPolicy_even e h m N _
    have hSecond' : ordinary true [p₁,p₀] = true := ordinaryParityRosserPolicy_upper_even _ _
    simp only [hRoot, hOrdinary, hSecond, hSecond', hThird, true_and]
    exact and_congr Iff.rfl (hTail tail _ _ (by simp) hAnc)
  have hpr : ∀ p ∈ ps.reverse ++ [], p.Prime := by simpa only [List.append_nil, List.mem_reverse] using hprime
  have hs : (ps.reverse ++ []).Pairwise (· < ·) := by
    simpa only [List.append_nil, List.pairwise_reverse] using horder
  rw [hSame]
  change FirstExitValidSelection (ordinaryParityRosserPolicy false Q) [] true ps ↔ _
  rw [firstExitValidSelection_ordinaryParityRosser_iff false Q ps [] true
    (ordinaryRosserPrefixAdmissible_nil false hQ) rfl hpr (by simp) hs,
    firstExitValidSelection_ordinaryRosser_iff false Q ps [] true
    (ordinaryRosserPrefixAdmissible_nil false hQ) hpr hs]
  simp only [List.append_nil, ordinaryRosserPrefixAdmissible, List.prod_reverse,
    Bool.false_eq_true, if_false, List.toFinset_reverse, upper_set_iff_indexed ps horder]

private theorem word_eq_of_same_product {w z : ℝ} {N cap : ℕ} {xs ys : List ℕ}
    (hx : xs <+ roughPrimeUniverse N cap w z)
    (hy : ys <+ roughPrimeUniverse N cap w z) (hprod : xs.prod = ys.prod) :
    xs = ys := by
  have hx' := Nat.primeFactorsList_unique hprod
    (fun p hp => mem_roughPrimeUniverse_prime (hx.subset hp))
  have hy' := Nat.primeFactorsList_unique (n := ys.prod) rfl
    (fun p hp => mem_roughPrimeUniverse_prime (hy.subset hp))
  have hp := hx'.trans hy'.symm
  apply hp.eq_of_sortedGE <;> rw [List.sortedGE_iff_pairwise]
  · exact (roughPrimeUniverse_pairwise_gt N cap w z).sublist hx |>.imp (fun ht => ht.le)
  · exact (roughPrimeUniverse_pairwise_gt N cap w z).sublist hy |>.imp (fun ht => ht.le)

/-- On a fixed cell and a literal decreasing rough word, the actual
signed coefficient is the cube mask times the Möbius sign and its
original signed beta attachment. The rejected words have exact value
zero even after all small/rough fibres are summed. -/
theorem attachedUpperCoefficient_eq_cell_word_mask
    {e h epsilon : ℝ} {m N a p₀ p₁ p₂ : ℕ} {tail : List ℕ} (cap : ℕ → ℕ)
    (hN : 1 < N) (he₀ : 0 < e) (he : e ≤ 1/384)
    (hm : actualExtendedThirdDyadicStep m ≤ e/2)
    {j : ActualExtendedThirdDyadicLabel m} (hj : j ∈ actualExtendedThirdCompactCells e h m)
    (ht : primeHistoryLogCoordinates N 3 [p₂,p₁,p₀] ∈ actualExtendedThirdOwnedCell m j)
    (ha : a ∈ actualSmallRosserSupport N (cap N) ((N : ℝ)^epsilon^2))
    (hword : (p₀ :: p₁ :: p₂ :: tail) <+ roughPrimeUniverse N (cap N)
      ((N : ℝ)^epsilon^2) ((N : ℝ)^thirdPrefixRho)) :
    let ps := p₀ :: p₁ :: p₂ :: tail
    let Q := (N : ℝ)^actualExtendedThirdPhysicalLevel e m j
    let w := (N : ℝ)^epsilon^2
    let L := (N : ℝ)^epsilon
    attachedUpperCoefficient 1 thirdPrefixRho epsilon
      (fun T => actualExtendedThirdCompactUpperPolicy e h m T false) cap N (a * ps.prod) =
      if (ps.prod : ℝ) < Q ∧ CubicPrefixBound true (fun p : ℕ => (p : ℝ)) Q ps
      then signAttachedCoefficient ((-1 : ℝ)^ps.length)
        (actualSmallRosserMinus N (cap N) w L a) (actualSmallRosserPlus N (cap N) w L a)
      else 0 := by
  intro ps Q w L
  let z := (N : ℝ)^thirdPrefixRho
  let retain := actualExtendedThirdCompactUpperPolicy e h m N
  let S := actualSmallRosserSupport N (cap N) w
  let R := fixedRoughSupport (retain false) N (cap N) w z
  have hp (p : ℕ) (hp : p ∈ ps) := mem_roughPrimeUniverse_prime (hword.subset hp)
  have hs := (roughPrimeUniverse_pairwise_gt N (cap N) w z).sublist hword
  have hA := compact_word_valid_iff_cubes hN he₀ he hm hj ht hp hs
  dsimp only at hA
  have hR : ps.prod ∈ R ↔ (ps.prod : ℝ) < Q ∧ CubicPrefixBound true (fun p : ℕ => (p : ℝ)) Q ps := by
    change ps.prod ∈ fixedRoughSupport (retain false) N (cap N) w z ↔ _
    rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
      retain (actualExtendedThirdCompactUpperPolicy_even e h m N) N (cap N) w z,
      mem_firstExitRetainedModuli_iff_validSelection]
    constructor
    · rintro ⟨xs, hxs, hv, heq⟩
      exact hA.mp (word_eq_of_same_product hxs hword heq ▸ hv)
    · intro hgood
      exact ⟨ps, hword, hA.mpr hgood, rfl⟩
  have hSmall (d : ℕ) (hd : d ∈ S) := actualSmallRosserSupport_smallPrimeSupportedAt N (cap N) w hd
  have hRough (d : ℕ) (hd : d ∈ R) := fixedRoughSupport_roughPrimeSupportedAt (retain false) N (cap N) w z hd
  simp only [attachedUpperCoefficient, one_mul, actualSmallRoughRho]
  change smallRoughRho S R _ _ _ (a * ps.prod) = _
  split_ifs with hgood
  · have hd := hR.mpr hgood
    rw [smallRoughRho_mul hSmall hRough _ _ _ ha hd]
    have hmu := moebius_list_prod_eq_negOnePow_length ps hs.nodup hp
    have hvalue : fixedRoughCoefficient (retain false) N (cap N) w z ps.prod = (-1 : ℝ)^ps.length := by
      simp only [fixedRoughCoefficient, oddFirstExitRetainedCoefficient,
        show ps.prod ∈ oddFirstExitRetainedModuli (retain false) (fun _ => 1)
          (roughPrimeUniverse N (cap N) w z) from hd, if_pos, hmu, Int.cast_pow, Int.cast_neg, Int.cast_one]
    change signAttachedCoefficient (fixedRoughCoefficient (retain false) N (cap N) w z ps.prod)
      (actualSmallRosserMinus N (cap N) w L a) (actualSmallRosserPlus N (cap N) w L a) = _
    rw [hvalue]
  · apply smallRoughRho_eq_zero_of_not_mem
    intro hmem
    rcases mem_image.mp hmem with ⟨⟨c,d⟩, hcd, heq⟩
    obtain ⟨hc, hd⟩ := mem_product.mp hcd
    have hWordRough : RoughPrimeSupportedAt w ps.prod := by
      refine ⟨(List.prod_pos (fun p hpm => (hp p hpm).pos)).ne', ?_⟩
      intro p hpMem
      have hpm := (Nat.primeFactorsList_unique (n := ps.prod) rfl hp).mem_iff.mpr
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hpMem)
      exact mem_roughPrimeUniverse_lower (hword.subset hpm)
    have hEq := smallRough_factorization_unique (d := (c,d)) (e := (a,ps.prod))
      (hSmall c hc) (hRough d hd) (hSmall a ha) hWordRough heq
    have hD : d = ps.prod := congrArg Prod.snd hEq
    exact hgood (hR.mp (hD ▸ hd))

/-- The literal rough words in one owned cell before imposing its cubes. -/
def cellWords (m N : ℕ) (carrier : List ℕ) (j : ActualExtendedThirdDyadicLabel m) :
    Finset (List ℕ) :=
  carrier.sublists.toFinset.filter (fun ps =>
    3 ≤ ps.length ∧ primeHistoryLogCoordinates N 3 (rosserAncestor 3 ps.reverse) ∈
      actualExtendedThirdOwnedCell m j)

/-- Complete product and original odd cubes at the cell's physical level. -/
def wordFitsCell (e : ℝ) (m N : ℕ) (j : ActualExtendedThirdDyadicLabel m) (ps : List ℕ) : Prop :=
  let Q := (N : ℝ)^actualExtendedThirdPhysicalLevel e m j
  (ps.prod : ℝ) < Q ∧ CubicPrefixBound true (fun p : ℕ => (p : ℝ)) Q ps

/-- The masks used in the full signed sum are strict affine cuts in the
slot logarithms. Their only slopes are zero, one and three. -/
theorem wordFitsCell_iff_log
    {e : ℝ} {m N : ℕ} {j : ActualExtendedThirdDyadicLabel m} {ps : List ℕ}
    (hN : 1 < N) (hpos : ∀ p ∈ ps, 0 < p) :
    wordFitsCell e m N j ps ↔
      let b := actualExtendedThirdPhysicalLevel e m j * Real.log N
      (ps.map (fun p : ℕ => Real.log p)).sum < b ∧
      ∀ i (hi : i < ps.length), i % 2 = 0 →
        ((ps.take i).map (fun p : ℕ => Real.log p)).sum + 3 * Real.log (ps[i]'hi) < b := by
  let b := actualExtendedThirdPhysicalLevel e m j * Real.log N
  let Q := (N : ℝ)^actualExtendedThirdPhysicalLevel e m j
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hQ : 0 < Q := Real.rpow_pos_of_pos hNp _
  have hQlog : Real.log Q = b := Real.log_rpow hNp _
  have hProduct (xs : List ℕ) (hs : xs <+ ps) :
      0 < ((xs.map (fun p : ℕ => (p : ℝ))).prod) ∧
      Real.log ((xs.map (fun p : ℕ => (p : ℝ))).prod) =
        (xs.map (fun p : ℕ => Real.log p)).sum := by
    have hxs : ∀ x ∈ xs.map (fun p : ℕ => (p : ℝ)), 0 < x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast hpos p (hs.subset hp)
    exact ⟨List.prod_pos hxs, by
      simpa only [List.map_map, Function.comp_def] using
        Real.log_list_prod (fun x hx => (hxs x hx).ne')⟩
  have hAll := hProduct ps (List.Sublist.refl _)
  change ((ps.prod : ℝ) < Q ∧ CubicPrefixBound true (fun p : ℕ => (p : ℝ)) Q ps) ↔ _
  rw [← actualNatList_cast_prod, ← Real.log_lt_log_iff hAll.1 hQ, hAll.2, hQlog]
  apply and_congr_right
  intro _
  have hCube (i : ℕ) (hi : i < ps.length) :
      ((ps.take i).map (fun p : ℕ => (p : ℝ))).prod * (ps[i]'hi : ℝ)^3 < Q ↔
        ((ps.take i).map (fun p : ℕ => Real.log p)).sum + 3*Real.log (ps[i]'hi) < b := by
    have hPrefix := hProduct (ps.take i) (List.take_sublist i ps)
    have hp : 0 < (ps[i]'hi : ℝ) := by exact_mod_cast hpos _ (List.getElem_mem hi)
    rw [← Real.log_lt_log_iff (mul_pos hPrefix.1 (pow_pos hp _)) hQ,
      Real.log_mul hPrefix.1.ne' (pow_pos hp _).ne', Real.log_pow, hPrefix.2, hQlog]
    norm_num
  exact ⟨fun h i hi hpar => (hCube i hi).mp (h i hi hpar),
    fun h i hi hpar => (hCube i hi).mpr (h i hi hpar)⟩

/-- The exact cube mask restricts the word rank before the target grows. -/
theorem cell_word_rank_lt
    {e epsilon : ℝ} {m N cap : ℕ} {j : ActualExtendedThirdDyadicLabel m} {ps : List ℕ}
    (hN : 1 < N) (he : 0 ≤ e) (hε : 0 < epsilon)
    (hps : ps ∈ cellWords m N
      (roughPrimeUniverse N cap ((N : ℝ)^epsilon^2) ((N : ℝ)^thirdPrefixRho)) j)
    (hfit : wordFitsCell e m N j ps) :
    (ps.length : ℝ) < (VariableEnvelope.cap - 2*e) / epsilon^2 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hn
  have hsub := List.mem_sublists.mp (List.mem_toFinset.mp (mem_filter.mp hps).1)
  have hOwned := (mem_filter.mp hps).2.2
  have hLevel := physicalLevel_le_bufferedCap he (actualExtendedThirdOwnedCell_subset_physicalCell _ _ hOwned)
  have hProduct := List.prod_map_le_prod_map₀ (s := ps)
    (fun _ => (N : ℝ)^epsilon^2) (fun p : ℕ => (p : ℝ))
    (fun _ _ => Real.rpow_nonneg hNp.le _) (fun p hp => mem_roughPrimeUniverse_lower (hsub.subset hp))
  have hLower : ((N : ℝ)^epsilon^2)^ps.length ≤ (ps.prod : ℝ) := by
    simpa only [List.map_const', List.prod_replicate, actualNatList_cast_prod] using hProduct
  have hBound := hLower.trans_lt hfit.1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le] at hBound
  have hExp := (Real.rpow_lt_rpow_left_iff hn).mp hBound
  apply (lt_div_iff₀ (sq_pos_of_pos hε)).mpr
  linarith only [hExp, hLevel]

private theorem exists_three_cons {ps : List ℕ} (h : 3 ≤ ps.length) :
    ∃ p₀ p₁ p₂ tail, ps = p₀ :: p₁ :: p₂ :: tail := by
  cases ps with
  | nil => simp at h
  | cons p₀ ps =>
    cases ps with
    | nil => simp at h
    | cons p₁ ps =>
      cases ps with
      | nil => simp at h
      | cons p₂ tail => exact ⟨p₀,p₁,p₂,tail,rfl⟩

private theorem cell_word_iff {e h : ℝ} {m N cap : ℕ} {w z : ℝ}
    (hN : 1 < N) (he₀ : 0 < e) (he : e ≤ 1/384) (hm : actualExtendedThirdDyadicStep m ≤ e/2)
    {j : ActualExtendedThirdDyadicLabel m} (hj : j ∈ actualExtendedThirdCompactCells e h m)
    {ps : List ℕ} (hps : ps ∈ cellWords m N (roughPrimeUniverse N cap w z) j) :
    FirstExitValidSelection (actualExtendedThirdCompactUpperPolicy e h m N) [] true ps ↔
      wordFitsCell e m N j ps := by
  obtain ⟨hsub, hrank, hcell⟩ := mem_filter.mp hps
  have hw := List.mem_sublists.mp (List.mem_toFinset.mp hsub)
  obtain ⟨p₀,p₁,p₂,tail,rfl⟩ := exists_three_cons hrank
  have hs : rosserAncestor 3 (p₀ :: p₁ :: p₂ :: tail).reverse = [p₂,p₁,p₀] := by
    simp [rosserAncestor, List.reverse_cons, List.append_assoc, List.length_reverse]
  rw [hs] at hcell
  exact compact_word_valid_iff_cubes hN he₀ he hm hj hcell
    (fun p hp => mem_roughPrimeUniverse_prime (hw.subset hp))
    ((roughPrimeUniverse_pairwise_gt N cap w z).sublist hw)

/-- The full signed compact high-rank sum on the aligned presieve is the
literal sum over cells, prime words, and small factors. A cube-rejected
word contributes zero. The functional on the physical modulus is unchanged,
so the identity applies to both the count and the exact coprime mean. -/
theorem sum_attachedUpperCoefficient_high_rank_eq_cell_words
    {e h epsilon : ℝ} {m N : ℕ} (cap : ℕ → ℕ)
    (hN : 1 < N) (he₀ : 0 < e) (he : e ≤ 1/384)
    (hm : actualExtendedThirdDyadicStep m ≤ e/2)
    (halign : h + actualExtendedThirdDyadicStep m ≤ epsilon^2)
    (F : ℕ → ℂ) :
    let retain := fun T => actualExtendedThirdCompactUpperPolicy e h m T false
    let w := (N : ℝ)^epsilon^2
    let z := (N : ℝ)^thirdPrefixRho
    let L := (N : ℝ)^epsilon
    let S := actualSmallRosserSupport N (cap N) w
    let R := (fixedRoughSupport (retain N) N (cap N) w z).filter
      (fun d => 3 ≤ d.primeFactorsList.length)
    let C := actualExtendedThirdCompactCells e h m
    let carrier := roughPrimeUniverse N (cap N) w z
    (∑ q ∈ smallRoughModuli S R,
      (attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N q : ℂ) * F q) =
      ∑ a ∈ S, ∑ j ∈ C, ∑ ps ∈ cellWords m N carrier j,
        if wordFitsCell e m N j ps then
          (signAttachedCoefficient ((-1 : ℝ)^ps.length)
            (actualSmallRosserMinus N (cap N) w L a)
            (actualSmallRosserPlus N (cap N) w L a) : ℂ) * F (a*ps.prod)
        else 0 := by
  intro retain w z L S R C carrier
  let W := C.sigma (cellWords m N carrier)
  let good := W.filter (fun v => wordFitsCell e m N v.1 v.2)
  let prod := fun v : (Σ _ : ActualExtendedThirdDyadicLabel m, List ℕ) => v.2.prod
  let rho := attachedUpperCoefficient 1 thirdPrefixRho epsilon retain cap N
  have hword (v : Σ _ : ActualExtendedThirdDyadicLabel m, List ℕ) (hv : v ∈ W) : v.2 <+ carrier :=
    List.mem_sublists.mp (List.mem_toFinset.mp (mem_filter.mp (mem_sigma.mp hv).2).1)
  have hlen (ps : List ℕ) (hps : ps <+ carrier) : ps.prod.primeFactorsList.length = ps.length :=
    (Nat.primeFactorsList_unique (n := ps.prod) rfl
      (fun _ hp => mem_roughPrimeUniverse_prime (hps.subset hp))).length_eq.symm
  have hImage : good.image prod = R := by
    ext q
    constructor
    · intro hq
      obtain ⟨v, hv, hq⟩ := mem_image.mp hq
      obtain ⟨hW, hgood⟩ := mem_filter.mp hv
      obtain ⟨hj, hps⟩ := mem_sigma.mp hW
      have hsub := hword v hW
      have hValid := (cell_word_iff hN he₀ he hm hj hps).mpr hgood
      have hR : q ∈ fixedRoughSupport (retain N) N (cap N) w z := by
        rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
          (actualExtendedThirdCompactUpperPolicy e h m N)
          (actualExtendedThirdCompactUpperPolicy_even e h m N) N (cap N) w z]
        exact (mem_firstExitRetainedModuli_iff_validSelection _ _ _).mpr ⟨v.2,hsub,hValid,hq⟩
      refine mem_filter.mpr ⟨hR, ?_⟩
      rw [← hq, show prod v = v.2.prod from rfl, hlen v.2 hsub]
      exact (mem_filter.mp hps).2.1
    · intro hq
      obtain ⟨hR, hRank⟩ := mem_filter.mp hq
      rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
        (actualExtendedThirdCompactUpperPolicy e h m N)
        (actualExtendedThirdCompactUpperPolicy_even e h m N) N (cap N) w z] at hR
      obtain ⟨ps, hsub, hValid, hq⟩ :=
        (mem_firstExitRetainedModuli_iff_validSelection _ carrier q).mp hR
      rw [← hq, hlen ps hsub] at hRank
      obtain ⟨j, hj, ht⟩ :=
        P3BActualCompactPresieveAlignment.valid_word_third_active_of_presieve hN halign hsub hRank hValid
      have hc : ps ∈ cellWords m N carrier j := mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hsub),hRank,ht⟩
      have hGood := (cell_word_iff hN he₀ he hm hj hc).mp hValid
      exact mem_image.mpr ⟨⟨j,ps⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨hj,hc⟩, hGood⟩, hq⟩
  have hInj : Set.InjOn prod ↑good := by
    intro v hv v' hv' heq
    have hvW := (mem_filter.mp hv).1
    have hvW' := (mem_filter.mp hv').1
    have hSame : v.2 = v'.2 := word_eq_of_same_product (hword v hvW) (hword v' hvW') heq
    have hc := (mem_filter.mp (mem_sigma.mp hvW).2).2.2
    have hc' := (mem_filter.mp (mem_sigma.mp hvW').2).2.2
    rw [hSame] at hc
    have hJ : v.1 = v'.1 := actualExtendedThirdOwnedCell_unique hc hc'
    exact Sigma.ext hJ (heq_of_eq hSame)
  have hSmall (d : ℕ) (hd : d ∈ S) := actualSmallRosserSupport_smallPrimeSupportedAt N (cap N) w hd
  have hRough (d : ℕ) (hd : d ∈ R) :=
    fixedRoughSupport_roughPrimeSupportedAt (retain N) N (cap N) w z (mem_filter.mp hd).1
  have hTerm (a : ℕ) (ha : a ∈ S) (v : Σ _ : ActualExtendedThirdDyadicLabel m, List ℕ)
      (hv : v ∈ W) :
      rho (a * prod v) =
        if wordFitsCell e m N v.1 v.2 then
          signAttachedCoefficient ((-1 : ℝ)^v.2.length)
            (actualSmallRosserMinus N (cap N) w L a) (actualSmallRosserPlus N (cap N) w L a)
        else 0 := by
    obtain ⟨hj, hc⟩ := mem_sigma.mp hv
    obtain ⟨p₀,p₁,p₂,tail,hps⟩ := exists_three_cons (mem_filter.mp hc).2.1
    have hcell := (mem_filter.mp hc).2.2
    rw [hps] at hcell
    have heq : rosserAncestor 3 (p₀ :: p₁ :: p₂ :: tail).reverse = [p₂,p₁,p₀] := by
      simp [rosserAncestor, List.reverse_cons, List.append_assoc, List.length_reverse]
    rw [heq] at hcell
    have hsub := hword v hv
    rw [hps] at hsub
    simp only [prod, rho, hps, wordFitsCell]
    exact attachedUpperCoefficient_eq_cell_word_mask cap hN he₀ he hm hj hcell ha hsub
  change ∑ q ∈ smallRoughModuli S R, (rho q : ℂ) * F q = _
  unfold smallRoughModuli
  rw [sum_image (smallRough_mul_injOn hSmall hRough), smallRoughPairs, sum_product]
  apply sum_congr rfl
  intro a ha
  rw [← hImage, sum_image hInj]
  calc
    _ = ∑ v ∈ W, if wordFitsCell e m N v.1 v.2 then
        (signAttachedCoefficient ((-1 : ℝ)^v.2.length)
          (actualSmallRosserMinus N (cap N) w L a) (actualSmallRosserPlus N (cap N) w L a) : ℂ) *
          F (a * prod v) else 0 := by
      unfold good
      rw [sum_filter]
      apply sum_congr rfl
      intro v hv
      rw [hTerm a ha v hv]
      by_cases h : wordFitsCell e m N v.1 v.2 <;> simp only [h, if_true, if_false]
    _ = _ := by simp only [W, prod, sum_sigma]

end

end ImbalancedChen.P5Z.ActualCompactWordCoefficient
