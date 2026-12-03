import ImbalancedChen.P3BActualCompactWordCoefficient
import ImbalancedChen.Part3ActualRowZeroSmallKeyword
import ImbalancedChen.P3BAll16ComputedWNumeric

/-! The actual leading-slot branch of the compact F043 coefficient.
The leading slot is used both for a full-region row zero and for the
physical transition branch. The allocation depends on fine endpoints. -/
namespace ImbalancedChen.P5Z.ActualCompactLeadingWordMedium

noncomputable section
open Classical Filter
open scoped Topology
open Part3.ActualCompactAllRankSupport Part3.ActualWFineWordAdapter
open Part3.ActualWThreeCapacityRun Part3.ActualWResidualCompletion
open Part3.ActualWCloseFullRepair Part3.ActualWCloseSameKeyMonomials
open Part3.ActualWSameKeyMonomials Part3.ActualWSmallThirdAttachment
open Part3.ActualRowZeroSmallKeyword ActualCompactWordCoefficient
open VariableEnvelope
open U1011OriginalFifteenMediumNumericGates (NumericGates innerQuery)
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open private upper_set_iff_indexed from ImbalancedChen.P3BActualCompactWordCoefficient
open private coordinates_of_shape from ImbalancedChen.Part3ActualRowZeroSmallKeyword
open private numeric_of_local_reserves inner_query_range from ImbalancedChen.P3BAll16ComputedWNumeric

private theorem leading_cover {e : ℝ} {m : ℕ} {j : ActualExtendedThirdDyadicLabel m}
    (he₀ : 0 < e) (he : e ≤ 1 / 384) (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hj : (actualExtendedThirdPhysicalCell m j).Nonempty)
    (hlead : ¬ actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e ∨
      actualExtendedThirdLeastWinningIndex e m j = 0) :
    let θ := actualExtendedThirdPhysicalGamma e m j - e
    1 / 2 ≤ θ ∧ θ ≤ 5 / 8 ∧ actualExtendedThirdPhysicalLevel e m j + e ≤ θ ∧
      ∀ t ∈ actualExtendedThirdPhysicalCell m j, θ + e ≤ v (t 0) := by
  let θ := actualExtendedThirdPhysicalGamma e m j - e
  change 1 / 2 ≤ θ ∧ θ ≤ 5 / 8 ∧ actualExtendedThirdPhysicalLevel e m j + e ≤ θ ∧
    ∀ t ∈ actualExtendedThirdPhysicalCell m j, θ + e ≤ v (t 0)
  have hcap : actualExtendedThirdPhysicalLevel e m j + e ≤ θ := by
    have hp : actualExtendedThirdPhysicalLevel e m j ≤ actualExtendedThirdPhysicalGamma e m j - 2 * e :=
      min_le_right _ _
    dsimp [θ]
    linarith
  by_cases hf : actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e
  · have hw := hlead.resolve_left (not_not_intro hf)
    have hθ : θ = actualExtendedThirdBaseParameter e m j := by
      simp only [θ, actualExtendedThirdPhysicalGamma, if_pos hf, actualExtendedThirdBaseParameter]
    obtain ⟨hl, hu⟩ := actualExtendedThirdBaseParameter_range he₀ he hj hf
    refine ⟨by simpa only [hθ] using hl, by simpa only [hθ] using hu.le, hcap, ?_⟩
    intro t ht
    rw [hθ]
    have hpoint := actualExtendedThirdSelectedBase_pointwise (0 : Fin 6) hw ht
    exact hpoint
  · have hγ : actualExtendedThirdPhysicalGamma e m j =
        actualExtendedThirdCellInf m j (actualExtendedThirdRobustBaseBranch 0) := by
      rw [actualExtendedThirdPhysicalGamma, if_neg hf]
    have hp (t : Fin 3 → ℝ) (ht : t ∈ actualExtendedThirdPhysicalCell m j) :
        θ + e ≤ v (t 0) := by
      have hpoint := actualExtendedThirdCellInf_le
        (continuous_actualExtendedThirdRobustBaseBranch 0) ht
      have ht' : θ + e = actualExtendedThirdPhysicalGamma e m j := by dsimp [θ]; ring
      rw [ht', hγ]
      exact hpoint
    have hlo : (1 / 2 : ℝ) + e ≤ actualExtendedThirdPhysicalGamma e m j := by
      rw [hγ]
      apply le_csInf (hj.image _)
      rintro _ ⟨t, ht, rfl⟩
      change (1 / 2 : ℝ) + e ≤ v (t 0)
      have htl := (ht.1 0 (Set.mem_univ _)).1
      have htu := (ht.1 0 (Set.mem_univ _)).2.trans
        (actualExtendedThirdDyadic_bounds m j 0).2.2
      have hhi := actualExtendedThirdDyadicHi_eq_lo_add_step m j 0
      have hh := lt_of_not_ge hf
      rw [v_eq_min]
      apply le_min
      · dsimp [A]
        norm_num [mu] at hh
        linarith
      · norm_num [C, thirdPrefixRho] at *
        linarith
    obtain ⟨t, ht⟩ := hj
    have htu := (ht.1 0 (Set.mem_univ _)).2.trans
      (actualExtendedThirdDyadic_bounds m j 0).2.2
    have hθhi := (hp t ht).trans (min_le_left (A (t 0)) _)
    refine ⟨?_, ?_, hcap, hp⟩
    · dsimp [θ]
      linarith
    · norm_num [A, thirdPrefixRho] at htu hθhi
      linarith

/-- The three manuscript monomials at the integer target are returned
to all four strict local Medium size gates. The query shift and the
moving residue are paid with the same fixed surplus. -/
private theorem numeric_of_monomials {N : ℕ} {x U z κ δ a b c : ℝ}
    (hN : 0 < (N : ℝ)) (hx : 1 < x) (hU : 0 < U) (hz : 0 < z)
    (hδ : δ ≤ 1 / 128) (hzδ : z ≤ δ) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ (z / 2000) / 200)
    (hNx : (N : ℝ) ≤ x ^ (1 + κ)) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (haa : a ≤ innerQuery x U z)
    (hm : Monomials (N : ℝ) δ (innerQuery x U z) a b c) :
    NumericGates N x U a b c (z / 2000) := by
  have hx0 := zero_lt_one.trans hx
  have hδκ : 0 ≤ δ * κ := mul_nonneg (hz.le.trans hzδ) hκ₀
  have pay (s t : ℝ) (hs : 0 ≤ s) (hst : (1 + κ) * s ≤ t) :
      (N : ℝ) ^ s ≤ x ^ t := by
    calc
      (N : ℝ) ^ s ≤ (x ^ (1 + κ)) ^ s := Real.rpow_le_rpow hN.le hNx hs
      _ = x ^ ((1 + κ) * s) := (Real.rpow_mul hx0.le _ _).symm
      _ ≤ x ^ t := Real.rpow_le_rpow_of_exponent_le hx.le hst
  exact numeric_of_local_reserves hN hx hz hU rfl ha hb hc haa
    (hm.1.trans (pay _ _ (by linarith) (by nlinarith)))
    (hm.2.1.trans (pay _ _ (by linarith) (by nlinarith)))
    (hm.2.2.trans (pay _ _ (by linarith) (by nlinarith)))

private theorem compact_word_support
    {e epsilon : ℝ} {m N cap : ℕ} {j : ActualExtendedThirdDyadicLabel m}
    (p : Fin 3 → ℕ) (tail : List ℕ)
    (hword : p 0 :: p 1 :: p 2 :: tail ∈
      cellWords m N (roughPrimeUniverse N cap ((N : ℝ) ^ epsilon^2) ((N : ℝ)^thirdPrefixRho)) j)
    (hfit : wordFitsCell e m N j (p 0 :: p 1 :: p 2 :: tail)) :
    (∀ i, 0 < p i) ∧ actualSelectedPrimeCoordinates (N : ℝ) p ∈ actualExtendedThirdPhysicalCell m j ∧
      actualDwellSupport ((N : ℝ) ^ actualExtendedThirdPhysicalLevel e m j)
        (p 0 :: p 1 :: p 2 :: tail) := by
  let ps := p 0 :: p 1 :: p 2 :: tail
  obtain ⟨hmem, _, howned⟩ := Finset.mem_filter.mp hword
  have hsub := List.mem_sublists.mp (List.mem_toFinset.mp hmem)
  have hord := (roughPrimeUniverse_pairwise_gt _ _ _ _).sublist hsub
  have hprime (q : ℕ) (hq : q ∈ ps) := mem_roughPrimeUniverse_prime (hsub.subset hq)
  have hpos (i : Fin 3) : 0 < p i := (hprime _ (by fin_cases i <;> simp [ps])).pos
  have hphys := actualExtendedThirdOwnedCell_subset_physicalCell m j howned
  have hpt : actualSelectedPrimeCoordinates (N : ℝ) p ∈ actualExtendedThirdPhysicalCell m j := by
    rwa [coordinates_of_shape p (List.reverse_reverse ps)] at hphys
  exact ⟨hpos, hpt, upper_set_dwell_support ps hprime hord ((upper_set_iff_indexed ps hord).mpr hfit.2)⟩

private theorem fine_word_squares {N : ℕ} {mesh e lam theta : ℝ}
    (hN : 1 < N) (he : 0 < e) (hmesh : 0 ≤ mesh) (hlevel : lam + e ≤ theta)
    (labels ps : List ℕ) (hwidth : mesh * ((labels.length : ℝ) + 1) ≤ e / 2)
    (hbox : ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) labels)
    (hsupp : actualDwellSupport ((N : ℝ) ^ lam) ps) :
    actualDwellSupport ((N : ℝ) ^ (theta - e / 32))
      (labels.map (actualPrimeFineLabelIntegerUpper N mesh)) := by
  have hNr : 1 < (N : ℝ) := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  obtain ⟨pairs, hlabels, hvalues, hpairs⟩ :=
    atom_pairing (actualPrimeFineLabelFinset N mesh) labels ps hbox
  have hpLen : pairs.length = labels.length := by
    simpa only [List.length_map] using congrArg List.length hlabels
  have hsize (v : ℕ × ℕ) (hv : v ∈ pairs) :=
    fine_key_inflation (Nat.zero_lt_of_lt hN) (hpairs v hv)
  have hinflate := Part3.ActualCompactInitialSupport.physical_support_upper_local
    (R := labels.length) (x := (N : ℝ)) (lam := lam) (theta := theta - e / 32)
    hNp hNr hmesh Prod.snd (fun v : ℕ × ℕ => actualPrimeFineLabelIntegerUpper N mesh v.1)
    pairs hpLen.le hsize (by rwa [hvalues])
    (by rw [div_self (Real.log_pos hNr).ne', one_mul]; linarith)
  rwa [← hlabels, List.map_map]

private theorem squares_on_labels {D : ℝ} (upper : ℕ → ℕ) (labels : List ℕ)
    (h : actualDwellSupport D (labels.map upper)) :
    PrefixSquareBound (fun l => (upper l : ℝ)) D labels := by
  intro r hr
  have hrmap : r < (labels.map upper).length := by rwa [List.length_map]
  have hh := h r hrmap
  change (((labels.map upper).take r).map (fun q : ℕ => (q : ℝ))).prod *
    ((labels.map upper)[r]'hrmap : ℝ)^2 ≤ D at hh
  rw [List.getElem_map, ← List.map_take, List.map_map] at hh
  exact hh

private theorem eventually_inner_query_bounds {z C : ℝ} (hz : 0 < z)
    (hzmax : z ≤ 1 / 128) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, 1 < N ∧ ∀ {x U : ℝ},
      1 < x → x ≤ C * N → x ^ (2 * z) ≤ U → U ≤ x ^ (1 / 3 + z / 2) →
      1 ≤ innerQuery x U z ∧ innerQuery x U z ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
  have hAend := eventually_const_mul_rpow_le_rpow (C ^ (1 / 3 - z / 2))
    (show 1 / 3 - z / 2 < (1 / 3 : ℝ) by linarith)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hAend] with N hN hAend
  refine ⟨hN, ?_⟩
  intro x U hx hxN hlo hhi
  obtain ⟨hA, hAx⟩ := inner_query_range hx hz hlo hhi
  refine ⟨hA, hAx.trans ?_⟩
  calc
    x ^ (1 / 3 - z / 2) ≤ (C * (N : ℝ)) ^ (1 / 3 - z / 2) :=
      Real.rpow_le_rpow (zero_lt_one.trans hx).le hxN (by linarith)
    _ = C ^ (1 / 3 - z / 2) * (N : ℝ) ^ (1 / 3 - z / 2) :=
      Real.mul_rpow hC.le (Nat.cast_nonneg _)
    _ ≤ _ := hAend

private theorem medium_box_with_small {N cap : ℕ} {epsilon mesh e z x U κ : ℝ}
    (hN : 1 < N) (he : e ≤ 1 / 384) (hε₀ : 0 ≤ epsilon) (hε : epsilon ≤ e / 128)
    (hx : 1 < x) (hU : 0 < U) (hz : 0 < z) (hzmax : z ≤ e / 128)
    (hk₀ : 0 ≤ κ) (hk : κ ≤ (z / 2000) / 200) (hNx : (N : ℝ) ≤ x ^ (1 + κ))
    (labels : List ℕ) (out : Bins ℕ) (hperm : (flatten out).Perm labels) :
    let key := fun l => (actualPrimeFineLabelIntegerUpper N mesh l : ℝ)
    let A := innerQuery x U z
    let B₁ := wp key out.left
    let B₂ := wp key out.middle
    let B₃ := (N : ℝ) ^ epsilon * wp key out.right
    1 ≤ A → B₁ ≤ A → 1 ≤ B₁ → 1 ≤ B₂ → 1 ≤ wp key out.right →
    Monomials (N : ℝ) (e / 64) A B₁ B₂ (wp key out.right) →
    1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧ NumericGates N x U B₁ B₂ B₃ (z / 2000) ∧
      ∀ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) labels,
        ∀ a : ℕ,
          let w := (N : ℝ) ^ epsilon^2
          let L := (N : ℝ) ^ epsilon
          signAttachedCoefficient ((-1 : ℝ) ^ ps.length)
            (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) ≠ 0 →
        ∃ ls ms rs,
          ls ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.left ∧
          ms ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.middle ∧
          rs ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.right ∧
          ls.prod * ms.prod * (a * rs.prod) = a * ps.prod ∧
          (ls.prod : ℝ) ≤ B₁ ∧ (ms.prod : ℝ) ≤ B₂ ∧ (a * rs.prod : ℝ) ≤ B₃ := by
  intro key A B₁ B₂ B₃ hA haA ha hb hc hmono
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hNp := zero_lt_one.trans hNr
  have hAp := zero_lt_one.trans_le hA
  have hpow := Real.rpow_pos_of_pos hNp epsilon
  have hpow₁ : 1 ≤ (N : ℝ) ^ epsilon := Real.one_le_rpow hNr.le hε₀
  have hc₁ : 1 ≤ B₃ := by
    change 1 ≤ (N : ℝ) ^ epsilon * wp key out.right
    exact one_le_mul_of_one_le_of_one_le hpow₁ hc
  have hmono' : Monomials (N : ℝ) (e / 128) A B₁ B₂ B₃ := by
    have hattach := third_attachment_monomials hNr hAp (zero_lt_one.trans_le ha)
      (zero_lt_one.trans_le hb) (zero_lt_one.trans_le hc) hpow le_rfl
      (hε.trans (by linarith : e / 128 ≤ e / 64)) hmono
    simpa only [show (e / 64) / 2 = e / 128 by ring] using hattach
  have hnum : NumericGates N x U B₁ B₂ B₃ (z / 2000) :=
    numeric_of_monomials hNp hx hU hz (by linarith) hzmax hk₀ hk hNx
      (zero_lt_one.trans_le ha) (zero_lt_one.trans_le hb) (zero_lt_one.trans_le hc₁) haA hmono'
  refine ⟨ha, hb, hc₁, hnum, ?_⟩
  intro qs hqs a w L haActive
  have haSize : (a : ℝ) ≤ (N : ℝ) ^ epsilon := by
    apply le_of_lt
    simp only [signAttachedCoefficient, mul_ne_zero_iff] at haActive
    split_ifs at haActive with hp
    · exact (actualSmallRosserPlus_active haActive.2).2.1
    · exact (actualSmallRosserMinus_active haActive.2).2.1
  obtain ⟨ls, ms, rs, hls, hms, hrs, hprod, hL, hM, hR⟩ :=
    whole_atom_same_bins N mesh hperm qs hqs
  refine ⟨ls, ms, rs, hls, hms, hrs, ?_, hL, hM, ?_⟩
  · rw [← hprod]
    ring
  · exact mul_le_mul haSize hR (Nat.cast_nonneg _) hpow.le


/-- For an occupied fine-label box of the actual leading-slot branch,
the computed partition gives all four Medium size inequalities at the
box endpoints. The group-three endpoint includes the full original
small-Rosser cutoff and serves either sign of the original attachment. -/
theorem eventually_actual_compact_leading_word_medium
    {e mesh epsilon z κ C : ℝ} {m : ℕ}
    (he₀ : 0 < e) (he : e ≤ 1 / 384)
    (hm : actualExtendedThirdDyadicStep m ≤ e / 32)
    (hmesh₀ : 0 ≤ mesh) (hmesh : mesh ≤ e / 64)
    (hε₀ : 0 ≤ epsilon) (hε : epsilon ≤ e / 128)
    (hz : 0 < z) (hzmax : z ≤ e / 128) (hC : 0 < C)
    (hk₀ : 0 ≤ κ) (hk : κ ≤ (z / 2000) / 200)
    : ∀ᶠ N : ℕ in atTop, ∀ {x U : ℝ} {cap : ℕ},
    1 < x → x ≤ C * N → (N : ℝ) ≤ x ^ (1 + κ) →
    x ^ (2 * z) ≤ U → U ≤ x ^ (1 / 3 + z / 2) →
    ∀ {j : ActualExtendedThirdDyadicLabel m},
    (¬ actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e ∨
      actualExtendedThirdLeastWinningIndex e m j = 0) →
    ∀ (p : Fin 3 → ℕ) (tail : List ℕ) (label : ℕ) (rest : List ℕ),
    mesh * (((label :: rest).length : ℝ) + 1) ≤ e / 2 →
    p 0 :: p 1 :: p 2 :: tail ∈
      cellWords m N (roughPrimeUniverse N cap ((N : ℝ) ^ epsilon^2) ((N : ℝ)^thirdPrefixRho)) j →
    wordFitsCell e m N j (p 0 :: p 1 :: p 2 :: tail) →
    p 0 :: p 1 :: p 2 :: tail ∈
      actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) (label :: rest) →
    let D := (N : ℝ) ^ (actualExtendedThirdPhysicalGamma e m j - e - e / 32)
    let out := closeSlots N mesh D (innerQuery x U z) label rest
    let key := fun l => (actualPrimeFineLabelIntegerUpper N mesh l : ℝ)
    let B₁ := wp key out.left
    let B₂ := wp key out.middle
    let B₃ := (N : ℝ) ^ epsilon * wp key out.right
    (flatten out).Perm (label :: rest) ∧
      1 ≤ B₁ ∧ 1 ≤ B₂ ∧ 1 ≤ B₃ ∧ NumericGates N x U B₁ B₂ B₃ (z / 2000) ∧
      ∀ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) (label :: rest),
        ∀ a : ℕ,
          let w := (N : ℝ) ^ epsilon^2
          let L := (N : ℝ) ^ epsilon
          signAttachedCoefficient ((-1 : ℝ) ^ ps.length)
            (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) ≠ 0 →
        ∃ ls ms rs,
          ls ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.left ∧
          ms ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.middle ∧
          rs ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N mesh) out.right ∧
          ls.prod * ms.prod * (a * rs.prod) = a * ps.prod ∧
          (ls.prod : ℝ) ≤ B₁ ∧ (ms.prod : ℝ) ≤ B₂ ∧ (a * rs.prod : ℝ) ≤ B₃ := by 
  have hzsmall : z ≤ 1 / 128 := by linarith
  filter_upwards [eventually_inner_query_bounds hz hzsmall hC] with N hN
  intro x U cap hx hxN hNx hlo hhi j hbranch p tail label rest hwidth hword hfit hbox D out key B₁ B₂ B₃
  let ps := p 0 :: p 1 :: p 2 :: tail
  let A := innerQuery x U z
  let θ := actualExtendedThirdPhysicalGamma e m j - e
  obtain ⟨hUlo, hUhi⟩ := hN.2 hx hxN hlo hhi
  have hU : 0 < U := (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le hlo
  obtain ⟨hpos, hpt, hsupp⟩ := compact_word_support p tail hword hfit
  obtain ⟨hθlo, hθhi, hlevel, hθp⟩ := leading_cover he₀ he hm ⟨_, hpt⟩ hbranch
  have hlabel : p 0 ∈ actualPrimeFineLabelFinset N mesh label := by
    obtain ⟨⟨r, rs⟩, hr, heq⟩ := Finset.mem_image.mp hbox
    obtain ⟨hrp, _⟩ := List.cons.inj heq
    exact hrp ▸ (Finset.mem_product.mp hr).1
  have htent : θ + e / 2 ≤ v (actualSelectedPrimeCoordinates (N : ℝ) p 0) :=
    (show θ + e / 2 ≤ θ + e by linarith).trans (hθp _ hpt)
  obtain ⟨hheadlo, hheadhi⟩ := fine_head_bounds_of_tent hN.1 he₀ hmesh p hpos label hlabel htent
  have hsquares := squares_on_labels _ _ (fine_word_squares hN.1 he₀ hmesh₀ hlevel _ ps hwidth hbox hsupp)
  obtain ⟨hperm, haA, ha, hb, hc, hmono⟩ := head_program_key_monomials
    N mesh e θ A hN.1 he₀ he hθlo hθhi label rest ps hbox hUlo hUhi hheadlo hheadhi hsquares
  exact ⟨hperm, medium_box_with_small hN.1 he hε₀ hε hx hU hz hzmax hk₀ hk hNx _ out hperm
    hUlo haA ha hb hc hmono⟩

end
end ImbalancedChen.P5Z.ActualCompactLeadingWordMedium
