import ImbalancedChen.P3BAll16ComputedWEndpoints
import ImbalancedChen.P3BAll16ComputedWNumeric
import ImbalancedChen.ActualSelectedPairFactorization

/-! F043's fifteen selected-mask cases use exactly the three computed
groups of the original whole cell. The selected case and its full-word
repair both retain the original rough and common-beta supports. -/

namespace ImbalancedChen.P5Z.All16ComputedWholeWordAssignment
noncomputable section
open Classical Finset
open scoped BigOperators
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates U1011OriginalSixteenNearCapBoxProfiles
open All16MarkedCommonFineSource All16MarkedFineScalarBudget SelectedRealEndpointSupport
open OriginalNearCapRealEndpointGeometry ActualInnerWholeEndpointCapacity
open PresievedRoughSlotAffineGates PresievedRoughGateMeshReserve PresievedRoughEndpointAllocation
open UniqueHalfOpenDyadicFactors ActualSmallBetaMonomialCost
open MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
open private mapped_support append_support from ImbalancedChen.P3BAll16ComputedWEndpoints
set_option autoImplicit false

private theorem sum_front_filter (u : LogFour) (P : Fin 4 → Bool) :
    ((front.filter P).map u).sum = ∑ i : Fin 4, if P i then u i else 0 := by
  simp only [front, Fin.sum_univ_four, List.filter_cons, List.filter_nil]
  repeat' split <;> simp_all [add_assoc]

private theorem selected_endpoint {N : ℕ} (hN : 1 < N)
    (p : Policy) (u : LogFour) {r : ℕ} (v : Fin r → ℝ) :
    ((SelectedRealWholeAtomGroups.selectedLabels p r).map
      (SelectedRealWholeAtomGroups.weight N u v)).prod =
      SelectedRealWholeAtomGroups.middleEndpoint N p u := by
  simpa only [SelectedRealWholeAtomGroups.selectedLabels, selectedFront,
    SelectedRealWholeAtomGroups.weight, SelectedRealWholeAtomGroups.middleEndpoint,
    List.map_map, Function.comp_def, exponent, Sum.elim_inl, sum_front_filter, decide_eq_true_eq,
    selectedMass] using
    endpoint_list_product hN u (front.filter (fun i => decide (Selected p i)))

private theorem remaining_take (p : Policy) {i : ℕ} (hi : i < (remainderFront p).length) :
    (remainderFront p).take i = front.filter
      (fun j => decide (j.val < (remainderFront p)[i].val ∧ ¬ Selected p j)) := by
  let l := remainderFront p
  let P : Fin 4 → Bool := fun j => decide (j.val < l[i].val)
  have hSorted : l.Pairwise (fun a b => a.val < b.val) := by
    have h : front.Pairwise (fun a b : Fin 4 => a.val < b.val) := by decide
    exact h.filter _
  have hTake : (l.take i).filter P = l.take i := by
    apply List.filter_eq_self.mpr
    intro j hj
    obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hj
    have hki : k < i := by
      rw [List.length_take, min_eq_left hi.le] at hk
      exact hk
    rw [List.getElem_take] at hEq
    rw [← hEq]
    exact decide_eq_true ((List.pairwise_iff_getElem.mp hSorted) _ _ (hki.trans hi) hi hki)
  have hDrop : (l.drop i).filter P = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hj
    have hk' : i+k < l.length := by rw [List.length_drop] at hk; omega
    rw [List.getElem_drop] at hEq
    rw [← hEq]
    have hn : ¬l[i+k].val < l[i].val := by
      by_cases hk0 : k = 0
      · subst k
        simp
      · exact not_lt_of_ge ((List.pairwise_iff_getElem.mp hSorted) _ _ hi hk' (by omega)).le
    simpa [P] using hn
  have h := congrArg (List.filter P) (List.take_append_drop i l)
  rw [List.filter_append, hTake, hDrop, List.append_nil] at h
  rw [h]
  unfold l remainderFront
  rw [List.filter_filter]
  congr 1
  funext j
  simp [P, l, remainderFront, Bool.and_comm]

private theorem selected_remainder_dwell {r N : ℕ} (hN : 1 < N)
    (p : Policy) (u : LogFour) (v : Fin r → ℝ) (level ell : ℝ)
    (hs : ∀ j : Fin 4, ¬ Selected p j → selectedSquare p j u ≤ level)
    (hv0 : ∀ i, 0 ≤ v i) (hvanti : Antitone v)
    (hcubes : ∀ i : Fin r, Even i.val → cube v i < ell)
    (hbudget : (∑ i : Fin 4, u i) + ell ≤ level) :
    PrefixSquareBound (SelectedRealWholeAtomGroups.weight N u v)
      ((N : ℝ)^level / SelectedRealWholeAtomGroups.middleEndpoint N p u)
      (remainingLabels p r) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let s := selectedMass p u
  change PrefixSquareBound _ ((N : ℝ)^level / (N : ℝ)^s) _
  rw [← Real.rpow_sub hn]
  let l := remainderFront p
  let weight := SelectedRealWholeAtomGroups.weight N u v
  have hFront : PrefixSquareBound weight ((N : ℝ)^(level-s)) (l.map Sum.inl) := by
    apply mapped_support Sum.inl
    change PrefixSquareBound (fun i => (N : ℝ)^u i) _ l
    apply log_squares_support hN
    intro i hi
    have hnot : ¬ Selected p l[i] := by
      have hm : l[i] ∈ l := List.getElem_mem hi
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    have h := hs l[i] hnot
    rw [remaining_take p hi, sum_front_filter]
    simpa only [decide_eq_true_eq] using
      (show (∑ j : Fin 4, if j.val < l[i].val ∧ ¬ Selected p j then u j else 0) + 2*u l[i] ≤ level-s by
        unfold selectedSquare at h
        dsimp [s]
        linarith)
  have hTail := mapped_support Sum.inr weight _ _ (endpoints_original_dwell hN v ell hv0 hvanti hcubes)
  have hSum : (l.map u).sum + s = ∑ i : Fin 4, u i := by
    have hp := ((front_partition p).map u).sum_eq
    rw [List.map_append, List.sum_append] at hp
    change ((selectedFront p).map u).sum + (l.map u).sum = (front.map u).sum at hp
    rw [selectedFront, sum_front_filter] at hp
    have he : (front.map u).sum = ∑ i : Fin 4, u i := by
      simp [front, Fin.sum_univ_four, add_assoc]
    rw [he] at hp
    simpa only [s, selectedMass, decide_eq_true_eq, add_comm] using hp
  change PrefixSquareBound weight _ (l.map Sum.inl ++ (List.finRange r).map Sum.inr)
  apply append_support weight _ _ _ _ hFront hTail
  · apply List.prod_nonneg
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact Real.rpow_nonneg hn.le _
  · have he : ((l.map Sum.inl).map weight).prod = (N : ℝ)^(l.map u).sum := by
      simpa only [List.map_map, Function.comp_def, weight, SelectedRealWholeAtomGroups.weight,
        exponent, Sum.elim_inl] using endpoint_list_product hN u l
    rw [he, ← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
    linarith only [hbudget, hSum]

private theorem selected_monomials {r N : ℕ} (hN : 1 < N)
    (p : Policy) (u : LogFour) (v : Fin r → ℝ) {θ d κ A : ℝ}
    (hd : 0 < d) (hdmax : d ≤ 3/4096) (hκ : κ ≤ d/64)
    (hθ : 1/2 < θ) (hp : p.val < 15) (hcap : θ + 60*d ≤ cap p u)
    (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ)^(1/3 : ℝ))
    (hFull : PrefixSquareBound (SelectedRealWholeAtomGroups.weight N u v)
      ((N : ℝ)^(θ-2*d)) (wholeLabels r))
    (hRem : PrefixSquareBound (SelectedRealWholeAtomGroups.weight N u v)
      ((N : ℝ)^(θ-2*d) / SelectedRealWholeAtomGroups.middleEndpoint N p u)
      (remainingLabels p r)) :
    let g := SelectedRealWholeAtomGroups.groups N p u v (θ-2*d) A
    let w := SelectedRealWholeAtomGroups.weight N u v
    let a := (g.1.map w).prod
    let b := (g.2.1.map w).prod
    let c := (g.2.2.map w).prod
    a ≤ A ∧ A^2*b*c^2 ≤ (N : ℝ)^(1-4*d) ∧
      (N : ℝ)^(7*(1+3*κ)/32)*A*a*b^5*c^2 ≤ (N : ℝ)^(2-4*d) ∧
      (A*c/b)^(7/16 : ℝ)*A*a*b^5*c^2 ≤ (N : ℝ)^(2-39*d/8) := by
  let s := selectedMass p u
  let b₀ := SelectedRealWholeAtomGroups.middleEndpoint N p u
  let D := (N : ℝ)^(θ-2*d)
  let w := SelectedRealWholeAtomGroups.weight N u v
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hbp : 0 < b₀ := Real.rpow_pos_of_pos hn0 _
  have hDp : 0 < D := Real.rpow_pos_of_pos hn0 _
  have hpw (l : List (Fin 4 ⊕ Fin r)) : 0 < (l.map w).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Real.rpow_pos_of_pos hn0 _
  have hcap' : θ + 60*d ≤ min ((1+s)/2) (57/64-(3/2 : ℝ)*s) := by
    simpa only [cap, if_pos hp, s] using hcap
  have hcap1 := hcap'.trans (min_le_left _ _)
  have hcap2 := hcap'.trans (min_le_right _ _)
  have hθmax : θ ≤ 153/256 := by linarith only [hcap1,hcap2,hd]
  have hLow : (N : ℝ)^(2*θ-1) ≤ b₀ :=
    Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hcap1,hd])
  have hUp : b₀ ≤ (N : ℝ)^actualSelectedSubproductUpper (1+3*κ) θ := by
    apply Real.rpow_le_rpow_of_exponent_le hn.le
    dsimp [s, actualSelectedSubproductUpper] at hcap2 ⊢
    apply le_min
    · linarith only [hcap2,hθmax,hd]
    · linarith only [hcap2,hκ,hd]
  dsimp only
  by_cases hg : 1 ≤ D/(A*b₀)
  · let ac := actualTwoCapacityGreedy w A (remainingLabels p r)
    have hAB : A*(D/(A*b₀)) = D/b₀ := by field_simp [hAp.ne',hbp.ne']
    have hs : PrefixSquareBound w (A*(D/(A*b₀))) (remainingLabels p r) := by
      rw [hAB]
      exact hRem
    obtain ⟨_, ha, hc⟩ := actualTwoCapacityGreedy_correct w hA hg (remainingLabels p r) hs
    have hc' : A*b₀*(ac.2.map w).prod ≤ D :=
      (le_div_iff₀ (mul_pos hAp hbp)).mp hc |>.trans_eq' (by ring)
    have h := selectedPair_monomials (α := 1+3*κ) hn hAp (hpw ac.1) hbp (hpw ac.2)
      hc' hLow hUp ha
    simpa only [SelectedRealWholeAtomGroups.groups, show 1 ≤
        (N : ℝ)^(θ-2*d)/(A*SelectedRealWholeAtomGroups.middleEndpoint N p u) from hg,
      if_true, selected_endpoint hN, b₀, w, ac] using And.intro ha h
  · let B := D/A
    let ab := actualTwoCapacityGreedy w A (wholeLabels r)
    have hAB : A*B = D := by dsimp [B]; field_simp
    have hDlo : A*(N : ℝ)^(2*θ-1) ≤ D := by
      calc
        _ ≤ (N : ℝ)^(1/3 : ℝ)*(N : ℝ)^(2*θ-1) :=
          mul_le_mul_of_nonneg_right hAupper (Real.rpow_nonneg hn0.le _)
        _ = (N : ℝ)^(1/3+(2*θ-1)) := (Real.rpow_add hn0 _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hθmax,hdmax])
    have hBlo : (N : ℝ)^(2*θ-1) ≤ B := by
      exact (le_div_iff₀ hAp).mpr (by simpa only [mul_comm] using hDlo)
    have hB : 1 ≤ B := (Real.one_le_rpow hn.le (by linarith only [hθ])).trans hBlo
    have hBp : 0 < B := zero_lt_one.trans_le hB
    have hBup : B ≤ b₀ := by
      apply (div_le_iff₀ hAp).mpr
      exact le_of_lt (by
        have ltD := (div_lt_iff₀ (mul_pos hAp hbp)).mp (lt_of_not_ge hg)
        simpa only [one_mul, mul_comm] using ltD)
    have hs : PrefixSquareBound w (A*B) (wholeLabels r) := by rw [hAB]; exact hFull
    obtain ⟨_, ha, hb⟩ := actualTwoCapacityGreedy_correct w hA hB (wholeLabels r) hs
    let a := (ab.1.map w).prod
    let b := (ab.2.map w).prod
    have haP : 0 < a := hpw _
    have hbP : 0 < b := hpw _
    have h := selectedPair_monomials (α := 1+3*κ) (c := 1) hn hAp haP hBp zero_lt_one
      (by simpa only [mul_one] using hAB.le) hBlo (hBup.trans hUp) ha
    have hpow (y : ℝ) (hy : 0 < y) :
        (A/y)^(7/16 : ℝ)*A*a*y^5 = A^(7/16 : ℝ)*A*a*y^(73/16 : ℝ) := by
      rw [Real.div_rpow hAp.le hy.le, show (73/16 : ℝ) = 5-7/16 by norm_num,
        Real.rpow_sub hy, Real.rpow_ofNat]
      ring
    have hthird :
        (A/b)^(7/16 : ℝ)*A*a*b^5 ≤ (A/B)^(7/16 : ℝ)*A*a*B^5 := by
      rw [hpow b hbP,hpow B hBp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbP.le hb (by norm_num)) (by positivity)
    have h₁ : A^2*b ≤ (N : ℝ)^(1-4*d) :=
      (mul_le_mul_of_nonneg_left hb (sq_nonneg A)).trans (by simpa only [one_pow,mul_one] using h.1)
    have h₂ : (N : ℝ)^(7*(1+3*κ)/32)*A*a*b^5 ≤ (N : ℝ)^(2-4*d) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbP.le hb 5) (by positivity)).trans
        (by simpa only [one_pow,mul_one] using h.2.1)
    have h₃ := hthird.trans (by simpa only [one_pow,mul_one] using h.2.2)
    simpa only [SelectedRealWholeAtomGroups.groups, show ¬ 1 ≤
        (N : ℝ)^(θ-2*d)/(A*SelectedRealWholeAtomGroups.middleEndpoint N p u) from hg, if_false,
      List.map_nil, List.prod_nil, one_pow, mul_one, w, ab, a, b] using ⟨ha,h₁,h₂,h₃⟩

/-- Original selected-mask numerical licence on the exact three computed
factor words of a certified cell, including the complete small beta factor. -/
theorem actual_computed_selected_beta_monomials {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho epsilon : ℝ} {M : Set (ℝ × ℝ)}
    (k : Key n m r) (h : WholeCell eta rho M k.1 k.2.1 k.2.2)
    (hp : (ownerPolicy k).val < 15)
    (hmesh : logPrimeMeshStep 0 1 m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta)
    (hwidth : roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ)^(1/3 : ℝ))
    {κ : ℝ} (hκ : κ ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)/64)
    (hepsilon : epsilon ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ)/4) :
    let g := labelGroups n N m r eta A k
    let a := labelEndpoint N m g.1
    let b := labelEndpoint N m g.2.1
    let C := (N : ℝ)^epsilon * labelEndpoint N m g.2.2
    let d : ℝ := (delta (ownerPolicy k) (ownerBox k) eta : ℝ)
    a ≤ A ∧ A^2*b*C^2 ≤ (N : ℝ)^(1-3*d) ∧
      (N : ℝ)^(7*(1+3*κ)/32)*A*a*b^5*C^2 ≤ (N : ℝ)^(2-3*d) ∧
      (A*C/b)^(7/16 : ℝ)*A*a*b^5*C^2 ≤ (N : ℝ)^(2-4*d) := by
  let B := ownerBox k
  let p := ownerPolicy k
  let u := logPrimeMeshHi 0 1 m k.2.1
  let v := logPrimeMeshHi 0 1 m k.2.2
  let d : ℝ := delta p B eta
  let θ : ℝ := nu p B eta
  let ell : ℝ := (physicalResidual p B eta : ℝ)+roughWidth r m
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < N := zero_lt_one.trans hn
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n k.1
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n k.1 3
  have ht : wholeBoxEligibleTest p B = true :=
    (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B h.tag).2
  have hLoCell : logPrimeMeshLo 0 1 m k.2.1 ∈ cell 0 1 m k.2.1 := by
    apply mem_logPrimeMeshCell.mpr
    intro i
    exact ⟨le_rfl,(logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m k.2.1 i).2.1⟩
  have howner := U1011OriginalFifteenNativeGridCells.cell_subset_closed_box n k.1 (h.owner hLoCell)
  have hlo : ∀ i, (B.lo i : ℝ) ≤ u i := fun i => (howner.1 i).trans
    (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m k.2.1 i).2.1.le
  have hhi : ∀ i, u i ≤ (B.hi i : ℝ)+endpointPadding p B eta := by
    intro i
    dsimp only [u]
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add (howner.2 i) hmesh
  obtain ⟨hCap,hFull,hSum,hSel⟩ := actual_padded_endpoint_reserves p B eta hv hw ht heta u hlo hhi hwidth
  have hd : 0 < d := by
    change (0 : ℝ) < (delta p B eta : ℝ)
    exact_mod_cast (rational_parameters p B eta hv hw ht heta).2.2.1
  let l : LogFour := fun i => (B.lo i : ℝ)
  have hlB : l ∈ B.region := ⟨fun _ => le_rfl, fun i => (Rat.cast_le (K := ℝ)).mpr (hv i)⟩
  obtain ⟨hθ,hdmax,_,_,_⟩ := whole_box_nearcap_margins p B eta hv hw ht heta l hlB
  obtain ⟨hv0,hanti,hcube⟩ := actual_inner_endpoint_inputs (cellEll n eta k.1) h.inner
  have hCube : ∀ i : Fin r, Even i.val → cube v i < ell := hcube
  have hSum' : (∑ i : Fin 4, u i)+ell ≤ θ-2*d := by
    dsimp only [ell,θ,d]
    linarith only [hSum,hd]
  have hFull' : ∀ j : Fin 4, fullSquare j u ≤ θ-2*d := by
    intro j; linarith only [hFull j,hd]
  have hSel' : ∀ j : Fin 4, ¬ Selected p j → selectedSquare p j u ≤ θ-2*d := by
    rw [if_pos hp] at hSel
    intro j hj; linarith only [hSel j hj,hd]
  have hfull := original_full_endpoint_append_support hN u v (θ-2*d) ell hFull'
    hv0 hanti hCube hSum'
  have hrem := selected_remainder_dwell hN p u v (θ-2*d) ell hSel'
    hv0 hanti hCube hSum'
  let g := SelectedRealWholeAtomGroups.groups N p u v (θ-2*d) A
  let weight := SelectedRealWholeAtomGroups.weight N u v
  let a := (g.1.map weight).prod
  let b := (g.2.1.map weight).prod
  let c := (g.2.2.map weight).prod
  obtain ⟨ha,h₁,h₂,h₃⟩ := selected_monomials hN p u v hd hdmax hκ hθ hp hCap.le
    hA hAupper hfull hrem
  have hwPos (xs : List (Fin 4 ⊕ Fin r)) : 0 < (xs.map weight).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Real.rpow_pos_of_pos hn0 _
  have ePos : 0 < (N : ℝ)^epsilon := Real.rpow_pos_of_pos hn0 _
  obtain ⟨h₁',h₂',h₃'⟩ := third_factor_beta_cost (epsilon := epsilon) hn
    (zero_lt_one.trans_le hA) (hwPos g.1) (hwPos g.2.1) (hwPos g.2.2) ePos le_rfl h₁ h₂ h₃
  have hstep (x : Fin 4 ⊕ Fin r) :
      labelUpper N m (occurrenceLabels k.2.1 k.2.2 x) = weight x := by
    cases x <;> rfl
  have hpW : p ≠ wPolicy := by
    intro e
    have h : p.val < 15 := hp
    rw [e] at h
    exact (by decide : ¬ wPolicy.val < 15) h
  have hLengths (xs : List (Fin 4 ⊕ Fin r)) :
      labelEndpoint N m (xs.map (occurrenceLabels k.2.1 k.2.2)) = (xs.map weight).prod := by
    simp only [labelEndpoint,List.map_map,Function.comp_def,hstep]
  dsimp only
  simp only [labelGroups,occurrenceGroups,show ownerPolicy k ≠ wPolicy from hpW,if_false]
  change (labelEndpoint N m (g.1.map _) ≤ A) ∧ _ 
  simp only [hLengths]
  exact ⟨ha,
    h₁'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hepsilon,hd])),
    h₂'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hepsilon,hd])),
    h₃'.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hepsilon,hd]))⟩

end
end ImbalancedChen.P5Z.All16ComputedWholeWordAssignment

namespace ImbalancedChen.P5Z.All16ComputedWholeWordAssignment
noncomputable section
open Classical Filter Topology
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates U1011OriginalSixteenNearCapBoxProfiles
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open OriginalNearCapRealEndpointGeometry ActualInnerWholeEndpointCapacity
open PresievedRoughGateMeshReserve OriginalCommonBetaActualParameters
open U1011OriginalFifteenMediumNumericGates
open private eventually_power_in_chart inner_query_range numeric_of_local_reserves
  from ImbalancedChen.P3BAll16ComputedWNumeric
set_option autoImplicit false

private theorem all_owner_mesh_costs (n R : ℕ) (eta : ℚ) (heta : 0 < eta) :
    ∀ᶠ m : ℕ in atTop, ∀ c : CoarseGrid n,
      let B := U1011OriginalFifteenNativeGridCells.gridBox n c
      let p := U1011OriginalSixteenStaticNativeCompiler.boxPolicy B
      U1011OriginalSixteenStaticCellWinner.chosenTag B ≠ 0 →
      logPrimeMeshStep 0 1 m ≤ endpointPadding p B eta ∧
        ∀ r ≤ R, roughWidth r m ≤ (delta p B eta : ℝ) := by
  apply eventually_all.mpr
  intro c
  let B := U1011OriginalFifteenNativeGridCells.gridBox n c
  let p := U1011OriginalSixteenStaticNativeCompiler.boxPolicy B
  by_cases ht : U1011OriginalSixteenStaticCellWinner.chosenTag B = 0
  · exact Eventually.of_forall (fun _ h => (h ht).elim)
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n c
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n c 3
  have hc := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate B ht).2
  have hd : (0 : ℝ) < (delta p B eta : ℝ) := by
    exact_mod_cast (rational_parameters p B eta hv hw hc heta).2.2.1
  have hp := (endpointPadding_positive p B eta hv hw hc heta).1
  have hlim : Tendsto (fun m => (R+3 : ℝ)*logPrimeMeshStep 0 1 m) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_logPrimeMeshStep 0 1).const_mul (R+3 : ℝ)
  filter_upwards [(tendsto_logPrimeMeshStep 0 1).eventually (gt_mem_nhds hp),
    hlim.eventually (gt_mem_nhds hd)] with m hm hw
  refine fun _ => ⟨hm.le, ?_⟩
  intro r hr
  have hr' : (r : ℝ) ≤ R := by exact_mod_cast hr
  exact (mul_le_mul_of_nonneg_right (by linarith : (r+3 : ℝ) ≤ R+3)
    (logPrimeMeshStep_pos (by norm_num : (0 : ℝ) < 1) m).le).trans hw.le

/-- The common beta choice lies inside the actual rough cutoff of each
certified marked cell. -/
theorem all16_cell_cutoff_of_budget {n m r : ℕ} {eta : ℚ} {nu eps : ℝ}
    {M : Set (ℝ × ℝ)} (k : Key n m r)
    (hcell : WholeCell eta (nu*eps^2) M k.1 k.2.1 k.2.2)
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu) :
    nu*eps^2 ≤ cellZeta n eta k.1 := by
  have hs := (U1011OriginalSixteenCommonSmallParameters.mem_selectedCells k.1).mpr hcell.tag
  have hCut : (cutoffMin n eta : ℝ) ≤ cellZeta n eta k.1 := by
    change _ ≤ (cellCutoff n eta k.1 : ℝ)
    exact_mod_cast cutoffMin_le_cell eta k.1 hs
  have he₁ : eps < (1/8 : ℝ) := he.trans_le (min_le_left _ _)
  have he₂ := (lt_div_iff₀ hnu).mp (he.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  calc
    _ ≤ nu*eps := by
      nlinarith only [mul_nonneg hnu.le (mul_nonneg heps.le (show 0 ≤ 1-eps by linarith))]
    _ ≤ (cutoffMin n eta : ℝ) := by linarith
    _ ≤ _ := hCut

/-- The numeric F041 gates for the actual three computed ALL16 endpoint
lengths. Both smallest scales are chosen before the cell, rank and owner.
The original common-beta choice pays the factor-3 inflation. -/
theorem exists_computed_all16_medium_numeric_threshold
    (n R : ℕ) (eta : ℚ) (heta : 0 < eta) {nu eps : ℝ}
    (hnu : 0 < nu) (heps : 0 < eps) (he : eps < epsilonBudget n eta nu)
    {c C kappa trim : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hkap : 0 < kappa)
    (hsmall : kappa ≤ sigma n eta/200) (htrim : 0 < trim)
    (hreserve : trim < kappa/(4*(1+kappa))) :
    ∃ N₀ m₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ x : ℝ, c*(N : ℝ)^(1-trim) ≤ x → x ≤ C*N →
      1 < x ∧ C⁻¹*x ≤ N ∧ (N : ℝ) ≤ x^(1+kappa) ∧
      ∀ U : ℝ, x^(2*zeta n eta) ≤ U → U ≤ x^(1/3+zeta n eta/2) →
      let A := innerQuery x U (zeta n eta)
      ∀ {m r : ℕ}, m₀ ≤ m → r ≤ R → ∀ {M : Set (ℝ × ℝ)} (k : Key n m r),
      WholeCell eta (nu*eps^2) M k.1 k.2.1 k.2.2 →
      let g := labelGroups n N m r eta A k
      nu*eps^2 ≤ cellZeta n eta k.1 ∧
      NumericGates N x U (labelEndpoint N m g.1) (labelEndpoint N m g.2.1)
        ((N : ℝ)^(nu*eps)*labelEndpoint N m g.2.2) (sigma n eta) := by
  let z := zeta n eta
  have hz := (analytic_choice_bounds n eta heta).1
  have hzu := (analytic_choice_bounds n eta heta).2.1
  have hkz : kappa ≤ z/400000 := by dsimp [sigma,z] at *; linarith
  have hkMax : kappa ≤ (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax n eta : ℝ) := by
    dsimp [z,zeta] at hkz
    linarith
  have hfrac : kappa/(4*(1+kappa)) ≤ kappa/4 :=
    div_le_div_of_nonneg_left hkap.le (by norm_num) (by linarith)
  have hz' : 0 < z := hz
  have htiny : trim < z/1000000 := by linarith only [hreserve.trans_le hfrac,hkz,hz']
  have htprod := mul_pos htrim hz
  have hg₁ : 1-4*z < (1-trim)*(1-3*z) := by nlinarith
  have hg₂ : 2-4*z < (1-trim)*(2-3*z) := by nlinarith
  obtain ⟨_,N₁,hN₁,hScale⟩ := exists_manuscript_restrictedResidueScale_threshold hc hC hkap hreserve
  have hPay₁ := eventually_power_in_chart hc (by linarith : 0 ≤ 1-3*z) hg₁
  have hPay₂ := eventually_power_in_chart hc (by linarith : 0 ≤ 2-3*z) hg₂
  have hAend := eventually_const_mul_rpow_le_rpow (C^(1/3-z/2))
    (by linarith : 1/3-z/2 < (1/3 : ℝ))
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp (hPay₁.and (hPay₂.and hAend))
  obtain ⟨m₀,hMesh⟩ := eventually_atTop.mp (all_owner_mesh_costs n R eta heta)
  refine ⟨max N₁ N₂,m₀,hN₁.trans (le_max_left _ _),?_⟩
  intro N hN x hxLo hxHi
  have hN2 : 2 ≤ N := (hN₁.trans (le_max_left _ _)).trans hN
  have hNN : 1 < N := by omega
  have hn : (1 : ℝ) < N := by exact_mod_cast hNN
  have hNp : (0 : ℝ) < N := zero_lt_one.trans hn
  have hPays := hN₂ N ((le_max_right _ _).trans hN)
  obtain ⟨hx,hlo,hhi⟩ := hScale N ((le_max_left _ _).trans hN) x hxLo hxHi
  refine ⟨hx,hlo,hhi,?_⟩
  intro U hUlo hUhi A m r hm hr M k hcell g
  have hUp : 0 < U := (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _).trans_le hUlo
  obtain ⟨hA,hAx⟩ := inner_query_range hx hz hUlo hUhi
  have hAupper : A ≤ (N : ℝ)^(1/3 : ℝ) := by
    calc
      _ ≤ x^(1/3-z/2) := hAx
      _ ≤ (C*(N : ℝ))^(1/3-z/2) := Real.rpow_le_rpow (zero_lt_one.trans hx).le hxHi (by linarith)
      _ = C^(1/3-z/2)*(N : ℝ)^(1/3-z/2) := Real.mul_rpow hC.le hNp.le
      _ ≤ _ := hPays.2.2
  let p := ownerPolicy k
  let B := ownerBox k
  let d : ℝ := delta p B eta
  have hs := (U1011OriginalSixteenCommonSmallParameters.mem_selectedCells k.1).mpr hcell.tag
  have hkCell : (U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax n eta : ℝ) ≤ d/64 := by
    change _ ≤ ((U1011OriginalSixteenNearCapCommonSmallParameters.cellDelta n eta k.1 : ℚ) : ℝ)/64
    exact_mod_cast U1011OriginalSixteenNearCapCommonSmallParameters.kappaMax_le_cell eta k.1 hs
  have hEll : (U1011OriginalSixteenNearCapCommonSmallParameters.ellMax n eta : ℝ) ≤ d/2 := by
    change _ ≤ ((U1011OriginalSixteenNearCapCommonSmallParameters.cellDelta n eta k.1 : ℚ) : ℝ)/2
    exact_mod_cast U1011OriginalSixteenNearCapCommonSmallParameters.ellMax_le_cell eta k.1 hs
  have he₃ := (lt_div_iff₀ (by positivity : 0 < 4*nu)).mp
    (he.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨all16_cell_cutoff_of_budget k hcell hnu heps he,?_⟩
  have hBeta : nu*eps ≤ d/4 := by
    have hd : 0 < d := by dsimp [z,zeta] at hz; linarith
    linarith only [he₃,hEll,hd]
  have hδ : 1024*z ≤ d := by dsimp [z,zeta]; linarith only [hkCell]
  obtain ⟨hpad,hwidth⟩ := hMesh m hm k.1 hcell.tag
  let a := labelEndpoint N m g.1
  let b := labelEndpoint N m g.2.1
  let D := (N : ℝ)^(nu*eps)*labelEndpoint N m g.2.2
  have hMon :
      a ≤ A ∧ A^2*b*D^2 ≤ (N : ℝ)^(1-3*d) ∧
      (N : ℝ)^(7*(1+3*kappa)/32)*A*a*b^5*D^2 ≤ (N : ℝ)^(2-3*d) ∧
      (A*D/b)^(7/16 : ℝ)*A*a*b^5*D^2 ≤ (N : ℝ)^(2-4*d) := by
    by_cases hp : p = wPolicy
    · have hg := actual_computed_W_beta_monomials hNN heta (epsilon := nu*eps) k hcell hp
        (hp ▸ hpad) (hp ▸ hwidth r hr) A hA hAupper hkap.le (hp ▸ hkMax.trans hkCell)
        (hp ▸ hBeta)
      simpa only [a,b,D,g,d,p,hp,B,ownerBox] using hg
    · have hp' : p.val < 15 := by
        by_contra! h
        apply hp
        apply Fin.ext
        have hlt := p.isLt
        exact (show p.val = 15 by omega)
      exact actual_computed_selected_beta_monomials hNN heta (epsilon := nu*eps) k hcell hp'
        hpad (hwidth r hr) A hA hAupper (hkMax.trans hkCell) hBeta
  have hEnd (word : List (Fin (m+1))) : 0 < labelEndpoint N m word := by
    apply List.prod_pos
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact Real.rpow_pos_of_pos hNp _
  have ha : 0 < a := hEnd _
  have hb : 0 < b := hEnd _
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hNp _) (hEnd _)
  have hmono₁ := (hMon.2.1.trans (Real.rpow_le_rpow_of_exponent_le hn.le
    (show 1-3*d ≤ 1-4*z by linarith only [hδ,hz]))).trans (hPays.1 x hxLo)
  have hmono₂ := (hMon.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hn.le
    (show 2-3*d ≤ 2-4*z by linarith only [hδ,hz]))).trans (hPays.2.1 x hxLo)
  have hmono₃ := (hMon.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hn.le
    (show 2-4*d ≤ 2-4*z by linarith only [hδ,hz]))).trans (hPays.2.1 x hxLo)
  have hspec := Real.rpow_le_rpow_of_exponent_le hn.le
    (show (7/32 : ℝ) ≤ 7*(1+3*kappa)/32 by linarith only [hkap])
  have hpaySpec : (N : ℝ)^(7/32 : ℝ)*A*a*b^5*D^2 ≤
      (N : ℝ)^(7*(1+3*kappa)/32)*A*a*b^5*D^2 := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hspec
      (by positivity : 0 ≤ A*a*b^5*D^2)
  exact numeric_of_local_reserves hNp hx hz hUp rfl ha hb hD hMon.1
    hmono₁ (hpaySpec.trans hmono₂) hmono₃

end
end ImbalancedChen.P5Z.All16ComputedWholeWordAssignment
