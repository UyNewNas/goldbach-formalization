import ImbalancedChen.P5OriginalJointPresievedRemainderRank

/-! F086 V4: actual nonzero remainder has a rejected fine cell at its
real coarse owner. All prime vectors, physical cap, tag and rank are
derived from the original pair. No arithmetic wall payment is asserted.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Set
open scoped BigOperators
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open OriginalCommonBetaActualParameters OriginalJointCommonBetaModel
open OriginalPresievedRoughRank OriginalPresievedRoughPrimeSlots
open JointPresievedSlotAffineRealization
open All16PhysicalOwnerDiscrepancy All16ActualInnerWallReconstruction
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly All16FineMeshGateScalar
open PresievedRoughGateMeshReserve

/-- The actual common alphabet contains every prime vector at its
unique half-open mesh cell, with no extra independent prime variable. -/
theorem commonVectors_of_actual_log_cell {N m r : ℕ} (hN : 1 < N)
    {p : Fin r → ℕ} {j : Grid r m}
    (hp : ∀ i, Nat.Prime (p i) ∧ ¬ p i ∣ N)
    (hc : actualPrimeTupleLog N p ∈ logPrimeMeshCell 0 1 m j) :
    p ∈ commonVectors N m r j := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ i, 0 < p i := fun i => (hp i).1.pos
  have hb := logPrimeMeshCell_subset_box (by norm_num : (0 : ℝ) < 1) m j hc
  apply (vectors_list_iff j p).mpr
  apply (mesh_box_dictionary hN 1 N j p).mpr
  refine ⟨?_, hc⟩
  intro i
  apply (mem_roughPrimeFinset_iff_of_cutoff_le_cap (le_refl (N : ℝ))).mpr
  have hi := mem_logPrimeBox.mp hb i
  have hpow := actualPrimeTupleLog_rpow hN p hpos i
  refine ⟨(hp i).1, (hp i).2, ?_, ?_⟩
  · rw [← hpow]
    exact Real.one_le_rpow hn.le hi.1
  · calc
      (p i : ℝ) = (N : ℝ) ^ actualPrimeTupleLog N p i := hpow.symm
      _ < (N : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn hi.2
      _ = (N : ℝ) := Real.rpow_one _

/-- At the rankBound bank, every genuine nonzero remainder pair has
its literal marked and residual mesh witnesses. Their key has the true
coarse owner, nonfallback tag and common cutoff. Hence the rejection is
a failure of geometric WholeCell certification, not missing rank, cap,
small-factor, or prime-alphabet membership. -/
theorem active_remainder_actual_rejected_key
    {n N m : ℕ} {eta : ℚ} {nu epsilon : ℝ} {M : Set (ℝ × ℝ)}
    {z : PairMark}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hz : z ∈ remainderPairs (rankBound nu epsilon) n N m eta
      (nu * epsilon ^ 2) M)
    (hnz : pairWeight n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      ((N : ℝ) ^ (nu * epsilon)) z ≠ 0) :
    ∃ r : ℕ, r ≤ rankBound nu epsilon ∧
      ∃ k : Key n m r, ∃ u : Fin r → ℕ,
        k.1 = U1011OriginalFifteenNativeGridCells.owner n (coordinates N z.1) ∧
        r = z.2.2.primeFactors.card ∧
        (List.ofFn u).prod = z.2.2 ∧
        slots z.1 ∈ commonVectors N m 4 k.2.1 ∧
        u ∈ commonVectors N m r k.2.2 ∧
        z.2.1 ∈ actualSmallRosserSupport N (cellCap n N eta k.1)
          ((N : ℝ) ^ (nu * epsilon ^ 2)) ∧
        nu * epsilon ^ 2 ≤ cellZeta n eta k.1 ∧
        U1011OriginalSixteenStaticCellWinner.chosenTag
          (U1011OriginalFifteenNativeGridCells.gridBox n k.1) ≠ 0 ∧
        (¬ WholeCell eta (nu * epsilon ^ 2) M k.1 k.2.1 k.2.2) ∧
        List.ofFn u = rowSlots n N eta ((N : ℝ) ^ (nu * epsilon ^ 2)) z.1 z.2.2 := by
  let w : ℝ := (N : ℝ) ^ (nu * epsilon ^ 2)
  let E := U1011OriginalPairedRowPrimeTests.nativeMask M N
  have hpair : z ∈ pairMarks n N eta w E := (Finset.mem_filter.mp hz).1
  have hrank := active_pair_rank_le hN heta hnu he heBudget hpair hnz
  obtain ⟨ht, hed⟩ := Finset.mem_sigma.mp hpair
  obtain ⟨hes, hd⟩ := Finset.mem_product.mp hed
  have hjoint := (Finset.mem_filter.mp ht).1
  have htag := (Finset.mem_filter.mp ht).2
  let c := U1011OriginalFifteenNativeGridCells.owner n (coordinates N z.1)
  have hZ : U1011OriginalSixteenJointNearCapCompiler.Z n N eta z.1 =
      cellZ n N eta c := rfl
  have hpar := parameters_on_joint_row hN heta hnu he heBudget ht
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hw : (N : ℝ) ^ (nu * epsilon ^ 2) ≤ (N : ℝ) ^ cellZeta n eta c := by
    change (N : ℝ) ^ (nu * epsilon ^ 2) ≤ cellZ n N eta c
    rw [← hZ]
    exact hpar.1
  have hcut := (Real.rpow_le_rpow_left_iff hn).mp hw
  have hZN : U1011OriginalSixteenJointNearCapCompiler.Z n N eta z.1 ≤ (N : ℝ) :=
    hpar.2.1.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num : (59/250 : ℝ) ≤ 1))
  have hpbox : coordinates N z.1 ∈ logPrimeBox (fun _ : Fin 4 => 0) (fun _ => 1) := by
    have hc := U1011OriginalFifteenJointNativeRows.joint_coordinates_cube hN hjoint
    apply mem_logPrimeBox.mpr
    intro i
    have hi := mem_logPrimeBox.mp hc i
    exact ⟨(by norm_num [U1011OriginalFifteenNativeGridCells.lower] :
      (0 : ℝ) ≤ U1011OriginalFifteenNativeGridCells.lower).trans hi.1,
      hi.2.trans_le (by norm_num [U1011OriginalFifteenNativeGridCells.upper])⟩
  obtain ⟨a, ha⟩ := exists_logPrimeMeshCell 0 1 m hpbox
  have hp : slots z.1 ∈ commonVectors N m 4 a := by
    apply commonVectors_of_actual_log_cell hN _ ha
    intro i
    have h := mem_chenAdditivePrimeCarrier.mp (slots_carrier hjoint i)
    exact ⟨h.2.1, h.2.1.coprime_iff_not_dvd.mp h.2.2⟩
  let ps := rowSlots n N eta w z.1 z.2.2
  let r := ps.length
  let u := slotVector ps
  have hlen : r = z.2.2.primeFactors.card := canonicalSlots_length hd
  have hprod : (List.ofFn u).prod = z.2.2 := by
    rw [show List.ofFn u = ps from ofFn_slotVector ps]
    exact canonicalSlots_prod hd
  have hubox : actualPrimeTupleLog N u ∈ logPrimeBox (fun _ : Fin r => 0) (fun _ => 1) :=
    retained_canonical_unit_log_box hN hZN hd
  obtain ⟨j, hj⟩ := exists_logPrimeMeshCell 0 1 m hubox
  have hu : u ∈ commonVectors N m r j := by
    apply commonVectors_of_actual_log_cell hN _ hj
    intro i
    have h := canonicalSlots_prime_data (List.getElem_mem i.isLt :
      ps[i.val] ∈ ps)
    exact ⟨h.1,h.2.1⟩
  let k : Key n m r := (c,a,j)
  have hes' : z.2.1 ∈ actualSmallRosserSupport N (cellCap n N eta c) w := by
    change z.2.1 ∈ actualSmallRosserSupport N
      (Nat.ceil (U1011OriginalSixteenJointNearCapCompiler.Z n N eta z.1)) w at hes
    simpa only [hZ,cellCap] using hes
  have hreject := active_remainder_rejects_wholeCell (k := k) hN heta hnu he heBudget
    (le_refl (rankBound nu epsilon)) hz hnz hlen.symm hcut hes' hp hu hprod
  refine ⟨r, by omega, k, u, rfl, hlen, hprod, hp, hu, hes', hcut, ?_, hreject, ?_⟩
  · exact htag
  · exact ofFn_slotVector ps

/-- These are the six remaining certificate failures. The actual tag
has already been supplied by the original selected source. This list
does not identify any failure with a negligible arithmetic wall sum. -/
theorem wholeCell_rejection_cases {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (htag : U1011OriginalSixteenStaticCellWinner.chosenTag
      (U1011OriginalFifteenNativeGridCells.gridBox n k.1) ≠ 0)
    (hreject : ¬ WholeCell eta rho M k.1 k.2.1 k.2.2) :
    (¬ ∀ v ∈ cell 0 1 m k.2.1, prefixGeometry M v) ∨
    (¬ cell 0 1 m k.2.1 ⊆ U1011OriginalFifteenNativeGridCells.cell n k.1) ∨
    k.2.2 ∉ innerCells r 0 1 (cellEll n eta k.1) m ∨
    (¬ ∀ i, rho ≤ logPrimeMeshLo 0 1 m k.2.2 i) ∨
    (¬ ∀ i, logPrimeMeshHi 0 1 m k.2.2 i ≤ cellZeta n eta k.1) ∨
    (¬ ∀ i, cellZeta n eta k.1 ≤ logPrimeMeshLo 0 1 m k.2.1 i) := by
  by_contra h
  push_neg at h
  exact hreject ⟨htag,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

#print axioms commonVectors_of_actual_log_cell
#print axioms active_remainder_actual_rejected_key
#print axioms wholeCell_rejection_cases

end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
