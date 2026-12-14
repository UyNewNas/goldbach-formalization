import ImbalancedChen.P5OriginalJointPresievedWallUnion

/-! F086 V4: actual adopted-mask remainder belongs to the literal
six-way wall union, without geometric premises on the caller.
SOURCE ONLY / UNCOMPILED / ZERO FORMAL CREDIT.
The arithmetic boundary AP payment is still open. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Set
open scoped BigOperators
open ImbalancedChen.Certificates.PairedV2
open U11Integral U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open U1011OriginalSixteenArithmeticEligibility
open OriginalCommonBetaActualParameters OriginalJointCommonBetaModel
open OriginalPresievedRoughRank OriginalPresievedRoughPrimeSlots
open JointPresievedSlotAffineRealization
open All16PhysicalOwnerDiscrepancy All16ActualInnerWallReconstruction
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly
open PresievedRoughGateMeshReserve PresievedRoughSlotAffineGates

/-- Original selected arithmetic points satisfy the literal prefix
geometry, including the unmasked low fourth-prime band. -/
theorem actual_joint_prefixGeometry {N : ℕ} {t : Four}
    (hN : 1 < N)
    (ht : t ∈ jointSelector N
      (U1011OriginalPairedRowPrimeTests.nativeMask FullMask.P1E0E1.pairRegion N)) :
    prefixGeometry FullMask.P1E0E1.pairRegion (coordinates N t) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hA,hH,hD,hmask⟩ := joint_band_and_mask ht
  have h3 : (417/5000 : ℝ) ≤ coordinates N t 3 := by
    apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [slot_rpow hN ht 3]
    exact hA
  have h1 : coordinates N t 1 < (19/125 : ℝ) := by
    apply (Real.rpow_lt_rpow_left_iff hn).mp
    rw [slot_rpow hN ht 1]
    exact hH
  have h0 : coordinates N t 0 < (59/250 : ℝ) := by
    apply (Real.rpow_lt_rpow_left_iff hn).mp
    rw [slot_rpow hN ht 0]
    exact hD
  refine ⟨h3,h1,h0,coordinates_strictAnti hN ht,?_⟩
  rcases hmask with hlow | hdel
  · left
    apply (Real.rpow_lt_rpow_left_iff hn).mp
    rw [slot_rpow hN ht 0]
    exact hlow
  · right
    have hd := U1011OriginalPairedRowPrimeTests.nativeMask_log_dictionary
      FullMask.P1E0E1.pairRegion N (slots t)
    exact fun hm => hdel (hd.mpr hm)

/-- This conclusion concerns every actual nonzero complementary pair at
the fixed rank, and its actual canonical residual word. Neither the
affine gates nor the cutoff inequalities are additional premises. -/
theorem active_adopted_remainder_on_wall
    {n N m : ℕ} {eta : ℚ} {nu epsilon : ℝ} {z : PairMark}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hz : z ∈ remainderPairs (rankBound nu epsilon) n N m eta
      (nu * epsilon ^ 2) FullMask.P1E0E1.pairRegion)
    (hnz : pairWeight n N eta ((N : ℝ) ^ (nu * epsilon ^ 2))
      ((N : ℝ) ^ (nu * epsilon)) z ≠ 0) :
    ∃ r : ℕ, r ≤ rankBound nu epsilon ∧
      ∃ u : Fin r → ℕ,
        List.ofFn u = rowSlots n N eta ((N : ℝ) ^ (nu * epsilon ^ 2)) z.1 z.2.2 ∧
        let c := U1011OriginalFifteenNativeGridCells.owner n (coordinates N z.1)
        let v := coordinates N z.1
        let x := actualPrimeTupleLog N u
        prefixWall m v ∨ ownerWall n m c v ∨
        wallReserve r 0 1 (cellEll n eta c) m x ∨
        (∃ i, |x i - nu * epsilon ^ 2| ≤ wallWidth m) ∨
        (∃ i, |x i - cellZeta n eta c| ≤ wallWidth m) ∨
        (∃ i, |v i - cellZeta n eta c| ≤ wallWidth m) := by
  let w := (N : ℝ) ^ (nu * epsilon ^ 2)
  obtain ⟨r,hr,k,u,howner,hlen,hprod,hp,hu,hes,hcut,htag,hreject,hslots⟩ :=
    active_remainder_actual_rejected_key hN heta hnu he heBudget hz hnz
  have hpair := (Finset.mem_filter.mp hz).1
  obtain ⟨ht,hed⟩ := Finset.mem_sigma.mp hpair
  obtain ⟨heS,hd⟩ := Finset.mem_product.mp hed
  have hjoint := (Finset.mem_filter.mp ht).1
  have hlegal := U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hv : coordinates N z.1 ∈ cell 0 1 m k.2.1 := vectors_log_cell hN hp
  have hvOwner : coordinates N z.1 ∈ U1011OriginalFifteenNativeGridCells.cell n k.1 := by
    rw [howner]
    exact U1011OriginalFifteenNativeGridCells.owner_mem n
      (U1011OriginalFifteenJointNativeRows.joint_coordinates_cube hN hjoint)
  have hZ : U1011OriginalSixteenJointNearCapCompiler.Z n N eta z.1 = cellZ n N eta k.1 := by
    rw [howner]
    rfl
  have hD : U1011OriginalSixteenJointNearCapCompiler.D n N eta z.1 =
      (N : ℝ) ^ cellEll n eta k.1 := by
    rw [howner]
    rfl
  have huLog := vectors_log_cell hN hu
  have hprime (i : Fin r) := mem_chenAdditivePrimeCarrier.mp (vectors_prime_carrier hu i)
  have hpos (i : Fin r) : 0 < u i := (hprime i).2.1.pos
  have hanti : StrictAnti u := by
    apply List.pairwise_ofFn.mp
    rw [hslots]
    exact canonicalSlots_descending _ _ _ _ _
  have hgate : ordinaryRosserPrefixAdmissible false ((N : ℝ) ^ cellEll n eta k.1)
      (List.ofFn u).reverse := by
    rw [← hD, hslots]
    exact canonicalSlots_original_upper_gates hlegal.2.1 hd
  have hregion : actualPrimeTupleLog N u ∈ roughRegion r (cellEll n eta k.1) :=
    (roughRegion_dictionary _ _).mpr ⟨
      (original_upper_prefix_iff_log hN _ u hpos hanti).mp hgate,
      (actualPrimeTupleLog_strictAnti_iff hN u hpos).mpr hanti⟩
  have hslot (i : Fin r) :
      Nat.Prime (u i) ∧ ¬ u i ∣ N ∧ w ≤ (u i : ℝ) ∧
        (u i : ℝ) < U1011OriginalSixteenJointNearCapCompiler.Z n N eta z.1 := by
    have hm : u i ∈ rowSlots n N eta w z.1 z.2.2 := by
      rw [← hslots]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    exact canonicalSlots_prime_data hm
  have hlo (i : Fin r) : nu * epsilon ^ 2 ≤ actualPrimeTupleLog N u i := by
    apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [actualPrimeTupleLog_rpow hN u hpos i]
    exact (hslot i).2.2.1
  have hhi (i : Fin r) : actualPrimeTupleLog N u i < cellZeta n eta k.1 := by
    apply (Real.rpow_lt_rpow_left_iff hn).mp
    rw [actualPrimeTupleLog_rpow hN u hpos i]
    change (u i : ℝ) < cellZ n N eta k.1
    rw [← hZ]
    exact (hslot i).2.2.2
  have hmarked (i : Fin 4) : cellZeta n eta k.1 ≤ coordinates N z.1 i := by
    apply (Real.rpow_le_rpow_left_iff hn).mp
    rw [slot_rpow hN hjoint i]
    change cellZ n N eta k.1 ≤ (slots z.1 i : ℝ)
    rw [← hZ]
    have hleast := (slots_strictAnti hjoint).antitone (show i ≤ (3 : Fin 4) by omega)
    have hleastR : (slots z.1 3 : ℝ) ≤ (slots z.1 i : ℝ) := by exact_mod_cast hleast
    exact hlegal.2.2.1.trans hleastR
  have hwalls := rejected_wholeCell_wall_union htag hv huLog
    (actual_joint_prefixGeometry hN hjoint) hvOwner hregion hlo hhi hmarked hreject
  refine ⟨r,hr,u,hslots,?_⟩
  dsimp only
  rw [← howner]
  exact hwalls

#print axioms actual_joint_prefixGeometry
#print axioms active_adopted_remainder_on_wall

end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
