import ImbalancedChen.P3BActualRetainedMovingFineEndpoints
import ImbalancedChen.P3BActualRetainedMovingEndpointOrder
import ImbalancedChen.P3BRetainedMovingEndpointGroups

/-! SOURCE_ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED.

Same-witness W endpoint groups for the actual retained moving coefficient.

Target: the retained Gamma7/Gamma8 W16 long-AP supplier of
F043/F086, on the unchanged actual coefficient and original common mesh.
Consumer path: actual_retained_moving_fine_endpoint_gates ->
actual_retained_moving_W_mesh_inputs -> retained_moving_W_beta_groups ->
the still-open fixed-group tensor estimate for seedRetainedMovingPresievedLong.

Choose e,d exactly once, from the accepted fine-endpoint theorem. Recover
the tail prime/cutoff facts for that same d from its returned
fixedRoughSupport membership and the literal retained moving pair. There
is no second existential decomposition and no uniqueness assumption.

No changes to the source coefficient, physical Q, beta divisor, tail
occurrences, policy, endpoint group program or frozen numerical gates.
This is a geometric supplier, not an AP-error or wall-payment estimate.
-/

namespace ImbalancedChen.P5Z.U1011OriginalSameQSeed

noncomputable section

open Classical Finset U11Integral Wu2008DoubleSieve
open scoped BigOperators
open U1011OriginalFifteenNativeGridCells U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenPolicyBank U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenStaticCellWinner (chosenTag)
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy boxPolicy_certificate)
open U1011OriginalSixteenNearCapBoxProfiles
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples rowZ)
open OriginalOrdinaryCommonBetaModel OriginalOrdinaryResidualArithmeticFactor
open P5U1011JointOverlap
open P2EnhancedTwentyOneSameQWeighted (cutoff)
open OriginalNearCapRealEndpointGeometry
open SelectedRealWholeAtomGroups
open All16ComputedWholeWordAssignment
open private movingChildCutoff from ImbalancedChen.P5ZU1011OriginalSameQSeedMovingPairs

set_option maxHeartbeats 1200000 in
/-- The actual nonzero retained moving coefficient supplies the original
W endpoint groups on every sufficiently fine common mesh containing the
same marked tuple and literal tail. The small divisor remains separate,
and the entire beta endpoint is attached to the original third group. -/
theorem actual_retained_moving_W_fixed_mesh_groups {n N k : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {eta : ℚ} (heta : 0 < eta) (j : Grid n)
    (hordinary : chosenTag (gridBox n j) ≠ 0) {t : Four}
    (ht : t ∈ (ordinaryTuples n N E).filter (fun u => coordinates N u ∈ cell n j))
    (i : Fin 2) (q : ℕ × ℕ) (beta : ℝ) :
    let B := gridBox n j
    let p := boxPolicy B
    let θ := (nu p B eta : ℝ)
    let δ := (delta p B eta : ℝ)
    let level := θ - 20 * δ
    let Q := (N : ℝ) ^ level
    let b := fullPrefix t
    let m := b * q.1 * q.2
    let z := movingChildCutoff Q b q
    let R := Q / (m : ℝ)
    let w := (N : ℝ) ^ (beta ^ 2)
    let Bsmall := (N : ℝ) ^ beta
    p = wPolicy →
    level - (∑ s : Fin 4, (B.lo s : ℝ)) ≤
      (11 / 5 : ℝ) * (cutoffExponent p B eta : ℝ) →
    q ∈ seedRetainedPairComplement true N Q b i →
    actualSmallRoughRho (ordinaryRetainOdd R) N N w z Bsmall k ≠ 0 →
    ∃ e ∈ actualSmallRosserSupport N N w,
      ∃ d ∈ fixedRoughSupport (ordinaryRetainOdd R) N N w z,
        k = e * d ∧ (e : ℝ) < Bsmall ∧
        actualSmallRoughRho (ordinaryRetainOdd R) N N w z Bsmall k =
          roughWeight N N w z R d * commonSmallWeight N N w z R Bsmall d e ∧
        let tail := [q.2, q.1] ++ d.primeFactorsList.reverse
        ∀ (mesh : ℕ) (a : Fin 4 → Fin (mesh + 1))
          (c : Fin tail.length → Fin (mesh + 1)),
          coordinates N t ∈ logPrimeMeshCell 0 1 mesh a →
          actualPrimeTupleLog N (fun r : Fin tail.length => tail[r.val]'r.isLt) ∈
            logPrimeMeshCell 0 1 mesh c →
          logPrimeMeshStep 0 1 mesh ≤ endpointPadding wPolicy B eta →
          ((tail.length : ℝ) + 6) * logPrimeMeshStep 0 1 mesh ≤ δ →
          ∀ (κ A : ℝ), 0 ≤ κ → κ ≤ δ / 64 → beta ≤ δ / 4 →
            1 ≤ A → A ≤ (N : ℝ) ^ (1 / 3 : ℝ) →
            let u := logPrimeMeshHi 0 1 mesh a
            let v := logPrimeMeshHi 0 1 mesh c
            let g := OriginalWWholeRealAssignment.groups N u v B eta A
            let weight := SelectedRealWholeAtomGroups.weight N u v
            let aa := (g.1.map weight).prod
            let bb := (g.2.1.map weight).prod
            let CC := (N : ℝ) ^ beta * (g.2.2.map weight).prod
            (g.1 ++ g.2.1 ++ g.2.2).Perm
              (SelectedRealEndpointSupport.wholeLabels tail.length) ∧ aa ≤ A ∧
              A ^ 2 * bb * CC ^ 2 ≤ (N : ℝ) ^ (1 - 3 * δ) ∧
              (N : ℝ) ^ (7 * (1 + 3 * κ) / 32) * A * aa * bb ^ 5 * CC ^ 2 ≤
                (N : ℝ) ^ (2 - 3 * δ) ∧
              (A * CC / bb) ^ (7 / 16 : ℝ) * A * aa * bb ^ 5 * CC ^ 2 ≤
                (N : ℝ) ^ (2 - 4 * δ) := by
  intro B p θ δ level Q b m z R w Bsmall hW hshort hq hk
  obtain ⟨e, he, d, hd, hkd, heB, hcoef, hgates⟩ :=
    actual_retained_moving_fine_endpoint_gates hN heta j hordinary ht i q beta hshort hq hk
  -- This is the sole small/rough decomposition chosen in the proof.
  refine ⟨e, he, d, hd, hkd, heB, hcoef, ?_⟩
  intro tail mesh a c ha hc hmesh hwidth κ A hκ0 hκ hbeta hA hAupper u v
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hprofile := (cell_level_bounds heta j hordinary).1
  have hrow := cell_row_bounds hN E heta j ht hprofile hshort
  have hU : 1 < Q / (b : ℝ) :=
    (Real.one_lt_rpow hn (by norm_num)).trans_le hrow.1
  have hqsource : q ∈ seedMovingPairPrimes N Q b i := (mem_sdiff.mp hq).1
  have hpair := seedMovingPairPrimes_subset hU.le i hqsource
  have hq1 := mem_primeWindow.mp (mem_product.mp (mem_filter.mp hqsource).1).1
  have hq2 := mem_primeWindow.mp (mem_product.mp (mem_filter.mp hpair).1).2
  have hq2Z : (q.2 : ℝ) < rowZ p B eta N := by
    calc
      _ < cutoff Q b (29 / 10) := hq2.2.2.2
      _ ≤ cutoff Q b (11 / 5) :=
        Real.rpow_le_rpow_of_exponent_le hU.le (by norm_num)
      _ ≤ _ := hrow.2.2
  have hq1Z : (q.1 : ℝ) < rowZ p B eta N :=
    lt_trans (by exact_mod_cast (mem_filter.mp hqsource).2) hq2Z
  -- Reconstruct only the cutoff facts for the exact d returned above.
  have htailPrime (r : ℕ) (hr : r ∈ tail) :
      Nat.Prime r ∧ (r : ℝ) < rowZ p B eta N := by
    rcases List.mem_append.mp hr with hmark | hrough
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmark
      rcases hmark with rfl | rfl
      · exact ⟨hq2.1, hq2Z⟩
      · exact ⟨hq1.1, hq1Z⟩
    · have hmem : r ∈ d.primeFactors := by
        have hh : r ∈ d.primeFactorsList := List.mem_reverse.mp hrough
        simpa only [← Nat.toFinset_factors, List.mem_toFinset] using hh
      have hdata := (mem_roughPrimeUniverse.mp (fixedRoughSupport_primeFactors_mem
        (ordinaryRetainOdd R) N N w z hd hmem)).2
      exact ⟨hdata.1, hdata.2.2.2.trans_le
        ((show z ≤ (q.1 : ℝ) from min_le_left _ _).trans hq1Z.le)⟩
  have hsource : t ∈ jointSelector N E :=
    (mem_filter.mp (mem_filter.mp ht).1).1
  have hvalid : B.Valid := gridBox_valid n j
  have hpositive : 0 < B.lo 3 := gridBox_lower_positive n j 3
  have htestP : wholeBoxEligibleTest p B = true :=
    (boxPolicy_certificate B hordinary).2
  have htest : wholeBoxEligibleTest wPolicy B = true := by
    rw [← hW]
    exact htestP
  have hbox : coordinates N t ∈ B.region :=
    cell_subset_closed_box n j (mem_filter.mp ht).2
  have htailW : ∀ r ∈ tail, Nat.Prime r ∧
      (r : ℝ) < (N : ℝ) ^ (cutoffExponent wPolicy B eta : ℝ) := by
    simpa only [rowZ, hW] using htailPrime
  obtain ⟨hlo, hhi, hu2, hu10, hu32, hvlate⟩ :=
    actual_retained_moving_W_mesh_inputs hN hsource B eta heta hvalid hpositive htest
      hbox tail htailW a c ha hc (endpointPadding wPolicy B eta) hmesh
  have hstep : 0 ≤ logPrimeMeshStep 0 1 mesh :=
    (logPrimeMeshStep_pos (by norm_num : (0 : ℝ) < 1) mesh).le
  have hfront := mem_logPrimeMeshCell.mp ha
  have hrough := mem_logPrimeMeshCell.mp hc
  have hu : ∀ r, coordinates N t r ≤ u r ∧
      u r ≤ coordinates N t r + logPrimeMeshStep 0 1 mesh := by
    intro r
    refine ⟨(hfront r).2.le, ?_⟩
    change logPrimeMeshHi 0 1 mesh a r ≤ _
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_right (hfront r).1 _
  have hv : ∀ r : Fin tail.length,
      Real.log ((tail[r.val]'r.isLt : ℕ) : ℝ) / Real.log (N : ℝ) ≤ v r ∧
      v r ≤ Real.log ((tail[r.val]'r.isLt : ℕ) : ℝ) / Real.log (N : ℝ) +
        logPrimeMeshStep 0 1 mesh := by
    intro r
    refine ⟨(hrough r).2.le, ?_⟩
    change logPrimeMeshHi 0 1 mesh c r ≤ _
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_right (hrough r).1 _
  obtain ⟨hcap, hfull, _, htailSquare⟩ :=
    hgates (logPrimeMeshStep 0 1 mesh) u v hstep hwidth hu hv
  have hκW : κ ≤ (delta wPolicy B eta : ℝ) / 64 := by
    simpa only [δ, hW] using hκ
  have hbetaW : beta ≤ (delta wPolicy B eta : ℝ) / 4 := by
    simpa only [δ, hW] using hbeta
  have hcapW : (nu wPolicy B eta : ℝ) + 60 * (delta wPolicy B eta : ℝ) ≤
      cap wPolicy u := by
    simpa only [θ, δ, hW] using hcap
  have hfullW : ∀ r : Fin 4,
      fullSquare r u ≤ (nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ) := by
    simpa only [θ, δ, hW] using hfull
  have htailWsq : ∀ r : Fin tail.length,
      (∑ s : Fin 4, u s) + (∑ s : Fin tail.length with s.val < r.val, v s) + 2 * v r ≤
        (nu wPolicy B eta : ℝ) - 2 * (delta wPolicy B eta : ℝ) := by
    simpa only [θ, δ, hW] using htailSquare
  have hgroups := retained_moving_W_beta_groups hN B eta heta hvalid hpositive htest
    u v hlo hhi hu2 hu10 hu32 hvlate hκ0 hκW hbetaW hcapW hfullW htailWsq hA hAupper
  simpa only [δ, hW] using hgroups

end

end ImbalancedChen.P5Z.U1011OriginalSameQSeed
