import ImbalancedChen.P2OriginalLowerWOwnerCandidate
import ImbalancedChen.P2OriginalLowerWRoundedAttachedRegroup
import ImbalancedChen.ActualRoughVectorEndpointBudget

/-!
This is the finite packet of a retained owner with its literal W row at
the native third lookup. Its common lower-start parameters remain in the
original compiled coefficient. The exact fixed rounded label allocation
and the signed sum use the same cell, including all active small factors.
-/

namespace ImbalancedChen.P2OriginalLowerWOwnerPacket

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label cell «universe»)
open P2LowerFiniteCellBetaCompiler (rho)
open P2LowerCanonicalRetainedTrace (canonical_subword_of_universe)
open P5OriginalStartsCommonBetaCount (ordinaryNu rootLevel commonCap commonPresieve commonBetaLevel)
open P2LowerCapPlanIntegerRetention (coordinate physicalWord retainEven planChoice)
open P2PhysicalIncomingPrefixCells (CapChoice)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff compactPlan baselineCap
  historicalGate topCap)
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect (SelectedBranchData SourceForm bufferedCap)
open P2OriginalLowerBoxAuxiliary (auxiliary physical)
open P2OriginalLowerWCover (W_buffered_row_eq_physical W_buffered_row_passes_native_geometry)
open P2OriginalLowerWNativeBinding (nativeThirdCode)
open P2OriginalLowerWOwnerCandidate (nativeThirdPoint retained_owner_W_native_candidate)
open P2OriginalLowerRoundedCellOwnership (retainedLabels retainedCellOwner)
open P2OriginalLowerWRoundedAllocation (roundedWBins actual_rounded_W_allocation)
open P2OriginalLowerWRoundedMonomials (LocalFactorBounds actual_rounded_W_group_monomials)
open P2OriginalLowerWRoundedSmallAttachment (original_rounded_W_small_attached)
open P2OriginalLowerWRoundedCarrierRegroup (carrierGroupCoefficient)
open P2OriginalLowerWRoundedAttachedRegroup (cellActiveSmall attachedThirdCoefficient
  carrier_group_coefficient_one_bound original_rounded_W_third_support_bound
  original_rounded_W_all_smalls_regroup)
open Part3.ActualWThreeCapacityRun (wp Bounded)

/-- The genuine lower retained owner supplies the original W proof packet
at its exact native table row. The two possible W completions, fixed
endpoint bounds, and signed convolution all come from the same rounded
cell and the actual common beta attachment. -/
theorem original_W_owner_physical_packet (S : CompactStart) {mesh N : ℕ}
    (table : BranchTable mesh) (seedBuffer : ℝ) (hN : 1 < (N : ℝ))
    (hseed : 2 * (19 / 125 : ℝ) < baselineCap seedBuffer)
    (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (row : SelectedBranchData) (hrow : row.form = SourceForm.wSlot 2)
    (p : Fin 3 → ℕ) (tail : List ℕ)
    (hpcompact : ∀ i, coordinate N (p i) ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (tau : ℝ) (htau : 0 < tau)
    (hwidth : tau * ((actualRoughVectorRankBound (ordinaryNu * epsilon ^ 2) : ℝ) + 1) ≤ (e : ℝ))
    (x : ℝ) (hx : 1 < x) (kappa zeta A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ x ^ (1 / 3 : ℝ))
    (hq : 1 ≤ Real.log (N : ℝ) / Real.log x)
    (hqUpper : Real.log (N : ℝ) / Real.log x ≤ 1 + kappa)
    (hkappa : kappa ≤ (e : ℝ) / 4) (hzeta : 0 ≤ zeta) (hzetaSmall : zeta ≤ (e : ℝ) / 64)
    (htauSmall : (Real.log (N : ℝ) / Real.log x) * tau ≤ (e : ℝ) / 64)
    (hbeta : (Real.log (N : ℝ) / Real.log x) * (ordinaryNu * epsilon) ≤ zeta)
    (word : List ℤ) (H : ℕ → ℝ) :
    let P := compactPlan S table seedBuffer
    let a := (S.epsilon : ℝ)
    let b := (startCutoff S.start : ℝ)
    let seed := baselineCap seedBuffer
    let retain := retainEven P a b seed N
    let cap := commonCap N
    let w := commonPresieve epsilon N
    let z := (N : ℝ) ^ b
    let L := commonBetaLevel epsilon N
    let owner := retainedCellOwner retain N cap w z tau word
    let head := [p 2, p 1, p 0]
    let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
    word ∈ retainedLabels retain N cap w z tau →
      owner.primeFactorsList.reverse = p 0 :: p 1 :: p 2 :: tail →
      auxiliary S code e = physical S code e + e →
      seed < (physical S code e : ℝ) → historicalGate S 3 seed code →
      table.row 3 code = some (bufferedCap S code (2 * e) row, row.argument) →
      (∀ i : ℕ, 1 ≤ i → i ≤ 2 → i ≤ tail.length →
        planChoice P a b (physicalWord N head ++ (tail.map (coordinate N)).take i) = CapChoice.inherit 2) →
      let q := Real.log (N : ℝ) / Real.log x
      let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
      let B := x ^ (2 * theta - 1)
      let C := x ^ (1 - theta - 2 * zeta) / A
      let U := x ^ (actualSelectedSubproductUpper (1 + 3 * kappa) theta - (2 * theta - 1))
      let D := x ^ (q * (auxiliary S code e : ℝ))
      let g := roundedWBins N tau A B C owner
      let key := fun i => (actualPrimeFineLabelIntegerUpper N tau i : ℝ)
      let F := cell N cap w z tau owner
      let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
      let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
      let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
      let S₃ := cellActiveSmall retain N epsilon z tau owner
      let R₃ := (T₃.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
      let U₃ := (S₃.product R₃).image (fun p : ℕ × ℕ => p.1 * p.2)
      let G := carrierGroupCoefficient N cap w z
      owner.primeFactorsList.length ≤ actualRoughVectorRankBound (ordinaryNu * epsilon ^ 2) ∧
      (Bounded key A B C g ∨
        (B < wp key g.middle ∧ wp key g.middle ≤ B * U ∧ wp key g.left ≤ A ∧
          wp key g.right ≤ D / (A * wp key g.middle))) ∧
      LocalFactorBounds (N : ℝ) x zeta A (wp key g.left) (wp key g.middle) (wp key g.right) ∧
      (S₃.Nonempty → LocalFactorBounds (N : ℝ) x (zeta / 2) A
        (wp key g.left) (wp key g.middle) (L * wp key g.right)) ∧
      (∀ n, |G T₁ g.left.length n| ≤ 1) ∧ (∀ n, |G T₂ g.middle.length n| ≤ 1) ∧
      (∀ n, |attachedThirdCoefficient S₃ R₃ T₃ g.right.length n| ≤ 1) ∧
      (∀ n ∈ U₃, (n : ℝ) ≤ L * wp key g.right) ∧
      (∑ s ∈ actualSmallRosserSupport N cap w, ∑ r ∈ F,
        rho retain N cap w z tau L (s * r) * H (s * r)) =
        ∑ a₁ ∈ T₁.image List.prod, ∑ b₁ ∈ T₂.image List.prod, ∑ c₁ ∈ U₃,
          ((1 / (actualPrimeFineWordMultiplicity (word.map Int.toNat) : ℝ)) *
            (g.left.length.factorial : ℝ) * (g.middle.length.factorial : ℝ) *
            (g.right.length.factorial : ℝ)) *
          G T₁ g.left.length a₁ * G T₂ g.middle.length b₁ *
          attachedThirdCoefficient S₃ R₃ T₃ g.right.length c₁ *
          ((ArithmeticFunction.moebius (a₁ * b₁ * c₁) : ℝ) * H (a₁ * b₁ * c₁)) := by
  dsimp only
  intro hw hshape hW hparent hhist hstored hnext
  let P := compactPlan S table seedBuffer
  let a := (S.epsilon : ℝ)
  let b := (startCutoff S.start : ℝ)
  let seed := baselineCap seedBuffer
  let retain := retainEven P a b seed N
  let cap := commonCap N
  let w := commonPresieve epsilon N
  let z := (N : ℝ) ^ b
  let L := commonBetaLevel epsilon N
  let owner := retainedCellOwner retain N cap w z tau word
  let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
  let t := nativeThirdPoint S N p
  let q := Real.log (N : ℝ) / Real.log x
  let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
  let B := x ^ (2 * theta - 1)
  let C := x ^ (1 - theta - 2 * zeta) / A
  let g := roundedWBins N tau A B C owner
  let S₃ := cellActiveSmall retain N epsilon z tau owner
  let split := ordinaryNu * epsilon ^ 2
  let R := actualRoughVectorRankBound split
  change owner.primeFactorsList.reverse = p 0 :: p 1 :: p 2 :: tail at hshape
  have hb : b ≤ (19 / 125 : ℝ) := by
    unfold b
    cases h : S.start <;> norm_num [startCutoff, h]
  have hmargin : 2 * b < seed := by linarith
  obtain ⟨hu, hl, hret, _, ht, hhead, hfinal, hdwell⟩ :=
    retained_owner_W_native_candidate S table seedBuffer w b tau cap hN hmargin e he heSmall
      hmesh row hrow p tail hpcompact word hw hshape hW hparent hhist hstored hnext
  have hlevel : (physical S code e : ℝ) ≤ (5 / 8 : ℝ) := by
    have hg := (W_buffered_row_passes_native_geometry S code e he hmesh hW row hrow seed hparent hhist).2.1
    rw [W_buffered_row_eq_physical S code e he hW row hrow] at hg
    exact hg.trans (by norm_num [topCap])
  have hsplit : 0 < split := by
    exact mul_pos (by norm_num [ordinaryNu]) (sq_pos_of_pos hepsilon)
  have hwPower : w = (N : ℝ) ^ split := by
    unfold w commonPresieve rootLevel split
    rw [Real.rpow_mul (Nat.cast_nonneg N)]
  obtain ⟨hsub, _⟩ := canonical_subword_of_universe N cap w z hu
  have hnonempty : owner.primeFactorsList.reverse ≠ [] := by
    rw [hshape]
    simp
  have hrange (p' : ℕ) (hp' : p' ∈ owner.primeFactorsList.reverse) : (N : ℝ) ^ split ≤ p' := by
    rw [← hwPower]
    exact mem_roughPrimeUniverse_lower (hsub.subset hp')
  have hpositive : ∀ p' ∈ owner.primeFactorsList.reverse, 0 < p' :=
    fun p' hp' => (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp')).pos
  have hlen : owner.primeFactorsList.length ≤ R := by
    simpa only [List.length_reverse] using actualRoughPrimeVector_length_le hN hsplit hlevel
      owner.primeFactorsList.reverse hnonempty hpositive hrange hdwell
  have ht0 : t 0 = coordinate N (p 0) := by simp [t, nativeThirdPoint]
  have ht1 : t 1 = coordinate N (p 1) := by simp [t, nativeThirdPoint]
  have ht2 : t 2 = coordinate N (p 2) := by simp [t, nativeThirdPoint]
  have hone : (1 : ℕ) ∈ actualSmallRosserSupport N cap w :=
    Nat.mem_divisors.mpr ⟨one_dvd _, actualSmallPrimeProduct_ne_zero N cap w⟩
  obtain ⟨hperm, hcases, _⟩ := actual_rounded_W_allocation S code e he heSmall hmesh hW
    retain hN cap w z L x hx kappa zeta hq hqUpper hkappa hzeta hzetaSmall htau htauSmall
    R hwidth (small := 1) hone hu hu rfl hlen hdwell
    p tail hshape t ht ht0 ht1 ht2 A hA hAupper
  obtain ⟨hmono, _, hgroups⟩ := actual_rounded_W_group_monomials S code e he heSmall hmesh hW
    table seedBuffer hN cap w z L x hx kappa zeta hq hqUpper hkappa hzeta hzetaSmall htau htauSmall
    R hwidth (small := 1) hone hu hu rfl hlen p tail hshape ⟨hhead, hfinal, hret⟩ t ht ht0 ht1 ht2 A hA hAupper
  obtain ⟨hthirdOne, heq⟩ := original_rounded_W_all_smalls_regroup retain hN epsilon z tau A B C htau hu hperm H
  have hpacket (h : S₃.Nonempty) : LocalFactorBounds (N : ℝ) x (zeta / 2) A
      (wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)) g.left)
      (wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)) g.middle)
      (L * wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)) g.right) := by
    obtain ⟨s, hs⟩ := h
    obtain ⟨hsupport, hactive⟩ := Finset.mem_filter.mp hs
    exact (original_rounded_W_small_attached retain hN epsilon z tau x zeta A B C hx hA hbeta
      hsupport hu hactive ⟨hmono, hgroups⟩).1
  exact ⟨hlen, hcases, hmono, hpacket,
    carrier_group_coefficient_one_bound N cap w z tau g.left,
    carrier_group_coefficient_one_bound N cap w z tau g.middle, hthirdOne,
    fun _ hn => original_rounded_W_third_support_bound retain N epsilon z tau A B C hu hn,
    by simpa only [hl] using heq⟩

end

end ImbalancedChen.P2OriginalLowerWOwnerPacket
