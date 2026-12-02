import ImbalancedChen.P2OriginalLowerWRoundedSignedTensor
import ImbalancedChen.P2OriginalLowerWOwnerPacket

/-!
Complete-product support of the actual rounded W tensor, before imposing
the global squarefree mask. The first two factors use their original
fine-slot endpoints. The third uses the same cellActiveSmall mask and
the original common beta level. Thus collisions between groups do not
invalidate the complete-modulus bound.

For the genuine retained owner, the two existing W completion branches
bound the product of the three endpoints by the original auxiliary
level. The starts beta parameter then gives the explicit exponent
299/500 < 1. The native stored-row and continuation premises remain
those of original_W_owner_physical_packet; no selector admission or
distribution estimate is asserted here.

Target build and dependency evidence are recorded separately.
-/

namespace ImbalancedChen.P2OriginalLowerWRoundedTensorSupport

noncomputable section

open scoped Classical BigOperators
open P2LowerFiniteCellRounding (label «universe»)
open P5OriginalStartsCommonBetaCount
  (ordinaryNu rootLevel commonCap commonPresieve commonBetaLevel)
open P2LowerCapPlanIntegerRetention (coordinate physicalWord retainEven planChoice)
open P2PhysicalIncomingPrefixCells (CapChoice)
open P2OriginalLowerCompactStartCapConstructor
  (CompactStart startCutoff compactPlan baselineCap historicalGate boxOfCode)
open P2OriginalLowerSelectedCapConstructor (Code BranchTable)
open P2OriginalLowerWholeBoxBranchSelect (SelectedBranchData SourceForm bufferedCap)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerBoxAuxiliary
  (auxiliary physical rescueFloor rescueFloor_le_point box_coordinate_bounds)
open P2OriginalLowerWNativeBinding (nativeThirdCode)
open P2OriginalLowerWOwnerCandidate (nativeThirdPoint nativeThirdPoint_in_box)
open P2OriginalLowerRoundedCellOwnership
  (retainedLabels retainedCellOwner retainedCellOwner_native_trace)
open P2OriginalLowerWRoundedAllocation (roundedWBins)
open P2OriginalLowerWRoundedAttachedRegroup
  (cellActiveSmall original_rounded_W_third_support_bound)
open P2OriginalLowerWOwnerPacket (original_W_owner_physical_packet)
open Part3.ActualWThreeCapacityRun (wp Bounded)
open Part3.ActualCompactInitialSupport (physical_power_eq_local)

private theorem fine_endpoint_nonneg (N : ℕ) (tau : ℝ) (word : List ℕ) :
    0 ≤ wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)) word := by
  induction word with
  | nil => simp [wp]
  | cons l word ih =>
    simpa only [wp, List.map_cons, List.prod_cons] using
      mul_nonneg (Nat.cast_nonneg (actualPrimeFineLabelIntegerUpper N tau l)) ih

private theorem fine_group_product_le_endpoint (N : ℕ) (tau : ℝ) (word : List ℕ)
    {a : ℕ}
    (ha : a ∈ (actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) word).image List.prod) :
    (a : ℝ) ≤ wp (fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)) word := by
  obtain ⟨ps, hps, rfl⟩ := Finset.mem_image.mp ha
  have hbound := actualPrimeSlotBox_prod_le_upper (actualPrimeFineLabelFinset N tau)
    (actualPrimeFineLabelIntegerUpper N tau) word
    (fun _ _ _ hq => actualPrimeFineLabelFinset_le_integerUpper hq) ps hps
  have hreal : (ps.prod : ℝ) ≤ ((word.map (actualPrimeFineLabelIntegerUpper N tau)).prod : ℝ) := by
    exact_mod_cast hbound
  simpa only [wp, ← actualNatList_cast_prod, List.map_map, Function.comp_def] using hreal

/-- The entire original product carrier obeys the endpoint bound, including
the terms removed by the global squarefree correction. Membership, rather
than membership of the physical squarefree coefficient, is sufficient. -/
theorem actual_rounded_W_tensor_product_bound
    (retain : List ℕ → Bool) (N : ℕ) (epsilon z tau A B C : ℝ) {d a b c : ℕ}
    (hd : d ∈ «universe» N (commonCap N) (commonPresieve epsilon N) z) :
    let g := roundedWBins N tau A B C d
    let cap := commonCap N
    let w := commonPresieve epsilon N
    let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
    let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
    let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
    let S := cellActiveSmall retain N epsilon z tau d
    let R₃ := (T₃.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
    let U₃ := (S.product R₃).image (fun p : ℕ × ℕ => p.1 * p.2)
    let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
    a ∈ T₁.image List.prod → b ∈ T₂.image List.prod → c ∈ U₃ →
      ((a * b * c : ℕ) : ℝ) ≤ commonBetaLevel epsilon N *
        wp key g.left * wp key g.middle * wp key g.right := by
  dsimp only
  intro ha hb hc
  let g := roundedWBins N tau A B C d
  let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
  have ha' : (a : ℝ) ≤ wp key g.left := fine_group_product_le_endpoint N tau g.left ha
  have hb' : (b : ℝ) ≤ wp key g.middle := fine_group_product_le_endpoint N tau g.middle hb
  have hc' : (c : ℝ) ≤ commonBetaLevel epsilon N * wp key g.right :=
    original_rounded_W_third_support_bound retain N epsilon z tau A B C hd hc
  have hleft : 0 ≤ wp key g.left := fine_endpoint_nonneg N tau g.left
  have hmiddle : 0 ≤ wp key g.middle := fine_endpoint_nonneg N tau g.middle
  calc
    ((a * b * c : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) * (c : ℝ) := by simp only [Nat.cast_mul]
    _ ≤ (wp key g.left * wp key g.middle) *
        (commonBetaLevel epsilon N * wp key g.right) :=
      mul_le_mul (mul_le_mul ha' hb' (Nat.cast_nonneg _) hleft) hc'
        (Nat.cast_nonneg _) (mul_nonneg hleft hmiddle)
    _ = _ := by ring

private theorem completion_endpoint_product_le {A B C D U a b c : ℝ}
    (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hcapacity : A * B * C = D)
    (hcases : (a ≤ A ∧ b ≤ B ∧ c ≤ C) ∨
      (B < b ∧ b ≤ B * U ∧ a ≤ A ∧ c ≤ D / (A * b))) :
    a * b * c ≤ D := by
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨hlarge, _, ha, hc⟩
  · exact (mul_le_mul (mul_le_mul ha hb hb0 hA.le) hc hc0
      (mul_nonneg hA.le hB.le)).trans_eq hcapacity
  · have hden : 0 < A * b := mul_pos hA (hB.trans hlarge)
    have hright : A * b * c ≤ D := by
      simpa only [mul_comm c] using (le_div_iff₀ hden).mp hc
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hb0) hc0).trans hright

private theorem actual_W_auxiliary_le_cap (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hW : auxiliary S code e = physical S code e + e)
    (t : Fin 5 → ℝ) (ht : inBox (boxOfCode S code) t) :
    (auxiliary S code e : ℝ) ≤ 153 / 256 := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hfloor := rescueFloor_le_point S code t ht
  have ht0 := (box_coordinate_bounds S code t ht 0).2
  have ht2 := (box_coordinate_bounds S code t ht 2).1
  have hmax : max (VariableEnvelope.A (t 0)) (VariableEnvelope.B (t 2)) ≤ (153 / 256 : ℝ) := by
    apply max_le
    · unfold VariableEnvelope.A
      linarith only [ht0]
    · unfold VariableEnvelope.B VariableEnvelope.cap
      linarith only [ht2]
  have hphysical : (physical S code e : ℝ) = (rescueFloor S code : ℝ) - 2 * (e : ℝ) := by
    simp [physical]
  have hauxiliary : (auxiliary S code e : ℝ) = (physical S code e : ℝ) + (e : ℝ) := by
    rw [hW, Rat.cast_add]
  linarith only [hfloor.trans hmax, hphysical, hauxiliary, heR]

/-- At the genuine retained W owner, every product in the separated
tensor lies below the original common-beta times auxiliary level.
The exact starts parameter epsilon < 1/10000 makes that complete carrier
strictly smaller than N^(299/500), hence no larger than N. The statement
includes nonsquarefree cross-group products and retains the original
stored-row and chronological continuation obligations. -/
theorem original_W_owner_tensor_support (S : CompactStart) {mesh N : ℕ}
    (table : BranchTable mesh) (seedBuffer : ℝ) (hN : 1 < (N : ℝ))
    (hseed : 2 * (19 / 125 : ℝ) < baselineCap seedBuffer)
    (e : ℚ) (he : 0 < e) (heSmall : (e : ℝ) ≤ 1 / 64)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ) / 10)
    (row : SelectedBranchData) (hrow : row.form = SourceForm.wSlot 2)
    (p : Fin 3 → ℕ) (tail : List ℕ)
    (hpcompact : ∀ i, coordinate N (p i) ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ))
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilonMax : epsilon < 1 / 10000)
    (tau : ℝ) (htau : 0 < tau)
    (hwidth : tau * ((actualRoughVectorRankBound (ordinaryNu * epsilon ^ 2) : ℝ) + 1) ≤ (e : ℝ))
    (x : ℝ) (hx : 1 < x) (kappa zeta A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ x ^ (1 / 3 : ℝ))
    (hq : 1 ≤ Real.log (N : ℝ) / Real.log x)
    (hqUpper : Real.log (N : ℝ) / Real.log x ≤ 1 + kappa)
    (hkappa : kappa ≤ (e : ℝ) / 4) (hzeta : 0 ≤ zeta) (hzetaSmall : zeta ≤ (e : ℝ) / 64)
    (htauSmall : (Real.log (N : ℝ) / Real.log x) * tau ≤ (e : ℝ) / 64)
    (hbeta : (Real.log (N : ℝ) / Real.log x) * (ordinaryNu * epsilon) ≤ zeta)
    (word : List ℤ) :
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
      let D := x ^ (q * (auxiliary S code e : ℝ))
      let g := roundedWBins N tau A B C owner
      let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
      let T₁ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.left
      let T₂ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.middle
      let T₃ := actualPrimeSlotBox (actualPrimeFineLabelFinset N tau) g.right
      let S₃ := cellActiveSmall retain N epsilon z tau owner
      let R₃ := (T₃.image List.prod).filter (fun u => u ∈ «universe» N cap w z)
      let U₃ := (S₃.product R₃).image (fun pair : ℕ × ℕ => pair.1 * pair.2)
      (∀ a₁ ∈ T₁.image List.prod, ∀ b₁ ∈ T₂.image List.prod, ∀ c₁ ∈ U₃,
        ((a₁ * b₁ * c₁ : ℕ) : ℝ) ≤ L * D) ∧
      L * D < (N : ℝ) ^ (299 / 500 : ℝ) ∧
      (N : ℝ) ^ (299 / 500 : ℝ) ≤ (N : ℝ) ∧
      L * wp key g.left * wp key g.middle * wp key g.right ≤ L * D := by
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
  let q := Real.log (N : ℝ) / Real.log x
  let theta := q * (auxiliary S code e : ℝ) + 2 * zeta
  let B := x ^ (2 * theta - 1)
  let C := x ^ (1 - theta - 2 * zeta) / A
  let U := x ^ (actualSelectedSubproductUpper (1 + 3 * kappa) theta - (2 * theta - 1))
  let D := x ^ (q * (auxiliary S code e : ℝ))
  let g := roundedWBins N tau A B C owner
  let key := fun l => (actualPrimeFineLabelIntegerUpper N tau l : ℝ)
  have hNpos : (0 : ℝ) < N := zero_lt_one.trans hN
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hBpos : 0 < B := Real.rpow_pos_of_pos hxpos _
  have hb : b ≤ (19 / 125 : ℝ) := by
    unfold b
    cases h : S.start <;> norm_num [startCutoff, h]
  have hmargin : 2 * b < seed := by linarith only [hb, hseed]
  have hu : owner ∈ «universe» N cap w z :=
    (retainedCellOwner_native_trace P a b seed w b tau cap hN hmargin hw).1
  have hpacket := original_W_owner_physical_packet S table seedBuffer hN hseed
    e he heSmall hmesh row hrow p tail hpcompact epsilon hepsilon tau htau hwidth
    x hx kappa zeta A hA hAupper hq hqUpper hkappa hzeta hzetaSmall htauSmall hbeta
    word (fun _ => 0) hw hshape hW hparent hhist hstored hnext
  have hcases : Bounded key A B C g ∨
      (B < wp key g.middle ∧ wp key g.middle ≤ B * U ∧ wp key g.left ≤ A ∧
        wp key g.right ≤ D / (A * wp key g.middle)) := hpacket.2.1
  have hcapacity : A * B * C = D := by
    calc
      A * B * C = B * x ^ (1 - theta - 2 * zeta) := by
        dsimp only [C]
        field_simp [hApos.ne']
      _ = x ^ ((2 * theta - 1) + (1 - theta - 2 * zeta)) := by
        dsimp only [B]
        rw [← Real.rpow_add hxpos]
      _ = D := by
        dsimp only [D, theta]
        congr 1
        ring
  have hkeys : wp key g.left * wp key g.middle * wp key g.right ≤ D :=
    completion_endpoint_product_le (fine_endpoint_nonneg N tau g.left)
      (fine_endpoint_nonneg N tau g.middle) (fine_endpoint_nonneg N tau g.right)
      hApos hBpos hcapacity hcases
  have hLpos : 0 < L := by
    exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNpos _) _
  have hL : L = (N : ℝ) ^ (ordinaryNu * epsilon) := by
    dsimp only [L, commonBetaLevel, rootLevel]
    rw [← Real.rpow_mul hNpos.le]
  have hD : D = (N : ℝ) ^ (auxiliary S code e : ℝ) :=
    (physical_power_eq_local hNpos hx _).symm
  have ht : inBox (boxOfCode S code) (nativeThirdPoint S N p) :=
    nativeThirdPoint_in_box S mesh N p hpcompact
  have haux := actual_W_auxiliary_le_cap S code e he hW (nativeThirdPoint S N p) ht
  have hsmallExponent : ordinaryNu * epsilon < ordinaryNu / 10000 := by
    have h := mul_lt_mul_of_pos_left hepsilonMax (show 0 < ordinaryNu by norm_num [ordinaryNu])
    simpa only [div_eq_mul_inv, one_mul] using h
  have hexponent : ordinaryNu * epsilon + (auxiliary S code e : ℝ) < (299 / 500 : ℝ) := by
    have hbudget : ordinaryNu / 10000 + (153 / 256 : ℝ) < 299 / 500 := by norm_num [ordinaryNu]
    linarith only [hsmallExponent, haux, hbudget]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a₁ ha₁ b₁ hb₁ c₁ hc₁
    have hraw := actual_rounded_W_tensor_product_bound retain N epsilon z tau A B C hu ha₁ hb₁ hc₁
    calc
      ((a₁ * b₁ * c₁ : ℕ) : ℝ) ≤ L * wp key g.left * wp key g.middle * wp key g.right := hraw
      _ = L * (wp key g.left * wp key g.middle * wp key g.right) := by ring
      _ ≤ L * D := mul_le_mul_of_nonneg_left hkeys hLpos.le
  · change L * D < (N : ℝ) ^ (299 / 500 : ℝ)
    rw [hL, hD, ← Real.rpow_add hNpos]
    exact Real.rpow_lt_rpow_of_exponent_lt hN hexponent
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN.le
      (show (299 / 500 : ℝ) ≤ 1 by norm_num)
  · change L * wp key g.left * wp key g.middle * wp key g.right ≤ L * D
    calc
      _ = L * (wp key g.left * wp key g.middle * wp key g.right) := by ring
      _ ≤ L * D := mul_le_mul_of_nonneg_left hkeys hLpos.le

end

end ImbalancedChen.P2OriginalLowerWRoundedTensorSupport
