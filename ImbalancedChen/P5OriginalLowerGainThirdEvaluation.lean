import ImbalancedChen.P5OriginalLowerGainThirdRow

/-! Kernel evaluation of the original Q112 corner floor. The reader used by
the finite arithmetic must be proved equal to the original recurrence. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Set MeasureTheory OriginalU2CoupledRecurrenceSourceOnly
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff)
open scoped BigOperators

/-- The literal lower numerator with its array access exposed. -/
def readNumeratorLo (read : ℕ → OriginalNode) (q : ℚ) : ℤ :=
  let a := q.num
  let b : ℤ := q.den
  let i := literalQueryIndex a b
  let r := a * 16384 % b
  if r = 0 then (read i).Llo else
    ((read i).Llo * (b - r) + (read (i + 1)).Llo * r) / b

/-- The same local Q112 curvature allowance as the original upper numerator. -/
def readNumeratorHi (read : ℕ → OriginalNode) (q : ℚ) : ℤ :=
  let a := q.num
  let b : ℤ := q.den
  let i := literalQueryIndex a b
  let r := a * 16384 % b
  if r = 0 then (read i).Lhi else
    -(-((read i).Lhi * (b - r) + (read (i + 1)).Lhi * r) / b) + queryError i

/-- The only two array indices consulted by a compact query. -/
def readQueryIndex (q : ℚ) : ℕ := literalQueryIndex q.num q.den

theorem readNumerators_eq_original {read : ℕ → OriginalNode} {q : ℚ} (hq : 0 ≤ q)
    (h₀ : read (readQueryIndex q) = originalFinalNodes (readQueryIndex q))
    (h₁ : read (readQueryIndex q + 1) = originalFinalNodes (readQueryIndex q + 1)) :
    readNumeratorLo read q = originalQueryNumeratorLo q ∧
      readNumeratorHi read q = originalQueryNumeratorHi q := by
  have hb : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have ha : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hc : (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q := by
    simpa only [Int.cast_natCast] using q.num_div_den
  have he := original_query_numerators_literal q.num (q.den : ℤ) hb ha
  rw [hc] at he
  simp only [readQueryIndex] at h₀ h₁
  exact ⟨by simpa only [readNumeratorLo, literalQueryNumeratorLo, h₀, h₁] using he.1.symm,
    by simpa only [readNumeratorHi, literalQueryNumeratorHi, h₀, h₁] using he.2.symm⟩

namespace LowerGainThreeRow

def readFloor (read : ℕ → OriginalNode) (d : LowerGainThreeRow) : ℚ :=
  lowerGainThreeCornerFloorWith (readNumeratorLo read) (readNumeratorHi read)
    d.oldCorner d.newCorner d.b d.l d.r

def readThrough (d : LowerGainThreeRow) : ℕ :=
  max (max (readQueryIndex (d.oldCorner / d.l)) (readQueryIndex (d.oldCorner / d.r)))
      (max (readQueryIndex (d.newCorner / d.l + d.b)) (readQueryIndex (d.newCorner / d.r + d.b))) + 1

theorem Valid.readFloor_eq_sliceFloor {w : ℚ} {d : LowerGainThreeRow} (hd : d.Valid w)
    {read : ℕ → OriginalNode} (hread : ∀ i ≤ d.readThrough, read i = originalFinalNodes i) :
    d.readFloor read = d.sliceFloor := by
  have fromPrefix {q : ℚ} (hq : 2 ≤ q) (hi : readQueryIndex q + 1 ≤ d.readThrough) :=
    readNumerators_eq_original ((by norm_num : (0 : ℚ) ≤ 2).trans hq)
      (hread _ ((Nat.le_succ _).trans hi)) (hread _ hi)
  have h₁ := (fromPrefix hd.old_left.1 (by simp [readThrough])).1
  have h₂ := (fromPrefix hd.old_right.1 (by simp [readThrough])).2
  have h₃ := (fromPrefix hd.new_left.1 (by simp [readThrough])).2
  have h₄ := (fromPrefix hd.new_right.1.le (by simp [readThrough])).1
  simp only [readFloor, sliceFloor, lowerGainThreeCornerFloor, lowerGainThreeCornerFloorWith,
    h₁, h₂, h₃, h₄]

private instance (d : LowerGainThreeRow) (z : ℚ) : Decidable (d.capEndpoint z) := by
  unfold capEndpoint
  split <;> infer_instance

private def maskSlots (d : LowerGainThreeRow) : Prop :=
  match d.mask with
  | none => True
  | some M => ∀ i ∈ M, (i : Fin 5).val < 3

private instance (d : LowerGainThreeRow) : Decidable d.maskSlots := by
  unfold maskSlots
  split <;> infer_instance

private def orderCheck (d : LowerGainThreeRow) : Bool :=
  if d.diagonal then decide (d.xl = d.yl ∧ d.xr = d.yr) else decide (d.yr ≤ d.xl)

/-- The actual admitted geometry and four Q112 query domains as a finite check. -/
def geometryCheck (d : LowerGainThreeRow) (w : ℚ) : Bool :=
  decide (0 < d.xl ∧ 0 < d.yl ∧ d.xl ≤ d.xr ∧ d.yl ≤ d.yr ∧ d.xr ≤ w ∧ d.yr ≤ w ∧
    0 < d.l ∧ d.l ≤ d.r ∧ d.r ≤ d.yl ∧ d.orderCheck = true ∧
    d.xr + 3 * d.yr < 249 / 448 ∧ 0 < d.newCorner ∧
    (2 ≤ d.oldCorner / d.l ∧ d.oldCorner / d.l ≤ 12) ∧
    (2 ≤ d.oldCorner / d.r ∧ d.oldCorner / d.r ≤ 12) ∧
    (2 ≤ d.newCorner / d.l + d.b ∧ d.newCorner / d.l + d.b ≤ 12) ∧
    (2 < d.newCorner / d.r + d.b ∧ d.newCorner / d.r + d.b ≤ 12) ∧
    d.maskSlots ∧ d.capEndpoint d.l ∧ d.capEndpoint d.r)

theorem geometryCheck_sound {w : ℚ} {d : LowerGainThreeRow} (h : d.geometryCheck w = true) :
    d.Valid w := by
  unfold geometryCheck at h
  obtain ⟨hxl, hyl, hx, hy, hxw, hyw, hz, hz', hzy, ho, hhist, hnew,
    h₁, h₂, h₃, h₄, hm, hcl, hcr⟩ := of_decide_eq_true h
  have horder : if d.diagonal then d.xl = d.yl ∧ d.xr = d.yr else d.yr ≤ d.xl := by
    by_cases hdiag : d.diagonal = true
    · rw [orderCheck, if_pos hdiag] at ho
      rw [if_pos hdiag]
      exact of_decide_eq_true ho
    · rw [orderCheck, if_neg hdiag] at ho
      rw [if_neg hdiag]
      exact of_decide_eq_true ho
  have hmask (M : Finset (Fin 5)) (hM : d.mask = some M) : ∀ i ∈ M, (i : Fin 5).val < 3 := by
    simpa only [maskSlots, hM] using hm
  exact ⟨hxl, hyl, hx, hy, hxw, hyw, hz, hz', hzy, horder, hhist, hnew,
    h₁, h₂, h₃, h₄, hmask, hcl, hcr⟩

/-- A directed Q160 integer credit, rounded down before computing the total. -/
def creditCheck (read : ℕ → OriginalNode) (d : LowerGainThreeRow) (credit : ℤ) : Bool :=
  decide (0 ≤ d.xLogFloor ∧ 0 ≤ d.yLogFloor ∧ 0 ≤ d.readFloor read ∧
    (credit : ℚ) / 2 ^ 160 ≤ 4 * d.readFloor read * d.massFloor)

theorem checked_credit_le {S : CompactStart} {d : LowerGainThreeRow} {credit : ℤ}
    {read : ℕ → OriginalNode} (hread : ∀ i ≤ d.readThrough, read i = originalFinalNodes i)
    (hg : d.geometryCheck (startCutoff S.start) = true) (hc : d.creditCheck read credit = true) :
    (credit : ℝ) / 2 ^ 160 ≤ ∫ t in d.region, lowerGainIdealThreeKernel S t := by
  have hd := geometryCheck_sound hg
  unfold creditCheck at hc
  obtain ⟨hx, hy, hf, hv⟩ := of_decide_eq_true hc
  rw [hd.readFloor_eq_sliceFloor hread] at hf hv
  refine le_trans ?_ (hd.credit_le hx hy hf)
  exact_mod_cast hv

/-- A sum of outward-rounded integer credits on disjoint admitted rows. -/
theorem sum_checked_credit_le (S : CompactStart) {ι : Type*} (cells : Finset ι)
    (row : ι → LowerGainThreeRow) (credit : ι → ℤ) (read : ℕ → OriginalNode)
    (hg : ∀ i ∈ cells, (row i).geometryCheck (startCutoff S.start) = true)
    (hr : ∀ i ∈ cells, ∀ j ≤ (row i).readThrough, read j = originalFinalNodes j)
    (hc : ∀ i ∈ cells, (row i).creditCheck read (credit i) = true)
    (hs : (↑cells : Set ι).Pairwise (fun i j => (row i).Separate (row j))) :
    (∑ i ∈ cells, (credit i : ℝ) / 2 ^ 160) ≤ lowerGainFullThreeIntegral S := by
  have hv i hi := geometryCheck_sound (hg i hi)
  exact lowerGainFullThreeIntegral_ge_disjoint S cells (fun i => (row i).region) _
    (fun i _ => (row i).measurableSet_region)
    (fun i hi j hj hij => (hs hi hj hij).disjoint (hv i hi) (hv j hj))
    (fun i hi => (hv i hi).region_subset)
    (fun i hi => checked_credit_le (hr i hi) (hg i hi) (hc i hi))

end LowerGainThreeRow
end ImbalancedChen.P5OriginalRestoreThirdEnvelope
