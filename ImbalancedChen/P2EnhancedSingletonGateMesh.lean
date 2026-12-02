import ImbalancedChen.P2EnhancedSingletonAffineGate
import ImbalancedChen.P2EnhancedSingletonCellTensor
import ImbalancedChen.LogPrimeBoxMesh

/-!
Whole cells and explicit crossing strips for the actual marked singleton
window, residual rank and lower Rosser gates. A closed lower endpoint
stays closed throughout the cell test.
-/

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Set Finset Wu2008DoubleSieve P2EnhancedTwentyOneSameQWeighted
open P5Z.OriginalOrdinaryBetaRegroup P2EnhancedNativeLowerResidualFactor
open P2EnhancedSingletonNativeLower
open P2EnhancedSingletonSignedAP (singletonCellSmallTest)
open scoped Classical

inductive Gate (r : ℕ)
  | windowLower | windowUpper | roughLower (i : Fin r) | roughUpper (i : Fin r)
  | total | cube (i : Fin r) | order (i j : Fin r)
  deriving DecidableEq, Fintype

private def slotRow {d : ℕ} (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private def oldRow (k r : ℕ) : (Slot k r → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin k, slotRow (oldSlot (r := r) i)

def linear (k : ℕ) {r : ℕ} (s₀ t : ℝ) : Gate r → (Slot k r → ℝ) →L[ℝ] ℝ
  | .windowLower => -oldRow k r - s₀ • slotRow (insertedSlot k r)
  | .windowUpper => oldRow k r + t • slotRow (insertedSlot k r)
  | .roughLower i => -slotRow (roughSlot k i)
  | .roughUpper i => oldRow k r + s₀ • slotRow (roughSlot k i)
  | .total => oldRow k r + slotRow (insertedSlot k r) +
      ∑ i : Fin r, slotRow (roughSlot k i)
  | .cube i => if i.val % 2 = 1 then
      oldRow k r + slotRow (insertedSlot k r) +
        ((∑ j : Fin r with j.val < i.val, slotRow (roughSlot k j)) +
          (3 : ℝ) • slotRow (roughSlot k i)) else 0
  | .order i j => if i < j then
      slotRow (roughSlot k j) - slotRow (roughSlot k i) else 0

def offset {r : ℕ} (ρ ell : ℝ) : Gate r → ℝ
  | .windowLower => -ell
  | .roughLower _ => -ρ
  | .cube i => if i.val % 2 = 1 then ell else 1
  | .order i j => if i < j then 0 else 1
  | _ => ell

def closedLower {r : ℕ} : Gate r → Bool
  | .windowLower | .roughLower _ => true
  | _ => false

def gateHolds {k r : ℕ} (ρ ell s₀ t : ℝ) (v : Slot k r → ℝ) (g : Gate r) : Prop :=
  if closedLower g then linear k s₀ t g v ≤ offset ρ ell g
  else linear k s₀ t g v < offset ρ ell g

private theorem windowLower_iff {k r : ℕ} (ρ ell s₀ t : ℝ) (hs : 0 < s₀) (v : Slot k r → ℝ) :
    gateHolds (k := k) ρ ell s₀ t v .windowLower ↔
      (ell - oldMass (k := k) (r := r) v) / s₀ ≤ inserted (k := k) (r := r) v := by
  rw [div_le_iff₀ hs]
  simp [gateHolds, closedLower, linear, offset, slotRow, oldRow, oldMass, inserted,
    _root_.sum_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

private theorem windowUpper_iff {k r : ℕ} (ρ ell s₀ t : ℝ) (ht : 0 < t) (v : Slot k r → ℝ) :
    gateHolds (k := k) ρ ell s₀ t v .windowUpper ↔
      inserted (k := k) (r := r) v < (ell - oldMass (k := k) (r := r) v) / t := by
  rw [lt_div_iff₀ ht]
  simp [gateHolds, closedLower, linear, offset, slotRow, oldRow, oldMass, inserted,
    _root_.sum_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

private theorem roughUpper_iff {k r : ℕ} (ρ ell s₀ t : ℝ) (hs : 0 < s₀) (v : Slot k r → ℝ) (i : Fin r) :
    gateHolds (k := k) ρ ell s₀ t v (.roughUpper i) ↔
      rough (k := k) v i < (ell - oldMass (k := k) (r := r) v) / s₀ := by
  rw [lt_div_iff₀ hs]
  simp [gateHolds, closedLower, linear, offset, slotRow, oldRow, oldMass, rough,
    _root_.sum_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- The finite collection of linear rows is exactly the native region. -/
theorem region_iff_all_rows {k r : ℕ} (ρ ell s₀ t : ℝ) (hs : 0 < s₀) (ht : 0 < t) (v : Slot k r → ℝ) :
    region (k := k) (r := r) ρ ell s₀ t v ↔ ∀ g, gateHolds (k := k) ρ ell s₀ t v g := by
  constructor
  · rintro ⟨hl, hu, hr, ht', hc, ho⟩ g
    cases g with
    | windowLower => exact (windowLower_iff ρ ell s₀ t hs v).mpr hl
    | windowUpper => exact (windowUpper_iff ρ ell s₀ t ht v).mpr hu
    | roughLower i => simpa [gateHolds, closedLower, linear, offset, slotRow, rough] using (hr i).1
    | roughUpper i => exact (roughUpper_iff ρ ell s₀ t hs v i).mpr (hr i).2
    | total => simpa [gateHolds, closedLower, linear, offset, slotRow, oldRow, oldMass, inserted, roughMass, rough,
        _root_.sum_apply] using ht'
    | cube i =>
      by_cases hi : i.val % 2 = 1
      · simpa [gateHolds, closedLower, linear, offset, hi, slotRow, oldRow, oldMass, inserted, roughCube, rough,
          _root_.sum_apply, smul_eq_mul] using hc i hi
      · simp [gateHolds, closedLower, linear, offset, hi]
    | order i j =>
      by_cases hij : i < j
      · simpa [gateHolds, closedLower, linear, offset, hij, slotRow, rough, sub_lt_zero] using ho hij
      · simp [gateHolds, closedLower, linear, offset, hij]
  · intro h
    refine ⟨(windowLower_iff ρ ell s₀ t hs v).mp (h .windowLower),
      (windowUpper_iff ρ ell s₀ t ht v).mp (h .windowUpper), ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨by simpa [gateHolds, closedLower, linear, offset, slotRow, rough] using h (.roughLower i),
        (roughUpper_iff ρ ell s₀ t hs v i).mp (h (.roughUpper i))⟩
    · simpa [gateHolds, closedLower, linear, offset, slotRow, oldRow, oldMass, inserted, roughMass, rough,
        _root_.sum_apply] using h .total
    · intro i hi
      simpa [gateHolds, closedLower, linear, offset, hi, slotRow, oldRow, oldMass, inserted, roughCube, rough,
        _root_.sum_apply, smul_eq_mul] using h (.cube i)
    · intro i j hij
      simpa [gateHolds, closedLower, linear, offset, hij, slotRow, rough, sub_lt_zero] using h (.order i j)

abbrev Grid (k r n : ℕ) := Slot k r → Fin (n + 1)

def innerCells (k r n : ℕ) (ρ ell s₀ t : ℝ) : Finset (Grid k r n) :=
  univ.filter (fun j => ∀ v ∈ logPrimeMeshCell 0 1 n j, region (k := k) (r := r) ρ ell s₀ t v)

def wallReserve {k r : ℕ} (n : ℕ) (ρ ell s₀ t : ℝ) (v : Slot k r → ℝ) : Prop :=
  ∃ g : Gate r, linear k s₀ t g ≠ 0 ∧
    |linear k s₀ t g v - offset ρ ell g| ≤ ‖linear k s₀ t g‖ * logPrimeMeshStep 0 1 n

private theorem same_cell_row_oscillation {d n : ℕ} {j : Fin d → Fin (n + 1)}
    {v w : Fin d → ℝ} (hv : v ∈ logPrimeMeshCell 0 1 n j) (hw : w ∈ logPrimeMeshCell 0 1 n j)
    (R : (Fin d → ℝ) →L[ℝ] ℝ) :
    |R v - R w| ≤ ‖R‖ * logPrimeMeshStep 0 1 n := by
  have hstep := logPrimeMeshStep_pos (a := 0) (b := 1) zero_lt_one n
  have hnorm : ‖v - w‖ ≤ logPrimeMeshStep 0 1 n := by
    apply (pi_norm_le_iff_of_nonneg hstep.le).mpr
    intro i
    have ⟨hvl, hvh⟩ := mem_logPrimeMeshCell.mp hv i
    have ⟨hwl, hwh⟩ := mem_logPrimeMeshCell.mp hw i
    have he := logPrimeMeshHi_eq_lo_add_step 0 1 n j i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := R.le_opNorm (v - w)
  rw [map_sub, Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

/-- An admitted point in a cell outside the inner family has an actual
nonconstant crossing row. This holds for weak and strict gates alike. -/
theorem outside_inner_has_wall {k r n : ℕ} {ρ ell s₀ t : ℝ} (hs : 0 < s₀) (ht : 0 < t)
    {v : Slot k r → ℝ} {j : Grid k r n} (hv : v ∈ logPrimeMeshCell 0 1 n j)
    (hgood : region (k := k) (r := r) ρ ell s₀ t v)
    (hnot : j ∉ innerCells k r n ρ ell s₀ t) : wallReserve (k := k) (r := r) n ρ ell s₀ t v := by
  have hy : ∃ y ∈ logPrimeMeshCell 0 1 n j, ¬ region (k := k) (r := r) ρ ell s₀ t y := by
    by_contra! hall
    exact hnot (mem_filter.mpr ⟨mem_univ _, hall⟩)
  obtain ⟨y, hy, hbad⟩ := hy
  obtain ⟨g, hg⟩ := not_forall.mp ((not_congr (region_iff_all_rows ρ ell s₀ t hs ht y)).mp hbad)
  have hvg := (region_iff_all_rows ρ ell s₀ t hs ht v).mp hgood g
  have hproper : linear k s₀ t g ≠ 0 := by
    intro he
    apply hg
    simpa only [gateHolds, he, zero_apply] using hvg
  have hleft : linear k s₀ t g v ≤ offset ρ ell g := by
    unfold gateHolds at hvg
    split_ifs at hvg
    · exact hvg
    · exact hvg.le
  have hright : offset ρ ell g ≤ linear k s₀ t g y := by
    unfold gateHolds at hg
    split_ifs at hg
    · exact (lt_of_not_ge hg).le
    · exact le_of_not_gt hg
  have hb := (abs_le.mp (same_cell_row_oscillation hv hy (linear k s₀ t g))).1
  have hwidth : 0 ≤ ‖linear k s₀ t g‖ * logPrimeMeshStep 0 1 n :=
    mul_nonneg (norm_nonneg _) (logPrimeMeshStep_pos zero_lt_one n).le
  refine ⟨g, hproper, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- A literal nonzero summand has exactly one mesh cell. Its original
complete-modulus bound places every log coordinate in `[0,1)`. -/
theorem arithmetic_cell_or_wall {k r N cap : ℕ} (hN : 1 < N)
    (b : Fin k → ℕ) (hb : ∀ i, 0 < b i) (p : ℕ) (q : Fin r → ℕ)
    (hp : p.Prime) (hq : ∀ i, (q i).Prime) (ρ ell s₀ t : ℝ) (n : ℕ)
    (hell : ell ≤ 1) (hs : 0 < s₀) (ht : 0 < t)
    (ha : let B := ∏ i, b i
      let Q := (N : ℝ) ^ ell
      let z := cutoff Q B s₀
      p ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti q ∧
        lowerRoughWeight ((B * p) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p : ℕ) : ℝ))
          (∏ i, q i) ≠ 0) :
    let v := actualPrimeTupleLog N (primeSlots b p q)
    ∃! j : Grid k r n, v ∈ logPrimeMeshCell 0 1 n j ∧
      (j ∈ innerCells k r n ρ ell s₀ t ∨ wallReserve (k := k) (r := r) n ρ ell s₀ t v) := by
  dsimp only
  let v := actualPrimeTupleLog N (primeSlots b p q)
  have hgood := ((arithmetic_iff_region hN b hb p q hp hq ρ ell s₀ t).mp ha).2.2
  have hv0 (i : Slot k r) : 0 ≤ v i := by
    have hslot := primeSlots_pos b p q hb hp.pos (fun i => (hq i).pos) i
    have hslot' : (1 : ℝ) ≤ primeSlots b p q i := by exact_mod_cast Nat.succ_le_of_lt hslot
    have hn : (1 : ℝ) < N := by exact_mod_cast hN
    exact div_nonneg (Real.log_nonneg hslot') (Real.log_pos hn).le
  have hsum : (∑ i, v i) = oldMass (k := k) (r := r) v + inserted (k := k) (r := r) v +
      roughMass (k := k) (r := r) v := by
    rw [Fin.sum_univ_add (a := k + 1) (b := r), Fin.sum_univ_castSucc]
    rfl
  have hbox : v ∈ logPrimeBox (fun _ => 0) (fun _ => 1) := by
    apply mem_logPrimeBox.mpr
    intro i
    refine ⟨hv0 i, ?_⟩
    have hle : v i ≤ ∑ j, v j := single_le_sum (fun j _ => hv0 j) (mem_univ i)
    have htotal : (∑ j, v j) < ell := by rw [hsum]; exact hgood.2.2.2.1
    exact (hle.trans_lt htotal).trans_le hell
  obtain ⟨j, hj⟩ := exists_logPrimeMeshCell 0 1 n hbox
  refine ⟨j, ⟨hj, ?_⟩, fun j' hj' => logPrimeMeshCell_unique zero_le_one hj'.1 hj⟩
  by_cases hi : j ∈ innerCells k r n ρ ell s₀ t
  · exact Or.inl hi
  · exact Or.inr (outside_inner_has_wall hs ht hj hgood hi)

/-- This mesh uses exactly the same half-open prime alphabet as the
normalized fixed-cell convolution. -/
theorem mesh_iff_prime_labels {d N n : ℕ} (hN : 1 < N) (P : Fin d → ℕ)
    (hp : ∀ i, (P i).Prime ∧ ¬P i ∣ N) (j : Fin d → Fin (n + 1)) :
    actualPrimeTupleLog N P ∈ logPrimeMeshCell 0 1 n j ↔
      ∀ i, P i ∈ actualPrimeFineLabelFinset N (logPrimeMeshStep 0 1 n) (j i).val := by
  rw [mem_logPrimeMeshCell]
  apply forall_congr'
  intro i
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hpow := actualPrimeTupleLog_rpow hN P (fun i => (hp i).1.pos) i
  rw [mem_actualPrimeFineLabelFinset, ← hpow, Real.rpow_le_rpow_left_iff hn, Real.rpow_lt_rpow_left_iff hn]
  simp [hp i, logPrimeMeshLo, logPrimeMeshHi, logPrimeMeshPoint, Nat.cast_add, mul_comm]

/-- Split a fixed-rank finite family of actual nonzero rows into its
whole cells and its crossing rows. The weight in both sums is the same
native long-modulus test with the full rough product and the original
residual prime-factor parity. -/
theorem signed_rows_inner_plus_crossing {ι : Type*} {k r N cap X : ℕ} (hN : 1 < N)
    (E : Finset ι) (b : ι → Fin k → ℕ) (p : ι → ℕ) (q : ι → Fin r → ℕ)
    (weight : ι → ℝ) (ρ ell s₀ t : ℝ) (n : ℕ) (hell : ell ≤ 1) (hs : 0 < s₀) (ht : 0 < t)
    (hb : ∀ j ∈ E, ∀ i, 0 < b j i) (hp : ∀ j ∈ E, (p j).Prime) (hq : ∀ j ∈ E, ∀ i, (q j i).Prime)
    (ha : ∀ j ∈ E, let B := ∏ i, b j i
      let Q := (N : ℝ) ^ ell
      let z := cutoff Q B s₀
      p j ∈ primeWindow (B * N) z (cutoff Q B t) ∧ StrictAnti (q j) ∧
        lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) z (Q / ((B * p j : ℕ) : ℝ))
          (∏ i, q j i) ≠ 0) :
    let values := fun j : ι =>
      let B := ∏ i, b j i
      let d := ∏ i, q j i
      let Q := (N : ℝ) ^ ell
      weight j * (lowerRoughWeight ((B * p j) * N) cap ((N : ℝ) ^ ρ) (cutoff Q B s₀)
        (Q / ((B * p j : ℕ) : ℝ)) d *
          singletonCellSmallTest N cap X d.primeFactors.card Q ((N : ℝ) ^ ρ) ((B * p j) * d))
    let inner := innerCells k r n ρ ell s₀ t
    ∃ assign : ι → Grid k r n,
      (∀ j ∈ E, actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)) ∈ logPrimeMeshCell 0 1 n (assign j)) ∧
      (∀ j ∈ E, assign j ∉ inner → wallReserve (k := k) (r := r) n ρ ell s₀ t
        (actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)))) ∧
      (∑ j ∈ E, values j) =
        (∑ g ∈ inner, ∑ j ∈ E.filter (fun j => assign j = g), values j) +
          ∑ j ∈ E.filter (fun j => assign j ∉ inner), values j := by
  dsimp only
  have hcell (j : ι) (hj : j ∈ E) :=
    (arithmetic_cell_or_wall hN (b j) (hb j hj) (p j) (q j) (hp j hj) (hq j hj)
      ρ ell s₀ t n hell hs ht (ha j hj)).exists
  choose idx hidx using hcell
  let assign := fun j => if hj : j ∈ E then idx j hj else fun _ => (0 : Fin (n + 1))
  have hm (j : ι) (hj : j ∈ E) :
      actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)) ∈ logPrimeMeshCell 0 1 n (assign j) ∧
      (assign j ∈ innerCells k r n ρ ell s₀ t ∨ wallReserve (k := k) (r := r) n ρ ell s₀ t
        (actualPrimeTupleLog N (primeSlots (b j) (p j) (q j)))) := by
    simpa only [assign, dif_pos hj] using hidx j hj
  refine ⟨assign, fun j hj => (hm j hj).1, fun j hj hbad => (hm j hj).2.resolve_left hbad, ?_⟩
  let inner := innerCells k r n ρ ell s₀ t
  have hf (g : Grid k r n) (hg : g ∈ inner) :
      (E.filter (fun j => assign j ∈ inner)).filter (fun j => assign j = g) =
        E.filter (fun j => assign j = g) := by
    ext j
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hg⟩, h.2⟩⟩
  rw [← sum_filter_add_sum_filter_not E (fun j => assign j ∈ inner)]
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := E.filter (fun j => assign j ∈ inner))
    (t := inner) (g := assign) (fun j hj => (mem_filter.mp hj).2)]
  exact sum_congr rfl (fun g hg => by rw [hf g hg])

end
end ImbalancedChen.P2EnhancedSingletonAffineGate
