import ImbalancedChen.P5OriginalJointPresievedCompiler
import ImbalancedChen.Part3ActualCompactAllRankSupport
import ImbalancedChen.P3BMarkedWholeBoxTensor
import Batteries.Tactic.OpenPrivate

/-!
F043, `coef:tensor-identity`. The original C whole-cell geometry from
`20261028-resume-30g/coefficient_signed`, with the original owner, half-open
fine cells, strict rough «prefix» gates, and the existing residual scalar.
Only declarations consumed by the full marked rectangle are imported.
-/

noncomputable section
open Classical Set
open scoped BigOperators
open ImbalancedChen

namespace ImbalancedChen.P5Z.PresievedRoughSlotAffineGates
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open Part3.ActualCompactAllRankSupport

def «prefix» {r : ℕ} (v : Fin r → ℝ) (i : Fin r) : ℝ := ∑ j : Fin r with j.val < i.val, v j

def cube {r : ℕ} (v : Fin r → ℝ) (i : Fin r) : ℝ := «prefix» v i + 3 * v i

def totalRow (r : ℕ) : (Fin r → ℝ) →L[ℝ] ℝ := ∑ i : Fin r, ContinuousLinearMap.proj i

def cubeRow {r : ℕ} (i : Fin r) : (Fin r → ℝ) →L[ℝ] ℝ :=
  (∑ j : Fin r with j.val < i.val, ContinuousLinearMap.proj j) + (3 : ℝ) • ContinuousLinearMap.proj i

theorem cubeRow_apply {r : ℕ} (i : Fin r) (v : Fin r → ℝ) : cubeRow i v = cube v i := by
  simp [cubeRow, cube, «prefix», smul_eq_mul]

def region (r : ℕ) (ell : ℝ) : Set (Fin r → ℝ) :=
  {v | (∑ i : Fin r, v i) < ell ∧ ∀ i : Fin r, Even i.val → cube v i < ell}

/-- Exact arithmetic index dictionary for the original odd-cardinality
set filter, with no parity test removed and no full-square substitution. -/
theorem original_upper_iff_indexed {r : ℕ} (L : ℝ) (p : Fin r → ℕ) (hdesc : StrictAnti p) :
    UpperAdmissibleSet L (List.ofFn p).toFinset ↔
      ∀ i : Fin r, Even i.val →
        (∏ j : Fin r with j.val < i.val, (p j : ℝ)) * (p i : ℝ) ^ 3 < L := by
  have hsort : (List.ofFn p).Pairwise (· > ·) := List.pairwise_ofFn.mpr hdesc
  constructor
  · intro h i hi
    have hidx : i.val < (List.ofFn p).length := by simpa only [List.length_ofFn] using i.isLt
    have hpar : i.val % 2 = (if true = true then 0 else 1) := by
      change i.val % 2 = 0
      exact Nat.even_iff.mp hi
    have hc := upper_set_indexed_cubes (List.ofFn p) hsort h i.val hidx hpar
    simpa only [List.prod_take_ofFn, List.getElem_ofFn, actualNatList_cast_prod,
      Nat.cast_prod, List.length_ofFn] using hc
  · intro h q hq hodd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hq)
    have hi : i.val < (List.ofFn p).length := by simpa only [List.length_ofFn] using i.isLt
    have hf := decreasing_filter_eq_take (List.ofFn p) hsort i.val hi
    have hnd : ((List.ofFn p).take (i.val + 1)).Nodup :=
      hsort.nodup.sublist (List.take_sublist _ _)
    have hcard : (((List.ofFn p).toFinset).filter (fun q => p i ≤ q)).card = i.val + 1 := by
      simpa only [List.getElem_ofFn] using congrArg Finset.card hf |>.trans
        (by rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_ofFn,
          Nat.min_eq_left (by omega)])
    have heven : Even i.val := by
      rw [hcard, Nat.even_iff] at hodd
      rw [Nat.even_iff]
      omega
    have hp : ((List.ofFn p).take (i.val + 1)).toFinset.prod id =
        ((List.ofFn p).take (i.val + 1)).prod := by
      simpa only [List.map_id] using List.prod_toFinset (id : ℕ → ℕ) hnd
    have hf' : (((List.ofFn p).toFinset).filter (fun q => p i ≤ q)) =
        ((List.ofFn p).take (i.val + 1)).toFinset := by simpa only [List.getElem_ofFn] using hf
    rw [hf', hp, List.take_succ_eq_append_getElem hi]
    simp only [List.prod_append, List.prod_singleton, List.prod_take_ofFn,
      List.getElem_ofFn, Fin.eta, Nat.cast_mul, Nat.cast_prod]
    convert h i heven using 1
    ring

theorem total_rpow {r N : ℕ} (hN : 1 < N) (p : Fin r → ℕ) (hp : ∀ i, 0 < p i) :
    (N : ℝ) ^ (∑ i : Fin r, actualPrimeTupleLog N p i) = ((List.ofFn p).prod : ℝ) := by
  rw [Real.rpow_sum_of_pos (by exact_mod_cast (zero_lt_one.trans hN)), List.prod_ofFn, Nat.cast_prod]
  exact Finset.prod_congr rfl (fun i hi => actualPrimeTupleLog_rpow hN p hp i)

theorem cube_rpow {r N : ℕ} (hN : 1 < N) (p : Fin r → ℕ) (hp : ∀ i, 0 < p i) (i : Fin r) :
    (N : ℝ) ^ cube (actualPrimeTupleLog N p) i =
      (∏ j : Fin r with j.val < i.val, (p j : ℝ)) * (p i : ℝ) ^ 3 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  have h3 : (N : ℝ) ^ (3 * actualPrimeTupleLog N p i) = (p i : ℝ) ^ 3 := by
    rw [mul_comm (3 : ℝ), Real.rpow_mul hn.le, actualPrimeTupleLog_rpow hN p hp i]
    exact Real.rpow_natCast (p i : ℝ) 3
  rw [cube, Real.rpow_add hn, «prefix», Real.rpow_sum_of_pos hn, h3]
  congr 1
  exact Finset.prod_congr rfl (fun j hj => actualPrimeTupleLog_rpow hN p hp j)

/-- Literal original upper predicate at the SAME scale N is equivalent
to this finite strict affine gate region; every rank is covered. -/
theorem original_upper_prefix_iff_log {r N : ℕ} (hN : 1 < N) (ell : ℝ)
    (p : Fin r → ℕ) (hp : ∀ i, 0 < p i) (hdesc : StrictAnti p) :
    ordinaryRosserPrefixAdmissible false ((N : ℝ) ^ ell) (List.ofFn p).reverse ↔
      actualPrimeTupleLog N p ∈ region r ell := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  simp only [ordinaryRosserPrefixAdmissible, Bool.false_eq_true, if_false,
    List.prod_reverse, List.toFinset_reverse, original_upper_iff_indexed _ _ hdesc]
  change (((List.ofFn p).prod : ℝ) < (N : ℝ) ^ ell ∧ _) ↔ _
  rw [← total_rpow hN p hp, Real.rpow_lt_rpow_left_iff hn]
  apply and_congr_right
  intro htotal
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro hi
  rw [← cube_rpow hN p hp i, Real.rpow_lt_rpow_left_iff hn]

end ImbalancedChen.P5Z.PresievedRoughSlotAffineGates

namespace ImbalancedChen.P5Z.PresievedFineLabelPrimeBoxes
open PresievedRoughSlotAffineGates

def finePrimeSet (N cap : ℕ) (w Z a b : ℝ) : Finset ℕ :=
  (roughPrimeFinset N cap w Z).filter (fun p => (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)

/-- Actual Cartesian slot membership, with every occurrence retained.
Repeated labels remain repeated slots; no factorial is taken here. -/
theorem mem_primeSlotBox_ofFn {ι : Type*} (B : ι → Finset ℕ) :
    ∀ {r : ℕ} (labels : Fin r → ι) (p : Fin r → ℕ),
      List.ofFn p ∈ actualPrimeSlotBox B (List.ofFn labels) ↔ ∀ i, p i ∈ B (labels i) := by
  intro r
  induction r with
  | zero => intro labels p; simp [List.ofFn_zero, actualPrimeSlotBox]
  | succ r ih =>
    intro labels p
    simp only [List.ofFn_succ, actualPrimeSlotBox]
    constructor
    · intro hp
      obtain ⟨⟨q, qs⟩, hpair, heq⟩ := Finset.mem_image.mp hp
      obtain ⟨hq, hqs⟩ := Finset.mem_product.mp hpair
      obtain ⟨rfl, htail⟩ := List.cons.inj heq
      have hh := (ih (fun i => labels i.succ) (fun i => p i.succ)).mp (htail ▸ hqs)
      intro i
      refine Fin.cases hq (fun j => hh j) i
    · intro hp
      apply Finset.mem_image.mpr
      refine ⟨(p 0, List.ofFn (fun i : Fin r => p i.succ)), ?_, rfl⟩
      exact Finset.mem_product.mpr ⟨hp 0, (ih _ _).mpr (fun i => hp i.succ)⟩

theorem finePrimeSet_log_iff {N cap p : ℕ} (hN : 1 < N) (w Z a b : ℝ) :
    p ∈ finePrimeSet N cap w Z a b ↔ p ∈ roughPrimeFinset N cap w Z ∧
      a ≤ Real.log (p : ℝ) / Real.log (N : ℝ) ∧ Real.log (p : ℝ) / Real.log (N : ℝ) < b := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro hp
    obtain ⟨hr, ha, hb⟩ := Finset.mem_filter.mp hp
    have hpos := (mem_roughPrimeFinset.mp hr).2.1.pos
    have hpow : (N : ℝ) ^ (Real.log (p : ℝ) / Real.log (N : ℝ)) = (p : ℝ) :=
      actualPrimeTupleLog_rpow hN (fun _ : Fin 1 => p) (fun _ => hpos) 0
    refine ⟨hr, ?_, ?_⟩
    · exact (Real.rpow_le_rpow_left_iff hn).mp (by simpa only [hpow] using ha)
    · exact (Real.rpow_lt_rpow_left_iff hn).mp (by simpa only [hpow] using hb)
  · rintro ⟨hr, ha, hb⟩
    have hpos := (mem_roughPrimeFinset.mp hr).2.1.pos
    have hpow : (N : ℝ) ^ (Real.log (p : ℝ) / Real.log (N : ℝ)) = (p : ℝ) :=
      actualPrimeTupleLog_rpow hN (fun _ : Fin 1 => p) (fun _ => hpos) 0
    apply Finset.mem_filter.mpr
    refine ⟨hr, ?_, ?_⟩
    · simpa only [hpow] using (Real.rpow_le_rpow_left_iff hn).mpr ha
    · simpa only [hpow] using (Real.rpow_lt_rpow_left_iff hn).mpr hb

/-- Exact logarithmic product-box dictionary for a literal original
fine-label word. Arithmetic prime and target predicates remain explicit. -/
theorem fine_box_log_dictionary {ι : Type*} {r N : ℕ} (hN : 1 < N) (cap : ℕ)
    (w Z : ℝ) (a b : ι → ℝ) (labels : Fin r → ι) (p : Fin r → ℕ) :
    List.ofFn p ∈ actualPrimeSlotBox (fun i => finePrimeSet N cap w Z (a i) (b i)) (List.ofFn labels) ↔
      (∀ i, p i ∈ roughPrimeFinset N cap w Z) ∧
        actualPrimeTupleLog N p ∈ logPrimeBox (fun i => a (labels i)) (fun i => b (labels i)) := by
  rw [mem_primeSlotBox_ofFn]
  simp only [finePrimeSet_log_iff hN, mem_logPrimeBox, actualPrimeTupleLog]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · rintro ⟨hr, hl⟩ i
    exact ⟨hr i, hl i⟩

end ImbalancedChen.P5Z.PresievedFineLabelPrimeBoxes

namespace ImbalancedChen.P5Z.PresievedRoughGateMeshReserve
open PresievedRoughSlotAffineGates

abbrev Grid (r n : ℕ) := Fin r → Fin (n + 1)
abbrev GateSlot (r : ℕ) := Unit ⊕ Fin r ⊕ (Fin r × Fin r)

def row {r : ℕ} : GateSlot r → (Fin r → ℝ) →L[ℝ] ℝ
  | .inl _ => totalRow r
  | .inr (.inl i) => if Even i.val then cubeRow i else 0
  | .inr (.inr (i, j)) => if i < j then (ContinuousLinearMap.proj j : (Fin r → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj i else 0

def offset {r : ℕ} (ell : ℝ) : GateSlot r → ℝ
  | .inl _ => ell
  | .inr (.inl i) => if Even i.val then ell else 1
  | .inr (.inr (i, j)) => if i < j then 0 else 1

def roughRegion (r : ℕ) (ell : ℝ) : Set (Fin r → ℝ) :=
  {v | ∀ g : GateSlot r, row g v < offset ell g}

/-- Exact original strict upper-«prefix» tests together with literal
descending slot order, including all equality faces in the complement. -/
theorem roughRegion_dictionary {r : ℕ} (ell : ℝ) (v : Fin r → ℝ) :
    v ∈ roughRegion r ell ↔ v ∈ region r ell ∧ StrictAnti v := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [row, offset, totalRow, Finset.sum_apply] using h (.inl ())
    · intro i hi
      simpa [row, offset, hi, cubeRow_apply] using h (.inr (.inl i))
    · intro i j hij
      have hg := h (.inr (.inr (i, j)))
      simpa [row, offset, hij, sub_lt_zero] using hg
  · rintro ⟨⟨ht, hc⟩, hanti⟩ g
    rcases g with _ | (i | ⟨i, j⟩)
    · simpa [row, offset, totalRow, Finset.sum_apply] using ht
    · by_cases hi : Even i.val
      · simpa [row, offset, hi, cubeRow_apply] using hc i hi
      · simp [row, offset, hi]
    · by_cases hij : i < j
      · simpa [row, offset, hij, sub_lt_zero] using hanti hij
      · simp [row, offset, hij]

def cell {r : ℕ} (a b : ℝ) (n : ℕ) (j : Grid r n) : Set (Fin r → ℝ) :=
  logPrimeMeshCell a b n j

def innerCells (r : ℕ) (a b ell : ℝ) (n : ℕ) : Finset (Grid r n) :=
  Finset.univ.filter (fun j => ∀ v ∈ cell a b n j, v ∈ roughRegion r ell)

end ImbalancedChen.P5Z.PresievedRoughGateMeshReserve

namespace ImbalancedChen.P5Z.All16FineMeshGateScalar
open PresievedRoughSlotAffineGates PresievedRoughGateMeshReserve PresievedFineLabelPrimeBoxes

def meshPrimeAlphabet (N cap : ℕ) (w Z : ℝ) (m : ℕ) (i : Fin (m + 1)) : Finset ℕ :=
  finePrimeSet N cap w Z (logPrimeMeshPoint 0 1 m i.val)
    (logPrimeMeshPoint 0 1 m (i.val + 1))

def meshPrimeBox {r : ℕ} (N cap : ℕ) (w Z : ℝ) (m : ℕ)
    (j : Grid r m) : Finset (List ℕ) :=
  actualPrimeSlotBox (meshPrimeAlphabet N cap w Z m) (List.ofFn j)

/-- The mesh alphabet is an actual original-prime box, not a symbolic
index attached after evaluating the arithmetic discrepancy. -/
theorem mesh_box_dictionary {r N cap m : ℕ} (hN : 1 < N) (w Z : ℝ)
    (j : Grid r m) (p : Fin r → ℕ) :
    List.ofFn p ∈ meshPrimeBox N cap w Z m j ↔
      (∀ i, p i ∈ roughPrimeFinset N cap w Z) ∧
        actualPrimeTupleLog N p ∈ cell (r := r) 0 1 m j := by
  exact fine_box_log_dictionary hN cap w Z
    (fun i : Fin (m + 1) => logPrimeMeshPoint 0 1 m i.val)
    (fun i : Fin (m + 1) => logPrimeMeshPoint 0 1 m (i.val + 1)) j p

/-- Every tuple of a certified inner fine box satisfies the literal
original upper gate, with order and strict faces preserved. -/
theorem inner_mesh_box_original_gates {r N cap m : ℕ} (hN : 1 < N)
    (w Z ell : ℝ) {j : Grid r m} (hj : j ∈ innerCells r 0 1 ell m)
    (p : Fin r → ℕ) (hp : List.ofFn p ∈ meshPrimeBox N cap w Z m j) :
    StrictAnti p ∧ ordinaryRosserPrefixAdmissible false ((N : ℝ) ^ ell)
      (List.ofFn p).reverse := by
  have hbox := (mesh_box_dictionary hN w Z j p).mp hp
  have hregion := (roughRegion_dictionary ell _).mp ((Finset.mem_filter.mp hj).2 _ hbox.2)
  have hpos : ∀ i, 0 < p i := fun i => (mem_roughPrimeFinset.mp (hbox.1 i)).2.1.pos
  have hanti := (actualPrimeTupleLog_strictAnti_iff hN p hpos).mp hregion.2
  exact ⟨hanti, (original_upper_prefix_iff_log hN ell p hpos hanti).mpr hregion.1⟩

def meshMultiplicity {r m : ℕ} (j : Grid r m) : ℕ :=
  ∏ i ∈ (List.ofFn j).toFinset, ((List.ofFn j).count i).factorial

end ImbalancedChen.P5Z.All16FineMeshGateScalar

namespace ImbalancedChen.P5Z.All16InnerCartesianDictionary
open PresievedRoughGateMeshReserve All16FineMeshGateScalar

/-- The lower corner of an inner mesh cell is itself a valid point,
so its strict order forces the fine labels to be injective. -/
theorem inner_mesh_labels_injective {r m : ℕ} (ell : ℝ)
    {j : Grid r m} (hj : j ∈ innerCells r 0 1 ell m) : Function.Injective j := by
  have hlo : logPrimeMeshLo 0 1 m j ∈ cell 0 1 m j := by
    apply mem_logPrimeMeshCell.mpr
    intro i
    exact ⟨le_rfl, (logPrimeMeshLoHi_bounds (by norm_num : (0 : ℝ) < 1) m j i).2.1⟩
  have hanti := ((roughRegion_dictionary ell _).mp ((Finset.mem_filter.mp hj).2 _ hlo)).2
  intro i k hik
  apply hanti.injective
  simp only [logPrimeMeshLo, hik]

private theorem nodup_word_factorial_one {ι : Type*} [DecidableEq ι] :
    ∀ input : List ι, input.Nodup →
      (∏ i ∈ input.toFinset, (input.count i).factorial) = 1 := by
  intro input
  induction input with
  | nil => simp
  | cons a input ih =>
      intro hnd
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
      have hnot : a ∉ input.toFinset := by simpa using ha
      rw [List.toFinset_cons, Finset.prod_insert hnot]
      have hc : (a :: input).count a = 1 := by
        simp [List.count_eq_zero_of_not_mem ha]
      rw [hc]
      simp only [Nat.factorial_one, one_mul]
      calc
        _ = ∏ i ∈ input.toFinset, (input.count i).factorial := by
          apply Finset.prod_congr rfl
          intro i hi
          have hne : i ≠ a := by
            intro h
            exact ha (h ▸ List.mem_toFinset.mp hi)
          simp [Ne.symm hne]
        _ = 1 := ih ht

/-- This strict-order inner subdivision has no repeated fine label.
Its literal M_res is one, derived before source normalization is used. -/
theorem inner_mesh_multiplicity_one {r m : ℕ} (ell : ℝ)
    {j : Grid r m} (hj : j ∈ innerCells r 0 1 ell m) : meshMultiplicity j = 1 := by
  exact nodup_word_factorial_one (List.ofFn j)
    (List.nodup_ofFn.mpr (inner_mesh_labels_injective ell hj))

end ImbalancedChen.P5Z.All16InnerCartesianDictionary

namespace ImbalancedChen.P5Z.JointPresievedSlotAffineRealization

def slotVector (ps : List ℕ) (i : Fin ps.length) : ℕ := ps[i.val]

theorem ofFn_slotVector (ps : List ℕ) : List.ofFn (slotVector ps) = ps :=
  List.ofFn_getElem

end ImbalancedChen.P5Z.JointPresievedSlotAffineRealization

namespace ImbalancedChen.P5Z.ActualInnerMeshSeparatedGamma
open PresievedRoughGateMeshReserve All16FineMeshGateScalar JointPresievedSlotAffineRealization

theorem mesh_prime_rough {N cap m : ℕ} {w Z : ℝ} {i : Fin (m + 1)} {p : ℕ}
    (hp : p ∈ meshPrimeAlphabet N cap w Z m i) : p ∈ roughPrimeFinset N cap w Z :=
  (Finset.mem_filter.mp hp).1

/-- List form of the independent all-tuple original gate certificate. -/
theorem inner_list_original_gates {r N cap m : ℕ} (hN : 1 < N)
    (w Z ell : ℝ) {j : Grid r m} (hj : j ∈ innerCells r 0 1 ell m)
    (ps : List ℕ) (hps : ps ∈ meshPrimeBox N cap w Z m j) :
    ps.Pairwise (· > ·) ∧ ordinaryRosserPrefixAdmissible false ((N : ℝ) ^ ell) ps.reverse := by
  have hlen : ps.length = r := by
    simpa only [List.length_ofFn] using actualPrimeSlotBox_length
      (meshPrimeAlphabet N cap w Z m) (List.ofFn j) ps hps
  subst r
  let p := slotVector ps
  have hlist : List.ofFn p = ps := ofFn_slotVector ps
  have hmem : List.ofFn p ∈ meshPrimeBox N cap w Z m j := by rwa [hlist]
  obtain ⟨hanti, hadm⟩ := inner_mesh_box_original_gates hN w Z ell hj p hmem
  have hsorted : ps.Pairwise (· > ·) := by
    rw [← hlist]
    exact List.pairwise_ofFn.mpr hanti
  exact ⟨hsorted, by simpa only [hlist] using hadm⟩

end ImbalancedChen.P5Z.ActualInnerMeshSeparatedGamma

namespace ImbalancedChen.P5Z.All16MarkedCommonFineSource
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open PresievedRoughGateMeshReserve PresievedFineLabelPrimeBoxes All16FineMeshGateScalar
open ActualInnerMeshSeparatedGamma All16InnerCartesianDictionary JointPresievedSlotAffineRealization

/-- The coordinate function in the original paired-row `nativeMask`. -/
def nativeMask (M : Set (ℝ × ℝ)) (N : ℕ) (p : ℕ × ℕ) : Prop :=
  (Real.log (p.2 : ℝ) / Real.log (N : ℝ), Real.log (p.1 : ℝ) / Real.log (N : ℝ)) ∈ M

abbrev CoarseGrid (n : ℕ) := U1011OriginalFifteenNativeGridCells.Grid n

def pack (p : Fin 4 → ℕ) : Four := ((p 3, p 2), (p 1, p 0))

@[simp] theorem slots_pack (p : Fin 4 → ℕ) : slots (pack p) = p := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem fullPrefix_pack (p : Fin 4 → ℕ) : fullPrefix (pack p) = ∏ i, p i := by
  simp only [fullPrefix, slots_pack]

def cellZeta (n : ℕ) (eta : ℚ) (c : CoarseGrid n) : ℝ :=
  (U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent
    (U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c))
    (U1011OriginalFifteenNativeGridCells.gridBox n c) eta : ℝ)

def cellEll (n : ℕ) (eta : ℚ) (c : CoarseGrid n) : ℝ :=
  (U1011OriginalSixteenNearCapBoxProfiles.physicalResidual
    (U1011OriginalSixteenStaticNativeCompiler.boxPolicy
      (U1011OriginalFifteenNativeGridCells.gridBox n c))
    (U1011OriginalFifteenNativeGridCells.gridBox n c) eta : ℝ)

def cellZ (n N : ℕ) (eta : ℚ) (c : CoarseGrid n) : ℝ :=
  (N : ℝ) ^ cellZeta n eta c

def cellCap (n N : ℕ) (eta : ℚ) (c : CoarseGrid n) : ℕ := Nat.ceil (cellZ n N eta c)

/-- Literal ORIGINAL fine bins, on one common prime carrier for BOTH
marked and residual occurrences.  Physical cutoffs are imposed below by
the geometric certificate, not by changing the alphabet in one group. -/
def commonAlphabet (N m : ℕ) : Fin (m + 1) → Finset ℕ :=
  meshPrimeAlphabet N N 1 N m

def commonVectors (N m r : ℕ) (a : Grid r m) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun i => commonAlphabet N m (a i))

def fullWord {r m : ℕ} (a : Grid 4 m) (j : Grid r m) : List (Fin (m + 1)) :=
  List.ofFn a ++ List.ofFn j

theorem vectors_list_iff {N m r : ℕ} (a : Grid r m) (p : Fin r → ℕ) :
    p ∈ commonVectors N m r a ↔
      List.ofFn p ∈ meshPrimeBox N N 1 N m a := by
  simp only [commonVectors, Fintype.mem_piFinset, meshPrimeBox, commonAlphabet,
    mem_primeSlotBox_ofFn]

/-- No coordinate quotient or product deduplication: vector tuples are
in bijection with literal FULL common-alphabet list boxes. -/
theorem vectors_sum_list (N m r : ℕ) (a : Grid r m) (H : List ℕ → ℝ) :
    (∑ p ∈ commonVectors N m r a, H (List.ofFn p)) =
      ∑ ps ∈ meshPrimeBox N N 1 N m a, H ps := by
  apply Finset.sum_bij (fun p hp => List.ofFn p)
  · intro p hp
    exact (vectors_list_iff a p).mp hp
  · intro p hp q hq heq
    exact List.ofFn_injective heq
  · intro ps hps
    have hlen : ps.length = r := by
      simpa only [List.length_ofFn] using
        actualPrimeSlotBox_length (commonAlphabet N m) (List.ofFn a) ps hps
    subst r
    refine ⟨slotVector ps, ?_, ofFn_slotVector ps⟩
    apply (vectors_list_iff a _).mpr
    simpa only [ofFn_slotVector] using hps
  · intro p hp
    rfl

theorem vectors_log_cell {N m r : ℕ} (hN : 1 < N) {a : Grid r m}
    {p : Fin r → ℕ} (hp : p ∈ commonVectors N m r a) :
    actualPrimeTupleLog N p ∈ cell 0 1 m a :=
  ((mesh_box_dictionary hN 1 N a p).mp ((vectors_list_iff a p).mp hp)).2

theorem vectors_prime_carrier {N m r : ℕ} {a : Grid r m} {p : Fin r → ℕ}
    (hp : p ∈ commonVectors N m r a) (i : Fin r) :
    p i ∈ chenAdditivePrimeCarrier N := by
  have hi := (Fintype.mem_piFinset.mp hp) i
  have hd := mem_roughPrimeFinset.mp (mesh_prime_rough hi)
  exact mem_chenAdditivePrimeCarrier.mpr
    ⟨hd.1, hd.2.1, hd.2.1.coprime_iff_not_dvd.mpr hd.2.2.1⟩

/-- Original U10/U11 joint source in decreasing policy coordinates.
M is the fixed original paired region, not an arbitrary integer mask. -/
def prefixGeometry (M : Set (ℝ × ℝ)) (v : Fin 4 → ℝ) : Prop :=
  (417 / 5000 : ℝ) ≤ v 3 ∧ v 1 < (19 / 125 : ℝ) ∧
    v 0 < (59 / 250 : ℝ) ∧ StrictAnti v ∧
    (v 0 < (19 / 125 : ℝ) ∨ (v 0, v 1) ∉ M)

/-- All fields are original geometric/endpoint data, before N.  In
particular neither an actual source equality nor a gamma norm is a field. -/
structure WholeCell {n m r : ℕ} (eta : ℚ) (rho : ℝ) (M : Set (ℝ × ℝ))
    (c : CoarseGrid n) (a : Grid 4 m) (j : Grid r m) : Prop where
  tag : U1011OriginalSixteenStaticCellWinner.chosenTag
    (U1011OriginalFifteenNativeGridCells.gridBox n c) ≠ 0
  «prefix» : ∀ v ∈ cell 0 1 m a, prefixGeometry M v
  owner : cell 0 1 m a ⊆ U1011OriginalFifteenNativeGridCells.cell n c
  inner : j ∈ innerCells r 0 1 (cellEll n eta c) m
  residualLower : ∀ i, rho ≤ logPrimeMeshLo 0 1 m j i
  residualUpper : ∀ i, logPrimeMeshHi 0 1 m j i ≤ cellZeta n eta c
  markedLower : ∀ i, cellZeta n eta c ≤ logPrimeMeshLo 0 1 m a i

/-- Actual original last-pair pullback; adopting the actual P1 pairRegion
gives its original deletionMask by the existing definitional dictionary. -/
theorem whole_prefix_in_joint {n N m r : ℕ} (hN : 1 < N) {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) {p : Fin 4 → ℕ}
    (hp : p ∈ commonVectors N m 4 a) :
    pack p ∈ jointSelector N (nativeMask M N) := by
  have hv := vectors_log_cell hN hp
  obtain ⟨hA, h3H, h4D, hantiLog, hmask⟩ := h.«prefix» _ hv
  have hpos : ∀ i, 0 < p i :=
    fun i => (mem_chenAdditivePrimeCarrier.mp (vectors_prime_carrier hp i)).2.1.pos
  have hanti := (actualPrimeTupleLog_strictAnti_iff hN p hpos).mp hantiLog
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hpw (i : Fin 4) := actualPrimeTupleLog_rpow hN p hpos i
  have hA' : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ p 3 := by
    rw [← hpw 3]
    exact Real.rpow_le_rpow_of_exponent_le hn.le hA
  have h3H' : (p 1 : ℝ) < (N : ℝ) ^ (19 / 125 : ℝ) := by
    rw [← hpw 1]
    exact Real.rpow_lt_rpow_of_exponent_lt hn h3H
  have h4D' : (p 0 : ℝ) < (N : ℝ) ^ (59 / 250 : ℝ) := by
    rw [← hpw 0]
    exact Real.rpow_lt_rpow_of_exponent_lt hn h4D
  have hm : (p 0 : ℝ) < (N : ℝ) ^ (19 / 125 : ℝ) ∨
      ¬ nativeMask M N (p 1, p 0) := by
    rcases hmask with hm | hm
    · left
      rw [← hpw 0]
      exact Real.rpow_lt_rpow_of_exponent_lt hn hm
    · right
      exact hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨vectors_prime_carrier hp 3, vectors_prime_carrier hp 2⟩,
    Finset.mem_product.mpr ⟨vectors_prime_carrier hp 1, vectors_prime_carrier hp 0⟩⟩, ?_⟩
  exact ⟨hA', hanti (by decide : (2 : Fin 4) < 3),
    hanti (by decide : (1 : Fin 4) < 2), hanti (by decide : (0 : Fin 4) < 1),
    h3H', h4D', hm⟩

theorem whole_prefix_owner {n N m r : ℕ} (hN : 1 < N) {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) {p : Fin 4 → ℕ}
    (hp : p ∈ commonVectors N m 4 a) :
    U1011OriginalFifteenNativeGridCells.owner n (coordinates N (pack p)) = c := by
  apply U1011OriginalFifteenNativeGridCells.owner_eq_of_mem n
  simpa only [coordinates, slots_pack] using h.owner (vectors_log_cell hN hp)

theorem whole_prefix_actual {n N m r : ℕ} (hN : 1 < N) {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) {p : Fin 4 → ℕ}
    (hp : p ∈ commonVectors N m 4 a) :
    pack p ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (nativeMask M N) := by
  refine Finset.mem_filter.mpr ⟨whole_prefix_in_joint hN h hp, ?_⟩
  simpa only [U1011OriginalSixteenStaticNativeCompiler.tupleTag,
    U1011OriginalSixteenStaticNativeCompiler.ownerBox, whole_prefix_owner hN h hp] using h.tag

/-- A common-alphabet residual box is the ORIGINAL physical rough box;
its lower cutoff, strict upper cutoff and enumeration cap are all derived. -/
theorem whole_residual_original_box {n N m r : ℕ} (hN : 1 < N) {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) {u : Fin r → ℕ}
    (hu : u ∈ commonVectors N m r j) :
    List.ofFn u ∈ meshPrimeBox N (cellCap n N eta c) ((N : ℝ) ^ rho)
      (cellZ n N eta c) m j := by
  have hv := vectors_log_cell hN hu
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ i, 0 < u i :=
    fun i => (mem_chenAdditivePrimeCarrier.mp (vectors_prime_carrier hu i)).2.1.pos
  apply (mesh_box_dictionary hN _ _ j u).mpr
  refine ⟨?_, hv⟩
  intro i
  unfold cellCap
  rw [mem_roughPrimeFinset_iff_of_cutoff_le_cap (Nat.le_ceil _)]
  have hd := mem_chenAdditivePrimeCarrier.mp (vectors_prime_carrier hu i)
  refine ⟨hd.2.1, hd.2.1.coprime_iff_not_dvd.mp hd.2.2, ?_, ?_⟩
  · rw [← actualPrimeTupleLog_rpow hN u hpos i]
    exact Real.rpow_le_rpow_of_exponent_le hn.le
      ((h.residualLower i).trans ((mem_logPrimeMeshCell.mp hv i).1))
  · change (u i : ℝ) < (N : ℝ) ^ cellZeta n eta c
    rw [← actualPrimeTupleLog_rpow hN u hpos i]
    exact Real.rpow_lt_rpow_of_exponent_lt hn
      (((mem_logPrimeMeshCell.mp hv i).2).trans_le (h.residualUpper i))

end ImbalancedChen.P5Z.All16MarkedCommonFineSource

namespace ImbalancedChen.P5Z.ActualInnerPerLabelGamma

def multiplicity {ι : Type*} [DecidableEq ι] (word : List ι) : ℕ :=
  ∏ i ∈ word.toFinset, (word.count i).factorial

theorem multiplicity_pos {ι : Type*} [DecidableEq ι] (word : List ι) :
    0 < multiplicity word := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

/-- The manuscript coefficient with its ORIGINAL product-of-label-
factorials denominator. Defined on every integer before support tests. -/
def gamma {ι : Type*} [DecidableEq ι] (B : ι → Finset ℕ)
    (word : List ι) (d : ℕ) : ℝ :=
  (actualPrimeTupleCoefficient (actualPrimeSlotBox B word) d : ℝ) /
    (multiplicity word : ℝ)

/-- A literal three-convolution identity with ORIGINAL M1 M2 M3.
There is no slot-count factorial hidden in the scalar. -/
theorem three_group_sum_per_label {ι : Type*} [DecidableEq ι]
    (B : ι → Finset ℕ) (word1 word2 word3 : List ι) (c : ℝ) (H : ℕ → ℝ) :
    (∑ ps ∈ actualPrimeSlotBox B word1, ∑ qs ∈ actualPrimeSlotBox B word2,
      ∑ rs ∈ actualPrimeSlotBox B word3, c * H (ps.prod * qs.prod * rs.prod)) =
    ∑ a ∈ (actualPrimeSlotBox B word1).image List.prod,
      ∑ b ∈ (actualPrimeSlotBox B word2).image List.prod,
        ∑ d ∈ (actualPrimeSlotBox B word3).image List.prod,
          (c * (multiplicity word1 : ℝ) * (multiplicity word2 : ℝ) *
            (multiplicity word3 : ℝ)) * gamma B word1 a * gamma B word2 b *
              gamma B word3 d * H (a * b * d) := by
  have hM1 : (multiplicity word1 : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos word1).ne'
  have hM2 : (multiplicity word2 : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos word2).ne'
  have hM3 : (multiplicity word3 : ℝ) ≠ 0 := by exact_mod_cast (multiplicity_pos word3).ne'
  rw [actualPrimeTuple_threeGroup_sum_normalized _ _ _ 0 0 0 c H]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro d hd
  simp only [actualNormalizedPrimeTupleCoefficient, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one, gamma]
  field_simp [hM1, hM2, hM3]

end ImbalancedChen.P5Z.ActualInnerPerLabelGamma

namespace ImbalancedChen.P5Z.SameWholeAssignmentPerLabel

open ActualInnerPerLabelGamma
open ImbalancedChen.Part3.MarkedWholeBoxTensor (beta)

def support {ι : Type*} (B : ι → Finset ℕ) (word : List ι) : Finset ℕ :=
  (actualPrimeSlotBox B word).image List.prod

theorem support_rough {ι : Type*} (B : ι → Finset ℕ) (word : List ι) (w : ℝ)
    (hp : ∀ i ∈ word, ∀ p ∈ B i, Nat.Prime p)
    (hw : ∀ i ∈ word, ∀ p ∈ B i, w ≤ (p : ℝ))
    {d : ℕ} (hd : d ∈ support B word) : RoughPrimeSupportedAt w d := by
  obtain ⟨ps, hps, rfl⟩ := Finset.mem_image.mp hd
  have hprime := actualPrimeSlotBox_prime B word hp ps hps
  have hpos := List.prod_pos (fun p hp => (hprime p hp).pos)
  refine ⟨hpos.ne', ?_⟩
  intro p hp
  have hlist : p ∈ ps.prod.primeFactorsList := by
    apply List.mem_toFinset.mp
    simpa only [Nat.toFinset_factors] using hp
  have hperm := Nat.primeFactorsList_unique (rfl : ps.prod = ps.prod) hprime
  exact actualPrimeSlotBox_forall B word (fun p => w ≤ (p : ℝ)) hw ps hps p (hperm.mem_iff.mpr hlist)

def attachedSupport {ι : Type*} (B : ι → Finset ℕ) (word : List ι)
    (N cap : ℕ) (w : ℝ) : Finset ℕ :=
  smallRoughModuli (actualSmallRosserSupport N cap w) (support B word)

def attachedGamma {ι : Type*} [DecidableEq ι] (B : ι → Finset ℕ) (word : List ι)
    (N cap r : ℕ) (w L : ℝ) : ℕ → ℝ :=
  smallRoughRho (actualSmallRosserSupport N cap w) (support B word) (gamma B word)
    (beta N cap w L r) (beta N cap w L r)

theorem attached_fullq_sum {ι : Type*} [DecidableEq ι]
    (B : ι → Finset ℕ) (word : List ι) (N cap r : ℕ) (w L : ℝ)
    (hp : ∀ i ∈ word, ∀ p ∈ B i, Nat.Prime p)
    (hw : ∀ i ∈ word, ∀ p ∈ B i, w ≤ (p : ℝ)) (H : ℕ → ℝ) :
    (∑ q ∈ attachedSupport B word N cap w, attachedGamma B word N cap r w L q * H q) =
      ∑ e ∈ actualSmallRosserSupport N cap w, ∑ d ∈ support B word,
        gamma B word d * beta N cap w L r e * H (e * d) := by
  rw [attachedSupport, attachedGamma, sum_smallRoughRho_mul
    (fun e he => actualSmallRosserSupport_smallPrimeSupportedAt N cap w he)
    (fun d hd => support_rough B word w hp hw hd)]
  rw [smallRoughPairs, Finset.sum_product]
  simp only [smallRoughPairCoefficient, signAttachedCoefficient, ite_self]

end ImbalancedChen.P5Z.SameWholeAssignmentPerLabel

end
