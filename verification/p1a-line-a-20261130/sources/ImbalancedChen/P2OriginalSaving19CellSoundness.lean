import ImbalancedChen.P2OriginalSaving19RowCertificate
import ImbalancedChen.P2OriginalSaving19GateProper
import ImbalancedChen.AffinePrimeGates
import Mathlib.Data.List.Sort

/-! The original G19 affine wall, lifting separation and integral sum proofs,
once for all thirteen original cells. Only finite checked data enter the
interface; no geometric conclusion or integration estimate is assumed. -/
namespace ImbalancedChen.P2OriginalSaving19CellSoundness
open Set MeasureTheory
open scoped BigOperators
open P2OriginalSaving19Original28918 P2OriginalSaving19RowNumerics
open P2OriginalSaving19DirectRowIntegral P2OriginalSaving19SimplexMoments
open P2OriginalThirdMinorantLogDictionarySourceOnly P2OriginalSaving19SourceMeasure
open OriginalAscendingThirteenCellOwnership OriginalAscendingThirteenLiteralAffineRows
open OriginalAscendingThirteenExportOwnershipJoin
open OriginalDescendingFifteenLiteralAffineRows (evaluateCoefficients)
open P2OriginalSaving19GateProper

def evalQ (a : Fin 9 → ℚ) (v : QPoint) : ℚ := a 0 + ∑ j : Fin 8, a j.succ * v j

structure ScaledPoint where
  nums : Fin 8 → ℤ
  den : ℕ
  deriving Inhabited
structure ScaledPlane where
  nums : Fin 9 → ℤ
  den : ℕ
  deriving Inhabited

def ScaledPoint.value (p : ScaledPoint) : QPoint := fun k => (p.nums k : ℚ)/(p.den : ℚ)
def ScaledPlane.value (p : ScaledPlane) : Fin 9 → ℚ := fun k => (p.nums k : ℚ)/(p.den : ℚ)
def dot (a : ScaledPlane) (p : ScaledPoint) : ℤ :=
  a.nums 0 * (p.den : ℤ) + ∑ k : Fin 8, a.nums k.succ * p.nums k

theorem eval_eq_dot (a : ScaledPlane) (p : ScaledPoint)
    (ha : 0 < a.den) (hp : 0 < p.den) :
    evalQ a.value p.value = (dot a p : ℚ)/((a.den : ℚ)*(p.den : ℚ)) := by
  have haQ : (0 : ℚ) < a.den := by exact_mod_cast ha
  have hpQ : (0 : ℚ) < p.den := by exact_mod_cast hp
  have hsum :
      (∑ k : Fin 8, ((a.nums k.succ : ℚ)/(a.den : ℚ)) *
        ((p.nums k : ℚ)/(p.den : ℚ))) =
      (∑ k : Fin 8, (a.nums k.succ : ℚ)*(p.nums k : ℚ)) /
        ((a.den : ℚ)*(p.den : ℚ)) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold evalQ ScaledPlane.value ScaledPoint.value
  rw [hsum]
  unfold dot
  push_cast
  field_simp [ne_of_gt haQ, ne_of_gt hpQ]

theorem dot_nonneg_sound (a : ScaledPlane) (p : ScaledPoint)
    (ha : 0 < a.den) (hp : 0 < p.den) (h : 0 ≤ dot a p) :
    0 ≤ evalQ a.value p.value := by
  rw [eval_eq_dot a p ha hp]
  apply div_nonneg
  · exact_mod_cast h
  · positivity

theorem dot_le_sound (a : ScaledPlane) (p : ScaledPoint) (height : ℤ)
    (ha : 0 < a.den) (hp : 0 < p.den)
    (h : dot a p ≤ height * (a.den : ℤ) * (p.den : ℤ)) :
    evalQ a.value p.value ≤ (height : ℚ) := by
  rw [eval_eq_dot a p ha hp]
  have haQ : (0 : ℚ) < a.den := by exact_mod_cast ha
  have hpQ : (0 : ℚ) < p.den := by exact_mod_cast hp
  apply (div_le_iff₀ (mul_pos haQ hpQ)).2
  have hQ : (dot a p : ℚ) ≤ (height : ℚ) * (a.den : ℚ) * (p.den : ℚ) := by
    exact_mod_cast h
  simpa only [mul_assoc] using hQ

theorem dot_eq_sound (a : ScaledPlane) (p : ScaledPoint) (height : ℤ)
    (ha : 0 < a.den) (hp : 0 < p.den)
    (h : dot a p = height * (a.den : ℤ) * (p.den : ℤ)) :
    evalQ a.value p.value = (height : ℚ) := by
  rw [eval_eq_dot a p ha hp, h]
  have haQ : (0 : ℚ) < a.den := by exact_mod_cast ha
  have hpQ : (0 : ℚ) < p.den := by exact_mod_cast hp
  push_cast
  field_simp [ne_of_gt haQ, ne_of_gt hpQ]

theorem injective_of_sorted_values {n : ℕ} (value : Fin n → ℚ)
    (h : ((List.ofFn value).mergeSort (fun a b => decide (a ≤ b))).IsChain (· < ·)) :
    Function.Injective value := by
  apply List.nodup_ofFn.mp
  apply (List.mergeSort_perm (List.ofFn value) (fun a b => decide (a ≤ b))).nodup
  exact (List.isChain_iff_pairwise.mp h).imp (fun hab => ne_of_lt hab)

noncomputable section
private theorem eval_cast (a : Fin 9 → ℚ) (x : QPoint) :
    evaluateCoefficients a (realPoint x) = (evalQ a x : ℝ) := by
  simp [evalQ, evaluateCoefficients, realPoint]

private theorem eval_interpolate (a : Fin 9 → ℚ) (v : Fin 9 → Point) (x : Point) :
    evaluateCoefficients a (pointInterpolate v x) =
      interpolate (fun k => evaluateCoefficients a (v k)) x := by
  simp only [evaluateCoefficients, pointInterpolate_apply]
  rw [interpolate_add, interpolate_const, interpolate_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [interpolate, Finset.mul_sum, mul_assoc, mul_left_comm]

private def linearPart (a : Fin 9 → ℚ) : Point →L[ℝ] ℝ :=
  ∑ j : Fin 8, (a j.succ : ℝ) • ContinuousLinearMap.proj j

private theorem eval_eq_affine (a : Fin 9 → ℚ) (x : Point) :
    evaluateCoefficients a x = (a 0 : ℝ) + linearPart a x := by
  simp [evaluateCoefficients, linearPart]

private theorem real_vertex (v : Fin 9 → QPoint)
    (hd : (edgeOf v).det ≠ 0) (i : Fin 9) :
    P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v) i = realPoint (v i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · ext k
    simp [P2OriginalSaving19SimplexMoments.vertices, base, linear, edgeMap,
      Matrix.toLin'_apply, edgeR, edgeOf, realPoint]

def sourceWalls (c : Fin 13) : Set Point :=
  ⋃ j : Fin 97, {x | evaluateCoefficients (exportedCoefficients c j) x = 0}

theorem sourceWalls_null (c : Fin 13) : volume (sourceWalls c) = 0 := by
  apply measure_iUnion_null
  intro j
  let a := exportedCoefficients c j
  obtain ⟨k, hk⟩ := original_gate_normals_nonzero c j
  have hn : linearPart a ≠ 0 := by
    intro h
    have he := congrArg (fun L : Point →L[ℝ] ℝ => L (Pi.single k 1)) h
    have hv : linearPart a (Pi.single k 1) = (a k.succ : ℝ) := by
      simp [linearPart, Pi.single_apply]
    rw [hv] at he
    have hzero : (a k.succ : ℝ) = 0 := by simpa using he
    exact hk (by exact_mod_cast hzero)
  change volume {x | evaluateCoefficients a x = 0} = 0
  have hs : {x | evaluateCoefficients a x = 0} =
      {x | linearPart a x = -(a 0 : ℝ)} := by
    ext x
    simp only [mem_setOf_eq, eval_eq_affine]
    constructor <;> intro hx <;> linarith
  rw [hs]
  exact affinePrimeWall_volume_zero (linearPart a) hn _

theorem sourceWalls_measurable (c : Fin 13) : MeasurableSet (sourceWalls c) := by
  apply MeasurableSet.iUnion
  intro j
  apply (isClosed_eq ?_ continuous_const).measurableSet
  unfold evaluateCoefficients
  fun_prop

theorem support_off_walls_in_cell (c : Fin 13) (v : Fin 9 → QPoint)
    (hd : (edgeOf v).det ≠ 0)
    (hg : ∀ k : Fin 9, ∀ j : Fin 97, 0 ≤ evalQ (exportedCoefficients c j) (v k)) :
    support (linear v hd) (base v) \ sourceWalls c ⊆ cell c := by
  rintro x ⟨hx, hw⟩
  apply (strictExportedRows_iff_StrictRows c x).mp
  intro j
  have hge : 0 ≤ evaluateCoefficients (exportedCoefficients c j) x := by
    obtain ⟨y, hy, rfl⟩ := hx
    change 0 ≤ evaluateCoefficients (exportedCoefficients c j) (base v + linear v hd y)
    rw [← vertices_interpolate, eval_interpolate]
    unfold interpolate
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (bary_nonneg hy k)
    change 0 ≤ evaluateCoefficients (exportedCoefficients c j)
      (P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v) k)
    rw [real_vertex v hd k, eval_cast]
    exact_mod_cast hg k j
  have hne : evaluateCoefficients (exportedCoefficients c j) x ≠ 0 :=
    fun he => hw (mem_iUnion.mpr ⟨j, he⟩)
  exact lt_of_le_of_ne hge (Ne.symm hne)

private theorem lift_below_on_support (a b : Fin 9 → ℚ) (v : Fin 9 → QPoint)
    (hd : (edgeOf v).det ≠ 0)
    (h : ∀ k, evalQ a (v k) ≤ evalQ b (v k)) {x : Point}
    (hx : x ∈ support (linear v hd) (base v)) :
    evaluateCoefficients a x ≤ evaluateCoefficients b x := by
  obtain ⟨y, hy, rfl⟩ := hx
  change evaluateCoefficients a (base v + linear v hd y) ≤
    evaluateCoefficients b (base v + linear v hd y)
  rw [← vertices_interpolate, eval_interpolate, eval_interpolate]
  unfold interpolate
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (bary_nonneg hy k)
  change evaluateCoefficients a (P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v) k) ≤
    evaluateCoefficients b (P2OriginalSaving19SimplexMoments.vertices (linear v hd) (base v) k)
  rw [real_vertex v hd k, eval_cast, eval_cast]
  exact_mod_cast h k

private theorem eval_sub (a b : Fin 9 → ℚ) (x : Point) :
    evaluateCoefficients (a - b) x = evaluateCoefficients a x - evaluateCoefficients b x := by
  simp [evaluateCoefficients, sub_mul, Finset.sum_sub_distrib]
  ring

private theorem affine_zero_volume (a : Fin 9 → ℚ)
    (h : ∃ x : Point, evaluateCoefficients a x ≠ 0) :
    volume {x | evaluateCoefficients a x = 0} = 0 := by
  by_cases hL : linearPart a = 0
  · obtain ⟨x, hx⟩ := h
    have hc : (a 0 : ℝ) ≠ 0 := by simpa [eval_eq_affine, hL] using hx
    have he : {x : Point | evaluateCoefficients a x = 0} = ∅ := by
      ext y
      simp [eval_eq_affine, hL, hc]
    rw [he, measure_empty]
  · have he : {x | evaluateCoefficients a x = 0} = {x | linearPart a x = -(a 0 : ℝ)} := by
      ext x
      simp only [Set.mem_setOf_eq, eval_eq_affine]
      constructor <;> intro hx <;> linarith
    rw [he]
    exact affinePrimeWall_volume_zero (linearPart a) hL _


/-- Original supporting-plane certificate on an arbitrary finite original
vertex bank and ordered original simplex rows. -/
theorem within_cell_null_overlap {n m : ℕ}
    (bank : Fin n → QPoint) (ids : Fin m → Fin 9 → Fin n)
    (planes : Fin m → Fin 9 → ℚ) (height : Fin n → ℤ) (testPoint : QPoint)
    (hAll : ∀ r i, evalQ (planes r) (bank i) ≤ (height i : ℚ))
    (hOwn : ∀ r k, evalQ (planes r) (bank (ids r k)) = (height (ids r k) : ℚ))
    (hDistinct : Function.Injective (fun r => evalQ (planes r) testPoint))
    (r s : Fin m) (hrs : r ≠ s)
    (hr : (edgeOf (fun k => bank (ids r k))).det ≠ 0)
    (hs : (edgeOf (fun k => bank (ids s k))).det ≠ 0) :
    volume (support (linear (fun k => bank (ids r k)) hr) (base (fun k => bank (ids r k))) ∩
      support (linear (fun k => bank (ids s k)) hs) (base (fun k => bank (ids s k)))) = 0 := by
  have hdiff : ∃ x : Point, evaluateCoefficients (planes r - planes s) x ≠ 0 := by
    refine ⟨realPoint testPoint, ?_⟩
    rw [eval_sub, eval_cast, eval_cast, sub_ne_zero]
    have he : evalQ (planes r) testPoint ≠ evalQ (planes s) testPoint := fun e => hrs (hDistinct e)
    exact_mod_cast he
  apply measure_mono_null _ (affine_zero_volume (planes r - planes s) hdiff)
  rintro x ⟨hx, hy⟩
  change evaluateCoefficients (planes r - planes s) x = 0
  rw [eval_sub]
  apply sub_eq_zero.mpr
  apply le_antisymm
  · apply lift_below_on_support (planes r) (planes s) _ hs _ hy
    intro k
    rw [hOwn s k]
    exact hAll r (ids s k)
  · apply lift_below_on_support (planes s) (planes r) _ hr _ hx
    intro k
    rw [hOwn r k]
    exact hAll s (ids r k)
section
variable {m : ℕ} (c : Fin 13)
variable (S : Fin m → Set Point)
def overlapSet : Set Point :=
  ⋃ i : Fin m, ⋃ j : Fin m, if i = j then ∅ else S i ∩ S j
def exceptionalSet : Set Point := sourceWalls c ∪ overlapSet S
def legalSupport (r : Fin m) : Set Point := S r \ exceptionalSet c S

private theorem overlap_null (hNull : ∀ r s, r ≠ s → volume (S r ∩ S s) = 0) : volume (overlapSet S) = 0 := by
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro j
  by_cases h : i = j
  · simp [h]
  · simp only [if_neg h]
    exact hNull i j h
private theorem exceptional_null (hNull : ∀ r s, r ≠ s → volume (S r ∩ S s) = 0) : volume (exceptionalSet c S) = 0 :=
  measure_union_null (sourceWalls_null c) (overlap_null S hNull)
private theorem exceptional_meas (hMeas : ∀ r, MeasurableSet (S r)) : MeasurableSet (exceptionalSet c S) := by
  apply MeasurableSet.union (sourceWalls_measurable c)
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  by_cases h : i = j
  · simp [h]
  · simp only [if_neg h]
    exact (hMeas i).inter (hMeas j)
private theorem legal_meas (hMeas : ∀ r, MeasurableSet (S r)) (r : Fin m) : MeasurableSet (legalSupport c S r) :=
  (hMeas r).diff (exceptional_meas c S hMeas)
private theorem legal_subset (hSub : ∀ r, S r \ sourceWalls c ⊆ cell c) (r : Fin m) : legalSupport c S r ⊆ cell c := by
  rintro x ⟨hx, he⟩
  exact hSub r ⟨hx, fun hw => he (Or.inl hw)⟩
private theorem legal_integrable (hSub : ∀ r, S r \ sourceWalls c ⊆ cell c) (r : Fin m) :
    IntegrableOn conservativeDensity (legalSupport c S r) :=
  (cell_density_integrable c).mono_set (legal_subset c S hSub r)
private theorem legal_pairwise :
    Pairwise (fun i j : Fin m => Disjoint (legalSupport c S i) (legalSupport c S j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨hi, he⟩ ⟨hj, _⟩
  apply he
  right
  apply mem_iUnion.mpr
  refine ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
  rw [if_neg hij]
  change x ∈ S i ∧ x ∈ S j
  exact ⟨hi, hj⟩
private theorem legal_integral (hNull : ∀ r s, r ≠ s → volume (S r ∩ S s) = 0) (r : Fin m) :
    (∫ x in legalSupport c S r, conservativeDensity x) =
      ∫ x in S r, conservativeDensity x := by
  apply setIntegral_congr_set
  have he : ∀ᵐ x : Point ∂volume, x ∉ exceptionalSet c S := by
    rw [ae_iff]
    have hs : {x : Point | ¬ x ∉ exceptionalSet c S} = exceptionalSet c S := by
      ext x
      simp
    rw [hs]
    exact exceptional_null c S hNull
  filter_upwards [he] with x hx
  apply propext
  change (x ∈ S r ∧ x ∉ exceptionalSet c S) ↔ x ∈ S r
  exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
/-- Finite integral aggregation on the original source cell, with the
three premises supplied by actual row support and lifting certificates. -/
theorem integral_sum_le_cell (hMeas : ∀ r, MeasurableSet (S r)) (hSub : ∀ r, S r \ sourceWalls c ⊆ cell c) (hNull : ∀ r s, r ≠ s → volume (S r ∩ S s) = 0) :
    (∑ r : Fin m, ∫ x in S r, conservativeDensity x) ≤
      ∫ x in cell c, conservativeDensity x := by
  have he : (∫ x in ⋃ r : Fin m, legalSupport c S r, conservativeDensity x) =
      ∑ r : Fin m, ∫ x in S r, conservativeDensity x := by
    rw [integral_iUnion_fintype (legal_meas c S hMeas)
      (legal_pairwise c S) (legal_integrable c S hSub)]
    exact Finset.sum_congr rfl (fun r _ => legal_integral c S hNull r)
  rw [← he]
  apply setIntegral_mono_set (cell_density_integrable c)
  · filter_upwards [ae_restrict_mem (cell_measurable c)] with x hx
    exact cell_density_nonneg hx
  · exact Filter.Eventually.of_forall (by
      intro x hx
      obtain ⟨r, hr⟩ := mem_iUnion.mp hx
      exact legal_subset c S hSub r hr)
end

/-- Generic original cell endpoint. Every premise is a previously checked
finite original certificate or its established soundness conclusion. -/
theorem original_cell_endpoint {n m : ℕ} (c : Fin 13)
    (bank : Fin n → QPoint) (ids : Fin m → Fin 9 → Fin n)
    (hd : ∀ r, (edgeOf (fun k => bank (ids r k))).det ≠ 0)
    (hg : ∀ i j, 0 ≤ evalQ (exportedCoefficients c j) (bank i))
    (planes : Fin m → Fin 9 → ℚ) (height : Fin n → ℤ) (testPoint : QPoint)
    (hAll : ∀ r i, evalQ (planes r) (bank i) ≤ (height i : ℚ))
    (hOwn : ∀ r k, evalQ (planes r) (bank (ids r k)) = (height (ids r k) : ℚ))
    (hDistinct : Function.Injective (fun r => evalQ (planes r) testPoint))
    (q : Fin m → ℤ)
    (hFloor : ∀ r, (q r : ℝ)/(2 : ℝ)^96 ≤
      ∫ x in support (linear (fun k => bank (ids r k)) (hd r))
        (base (fun k => bank (ids r k))), conservativeDensity x) :
    ((∑ r, q r : ℤ) : ℝ)/(2 : ℝ)^96 ≤ ∫ x in cell c, conservativeDensity x := by
  let S (r : Fin m) : Set Point :=
    support (linear (fun k => bank (ids r k)) (hd r)) (base (fun k => bank (ids r k)))
  have hs := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin m))) => hFloor r)
  rw [← Finset.sum_div, ← Int.cast_sum] at hs
  exact hs.trans (integral_sum_le_cell c S
    (fun r => support_measurable _ _)
    (fun r => support_off_walls_in_cell c _ (hd r) (fun k j => hg (ids r k) j))
    (fun r s h => within_cell_null_overlap bank ids planes height testPoint hAll hOwn hDistinct r s h (hd r) (hd s)))

#print axioms eval_eq_dot
#print axioms dot_nonneg_sound
#print axioms dot_le_sound
#print axioms dot_eq_sound
#print axioms injective_of_sorted_values
#print axioms support_off_walls_in_cell
#print axioms within_cell_null_overlap
#print axioms original_cell_endpoint
end
end ImbalancedChen.P2OriginalSaving19CellSoundness
