import ImbalancedChen.P2OriginalSaving19Direct00AllRows

/-! F032 G19: original cell 00 actual summed integral. The 56 exact row
floors, original gate walls and pairwise null overlap are all instantiated
by the verified original data. No coverage equality is needed for a lower
bound; only disjointness modulo null sets and inclusion in the original cell. -/
namespace ImbalancedChen.P2OriginalSaving19Direct00CellIntegral
open Set MeasureTheory
open scoped BigOperators
open P2OriginalSaving19Direct00AllRows P2OriginalSaving19Direct00CellGate
open P2OriginalSaving19Direct00Overlap P2OriginalSaving19Direct00VertexBank
open P2OriginalSaving19DirectRowIntegral P2OriginalSaving19SimplexMoments
open P2OriginalThirdMinorantLogDictionarySourceOnly P2OriginalSaving19SourceMeasure
open OriginalAscendingThirteenCellOwnership
open OriginalAscendingThirteenLiteralAffineRows
open OriginalDescendingFifteenLiteralAffineRows (evaluateCoefficients)
noncomputable section

private theorem support_meas (r : Fin 56) : MeasurableSet (originalSupport r) :=
  support_measurable _ _

def overlapSet : Set Point :=
  ⋃ i : Fin 56, ⋃ j : Fin 56,
    if i = j then ∅ else originalSupport i ∩ originalSupport j

def exceptionalSet : Set Point := sourceWalls ∪ overlapSet

def legalSupport (r : Fin 56) : Set Point := originalSupport r \ exceptionalSet

private theorem overlap_null : volume overlapSet = 0 := by
  apply measure_iUnion_null
  intro i
  apply measure_iUnion_null
  intro j
  by_cases h : i = j
  · simp [h]
  · simp only [if_neg h]
    exact within_cell_null_overlap i j h (all_nondegenerate i) (all_nondegenerate j)

private theorem exceptional_null : volume exceptionalSet = 0 :=
  measure_union_null sourceWalls_null overlap_null

private theorem exceptional_meas : MeasurableSet exceptionalSet := by
  apply MeasurableSet.union
  · apply MeasurableSet.iUnion
    intro j
    apply (isClosed_eq ?_ continuous_const).measurableSet
    unfold evaluateCoefficients
    fun_prop
  · apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro j
    by_cases h : i = j
    · simp [h]
    · simp only [if_neg h]
      exact (support_meas i).inter (support_meas j)

private theorem legal_meas (r : Fin 56) : MeasurableSet (legalSupport r) :=
  (support_meas r).diff exceptional_meas

private theorem legal_subset (r : Fin 56) : legalSupport r ⊆ cell (0 : Fin 13) := by
  rintro x ⟨hx, he⟩
  exact support_off_walls_in_cell r (all_nondegenerate r) ⟨hx, fun hw => he (Or.inl hw)⟩

private theorem legal_integrable (r : Fin 56) :
    IntegrableOn conservativeDensity (legalSupport r) :=
  (cell_density_integrable 0).mono_set (legal_subset r)

private theorem legal_pairwise :
    Pairwise (fun i j : Fin 56 => Disjoint (legalSupport i) (legalSupport j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨hi, he⟩ ⟨hj, _⟩
  apply he
  right
  apply mem_iUnion.mpr
  refine ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
  rw [if_neg hij]
  change x ∈ originalSupport i ∧ x ∈ originalSupport j
  exact ⟨hi, hj⟩

private theorem legal_integral (r : Fin 56) :
    (∫ x in legalSupport r, conservativeDensity x) =
      ∫ x in originalSupport r, conservativeDensity x := by
  apply setIntegral_congr_set
  have he : ∀ᵐ x : Point ∂volume, x ∉ exceptionalSet := by
    rw [ae_iff]
    have hs : {x : Point | ¬ x ∉ exceptionalSet} = exceptionalSet := by
      ext x
      simp
    rw [hs]
    exact exceptional_null
  filter_upwards [he] with x hx
  apply propext
  change (x ∈ originalSupport r ∧ x ∉ exceptionalSet) ↔ x ∈ originalSupport r
  exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩

def legalUnion : Set Point := ⋃ r : Fin 56, legalSupport r

private theorem legalUnion_subset : legalUnion ⊆ cell (0 : Fin 13) := by
  intro x hx
  obtain ⟨r, hr⟩ := mem_iUnion.mp hx
  exact legal_subset r hr

theorem original_integral_sum_le_cell :
    (∑ r : Fin 56, ∫ x in originalSupport r, conservativeDensity x) ≤
      ∫ x in cell (0 : Fin 13), conservativeDensity x := by
  have he : (∫ x in legalUnion, conservativeDensity x) =
      ∑ r : Fin 56, ∫ x in originalSupport r, conservativeDensity x := by
    rw [legalUnion, integral_iUnion_fintype legal_meas legal_pairwise legal_integrable]
    exact Finset.sum_congr rfl (fun r _ => legal_integral r)
  rw [← he]
  apply setIntegral_mono_set (cell_density_integrable 0)
  · filter_upwards [ae_restrict_mem (cell_measurable 0)] with x hx
    exact cell_density_nonneg hx
  · exact Filter.Eventually.of_forall legalUnion_subset

/-- The exact original Q96 endpoint for cell 00 is a lower bound on its
actual original integral; no arbitrary row family or ownership hypothesis. -/
theorem original_cell00_endpoint :
    (1055527309463438251 : ℝ) / (2 : ℝ)^96 ≤
      ∫ x in cell (0 : Fin 13), conservativeDensity x := by
  have hs : (∑ r : Fin 56, (savedQ96 r : ℝ) / (2 : ℝ)^96) ≤
      ∑ r : Fin 56, ∫ x in originalSupport r, conservativeDensity x :=
    Finset.sum_le_sum (fun r _ => all_saved_floor_le_integral r)
  rw [← Finset.sum_div, ← Int.cast_sum, exact_saved_total] at hs
  exact hs.trans original_integral_sum_le_cell

#print axioms original_integral_sum_le_cell
#print axioms original_cell00_endpoint
end
end ImbalancedChen.P2OriginalSaving19Direct00CellIntegral
