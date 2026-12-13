import ImbalancedChen.P5ZU1011OriginalSixteenJointNativeCompiler
import ImbalancedChen.P5ZU1011V4SubcarrierUnitBudget

/-! F086 V4: exact fixed-grid geometry of the original joint Tag 0.
The union is independent of N and does not replace the original mask.
SOURCE_ONLY until strict compilation and kernel replay. -/
namespace ImbalancedChen.P5Z.U1011V4FallbackGeometry
noncomputable section
open Classical Set Filter Topology
open scoped BigOperators
open U11Integral
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenStaticNativeCompiler (tupleTag ownerBox)
open U1011OriginalSixteenJointNativeCompiler (fallbackTuples)
open U1011OriginalFifteenJointNativeRows (joint_coordinates_cube)
open ImbalancedChen.P5U1011JointOverlap
open ImbalancedChen.P5U10OriginalMean (multiplier)

def fallbackRegion (n : ℕ) : Set LogFour :=
  {v | ∃ j : Grid n,
    U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n j) = 0 ∧
    v ∈ cell n j}

theorem fallback_mem_iff_fixed_region {n N : ℕ} (hN : 1 < N)
    {E : ℕ × ℕ → Prop} {t : Four} :
    t ∈ fallbackTuples n N E ↔
      t ∈ jointSelector N E ∧ coordinates N t ∈ fallbackRegion n := by
  constructor
  · intro h
    obtain ⟨ht,hzero⟩ := Finset.mem_filter.mp h
    refine ⟨ht, owner n (coordinates N t), ?_, ?_⟩
    · exact hzero
    · exact owner_mem n (joint_coordinates_cube hN ht)
  · rintro ⟨ht,j,hzero,hcell⟩
    apply Finset.mem_filter.mpr
    refine ⟨ht,?_⟩
    change U1011OriginalSixteenStaticCellWinner.chosenTag
      (gridBox n (owner n (coordinates N t))) = 0
    rw [owner_eq_of_mem n hcell]
    exact hzero

theorem fallbackTuples_eq_fixed_region (n N : ℕ) (hN : 1 < N)
    (E : ℕ × ℕ → Prop) :
    fallbackTuples n N E =
      (jointSelector N E).filter (fun t => coordinates N t ∈ fallbackRegion n) := by
  ext t
  rw [Finset.mem_filter]
  exact fallback_mem_iff_fixed_region hN

theorem fallbackTuples_subset_joint (n N : ℕ) (E : ℕ × ℕ → Prop) :
    fallbackTuples n N E ⊆ jointSelector N E := by
  intro t ht
  exact (Finset.mem_filter.mp ht).1

theorem eventually_fallback_nonunit_payment (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ E : ℕ × ℕ → Prop,
      (∑ t ∈ fallbackTuples n N E, U11Adaptive.weight N t) ≤
        subcarrierNonunitCount N (fallbackTuples n N E) +
          ε * singularNormalization N := by
  filter_upwards [eventually_subcarrier_count_le_nonunit ε hε] with N hN n E
  exact hN E _ (fallbackTuples_subset_joint n N E)

end
end ImbalancedChen.P5Z.U1011V4FallbackGeometry
