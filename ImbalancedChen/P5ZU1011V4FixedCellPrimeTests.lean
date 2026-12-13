import ImbalancedChen.P5ZU1011OriginalFifteenNativeGridCells
import ImbalancedChen.P5ZU1011OriginalSixteenU10Geometry
import ImbalancedChen.P5ZU1011OriginalPairedRowPrimeTests

/-! F086 V4: fixed original mesh cells, with the two ORIGINAL support
bands and exact paired deletion rows. These are single-cell PNT suppliers,
not yet the reassembled switched mass or a PP licence.
SOURCE_ONLY until strict compilation and kernel replay. -/
namespace ImbalancedChen.P5Z.U1011V4FixedCellPrimeTests
noncomputable section
open Set MeasureTheory Filter Topology Classical
open scoped BigOperators
open U11Integral U11Canonical
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenEligibilityState U1011OriginalSixteenMixedGatePrimeTests

def meshGates (n : ℕ) (j : Grid n) : Fin 4 × Bool → MixedGate
  | (i, false) => ⟨-ContinuousLinearMap.proj i,
      -logPrimeMeshLo (lower : ℝ) (upper : ℝ) n j i, false⟩
  | (i, true) => ⟨ContinuousLinearMap.proj i,
      logPrimeMeshHi (lower : ℝ) (upper : ℝ) n j i, true⟩

theorem cell_eq_mixed (n : ℕ) (j : Grid n) :
    cell n j = mixedRegion (meshGates n j) := by
  ext v
  rw [cell, mem_logPrimeMeshCell]
  constructor
  · intro h k
    rcases k with ⟨i,b⟩
    cases b
    · simpa only [meshGates, MixedGate.Holds, Bool.false_eq_true, if_false,
        neg_apply, ContinuousLinearMap.proj_apply, neg_le_neg_iff] using (h i).1
    · simpa only [meshGates, MixedGate.Holds, if_true, ContinuousLinearMap.proj_apply] using (h i).2
  · intro h i
    constructor
    · simpa only [meshGates, MixedGate.Holds, Bool.false_eq_true, if_false,
        neg_apply, ContinuousLinearMap.proj_apply, neg_le_neg_iff] using h (i,false)
    · simpa only [meshGates, MixedGate.Holds, if_true, ContinuousLinearMap.proj_apply] using h (i,true)

def combineGates {ι κ : Type*} (g : ι → MixedGate) (h : κ → MixedGate) :
    ι ⊕ κ → MixedGate
  | .inl i => g i
  | .inr k => h k

theorem mixedRegion_combine {ι κ : Type*} (g : ι → MixedGate) (h : κ → MixedGate) :
    mixedRegion (combineGates g h) = mixedRegion g ∩ mixedRegion h := by
  ext v
  constructor
  · intro hv
    exact ⟨fun i => hv (.inl i),fun k => hv (.inr k)⟩
  · intro h
    rintro (i|k)
    · exact h.1 i
    · exact h.2 k

def boxTest (D : Set LogFour) (f : LogFour → ℝ) (N : ℕ) : ℝ :=
  actualPrimeBoxTestSum N (fun _ : Fin 4 => (417/5000 : ℝ))
    (fun _ => (59/250 : ℝ)) (D.indicator f)

private theorem cube_eq_literal : cube = logPrimeBox (fun _ : Fin 4 => (417/5000 : ℝ))
    (fun _ => (59/250 : ℝ)) := by
  norm_num [cube, U1011OriginalFifteenNativeGridCells.lower,
    U1011OriginalFifteenNativeGridCells.upper]

def boxIntegral (D : Set LogFour) (f : LogFour → ℝ) : ℝ :=
  ∫ v in cube ∩ D, f v * ∏ i, 1 / v i

theorem tendsto_low_cell (n : ℕ) (j : Grid n) (f : LogFour → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 4 => Icc (417/5000 : ℝ) (59/250 : ℝ)))) :
    Tendsto (boxTest (U1011OriginalSixteenU10Geometry.domain10 ∩ cell n j) f)
      atTop (𝓝 (boxIntegral (U1011OriginalSixteenU10Geometry.domain10 ∩ cell n j) f)) := by
  rw [U1011OriginalSixteenU10Geometry.domain10_eq_mixed,cell_eq_mixed,← mixedRegion_combine]
  simpa only [boxTest, boxIntegral, cube_eq_literal] using
    tendsto_actualPrimeBox_mixedRegion _ f hf

theorem high_domain_eq_mixed :
    originalDomain ∅ = mixedRegion U1011OriginalSixteenCommonStatePrimeTest.supportGates := by
  ext v
  exact (U1011OriginalSixteenCommonStatePrimeTest.supportGates_dictionary v).symm

theorem tendsto_high_cell (n : ℕ) (j : Grid n) (f : LogFour → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 4 => Icc (417/5000 : ℝ) (59/250 : ℝ)))) :
    Tendsto (boxTest (originalDomain ∅ ∩ cell n j) f)
      atTop (𝓝 (boxIntegral (originalDomain ∅ ∩ cell n j) f)) := by
  rw [high_domain_eq_mixed,cell_eq_mixed,← mixedRegion_combine]
  simpa only [boxTest, boxIntegral, cube_eq_literal] using
    tendsto_actualPrimeBox_mixedRegion _ f hf

theorem tendsto_high_cell_deleted_row (n : ℕ) (j : Grid n)
    (r : U1011OriginalPairedRowPrimeTests.Row) (f : LogFour → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 4 => Icc (417/5000 : ℝ) (59/250 : ℝ)))) :
    Tendsto (boxTest ((originalDomain ∅ ∩ cell n j) ∩
      U1011OriginalPairedRowPrimeTests.rowRegion r) f) atTop
      (𝓝 (boxIntegral ((originalDomain ∅ ∩ cell n j) ∩
        U1011OriginalPairedRowPrimeTests.rowRegion r) f)) := by
  rw [high_domain_eq_mixed,cell_eq_mixed,
    U1011OriginalPairedRowPrimeTests.rowRegion_eq_mixed,
    ← mixedRegion_combine,← mixedRegion_combine]
  simpa only [boxTest, boxIntegral, cube_eq_literal] using
    tendsto_actualPrimeBox_mixedRegion _ f hf

end
end ImbalancedChen.P5Z.U1011V4FixedCellPrimeTests
