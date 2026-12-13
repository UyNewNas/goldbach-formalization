import ImbalancedChen.P5ZU1011V4FixedCellPrimeTests
import ImbalancedChen.P5ZU1011OriginalPairedFixedMaskHarmonic
import ImbalancedChen.P5ZU1011OriginalSixteenStaticCellWinner

/-! F086 V4: finite reassembly of the SAME fixed Tag0 cells and original
high-band deletion rows. Limits are for a fixed mesh and row family.
SOURCE_ONLY until strict compilation and kernel replay. -/
namespace ImbalancedChen.P5Z.U1011V4FixedCellPrimeTests
noncomputable section
open Set MeasureTheory Filter Topology Classical
open scoped BigOperators
open U11Integral U11Canonical
open U1011OriginalFifteenNativeGridCells
open U1011OriginalPairedFixedMaskHarmonic
open U1011OriginalPairedRowPrimeTests (Row rowRegion)

def tagZeroCells (n : ℕ) : Finset (Grid n) :=
  Finset.univ.filter (fun j => U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n j) = 0)

def lowCell (n : ℕ) (j : Grid n) : Set LogFour :=
  U1011OriginalSixteenU10Geometry.domain10 ∩ cell n j

def highCell (n : ℕ) (j : Grid n) : Set LogFour :=
  originalDomain ∅ ∩ cell n j

def deletedCell (n : ℕ) (j : Grid n) (r : Row) : Set LogFour :=
  highCell n j ∩ rowRegion r

def retainedCell (n : ℕ) (j : Grid n) (S : Finset Row) : Set LogFour :=
  keptDomain S ∩ cell n j

theorem highCell_indicator_split (n : ℕ) (j : Grid n) (S : Finset Row)
    (f : LogFour → ℝ) (v : LogFour) :
    (highCell n j).indicator f v =
      (retainedCell n j S).indicator f v +
        ∑ r ∈ S, (deletedCell n j r).indicator f v := by
  by_cases hc : v ∈ cell n j
  · have h := kept_indicator_split S f v
    simpa [highCell,retainedCell,deletedCell,domain,rowDomain,hc,
      Set.indicator_apply] using h
  · simp [highCell,retainedCell,deletedCell,hc,Set.indicator_apply]

theorem highCell_test_split (n : ℕ) (j : Grid n) (S : Finset Row)
    (f : LogFour → ℝ) (N : ℕ) :
    boxTest (retainedCell n j S) f N =
      boxTest (highCell n j) f N -
        ∑ r ∈ S, boxTest (deletedCell n j r) f N := by
  have h : boxTest (highCell n j) f N =
      boxTest (retainedCell n j S) f N +
        ∑ r ∈ S, boxTest (deletedCell n j r) f N := by
    unfold boxTest actualPrimeBoxTestSum
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.mul_sum,← mul_add,← highCell_indicator_split]
  linarith only [h]

def retainedCellIntegral (n : ℕ) (j : Grid n) (S : Finset Row)
    (f : LogFour → ℝ) : ℝ :=
  boxIntegral (highCell n j) f - ∑ r ∈ S, boxIntegral (deletedCell n j r) f

theorem tendsto_retained_cell (n : ℕ) (j : Grid n) (S : Finset Row)
    (f : LogFour → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 4 => Icc (417/5000 : ℝ) (59/250 : ℝ)))) :
    Tendsto (boxTest (retainedCell n j S) f) atTop
      (𝓝 (retainedCellIntegral n j S f)) := by
  have hrows := tendsto_finsetSum S
    (fun r _ => tendsto_high_cell_deleted_row n j r f hf)
  have ht := (tendsto_high_cell n j f hf).sub hrows
  have heq : boxTest (retainedCell n j S) f =
      fun N => boxTest (highCell n j) f N -
        ∑ r ∈ S, boxTest (deletedCell n j r) f N := by
    funext N
    exact highCell_test_split n j S f N
  rw [heq]
  exact ht

def tagZeroBoxMean (n : ℕ) (S : Finset Row) (f : LogFour → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ tagZeroCells n,
    (boxTest (lowCell n j) f N + boxTest (retainedCell n j S) f N)

def tagZeroBoxIntegral (n : ℕ) (S : Finset Row) (f : LogFour → ℝ) : ℝ :=
  ∑ j ∈ tagZeroCells n,
    (boxIntegral (lowCell n j) f + retainedCellIntegral n j S f)

theorem tendsto_tagZeroBoxMean (n : ℕ) (S : Finset Row) (f : LogFour → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 4 => Icc (417/5000 : ℝ) (59/250 : ℝ)))) :
    Tendsto (tagZeroBoxMean n S f) atTop (𝓝 (tagZeroBoxIntegral n S f)) := by
  unfold tagZeroBoxMean tagZeroBoxIntegral
  exact tendsto_finsetSum (tagZeroCells n) (fun j _ =>
    (tendsto_low_cell n j f hf).add (tendsto_retained_cell n j S f hf))

end
end ImbalancedChen.P5Z.U1011V4FixedCellPrimeTests
