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

def meshGates (n : ℕ) (j : Grid n) : Fin 4 × Bool → MixedGate :=
  fun i => if i.2 then
    ⟨ContinuousLinearMap.proj i.1,logPrimeMeshHi (lower : ℝ) (upper : ℝ) n j i.1,true⟩
  else
    ⟨-ContinuousLinearMap.proj i.1,-logPrimeMeshLo (lower : ℝ) (upper : ℝ) n j i.1,false⟩

theorem cell_eq_mixed (n : ℕ) (j : Grid n) :
    cell n j = mixedRegion (meshGates n j) := by
  ext v
  change v ∈ logPrimeMeshCell (lower : ℝ) (upper : ℝ) n j ↔ _
  rw [mem_logPrimeMeshCell]
  constructor
  · intro h i
    rcases i with ⟨i,b⟩
    cases b
    · simpa [meshGates,MixedGate.Holds] using (h i).1
    · simpa [meshGates,MixedGate.Holds] using (h i).2
  · intro h i
    exact ⟨by simpa [meshGates,MixedGate.Holds] using h (i,false),
      by simpa [meshGates,MixedGate.Holds] using h (i,true)⟩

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
  · rintro ⟨hg,hh⟩ (i|k)
    · exact hg i
    · exact hh k

def boxTest (D : Set LogFour) (f : LogFour → ℝ) (N : ℕ) : ℝ :=
  actualPrimeBoxTestSum N (fun _ : Fin 4 => (417/5000 : ℝ))
    (fun _ => (59/250 : ℝ)) (D.indicator f)

def boxIntegral (D : Set LogFour) (f : LogFour → ℝ) : ℝ :=
  ∫ v in cube ∩ D, f v * ∏ i, 1 / v i

theorem tendsto_low_cell (n : ℕ) (j : Grid n) (f : LogFour → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 4 => Icc (417/5000 : ℝ) (59/250 : ℝ)))) :
    Tendsto (boxTest (U1011OriginalSixteenU10Geometry.domain10 ∩ cell n j) f)
      atTop (𝓝 (boxIntegral (U1011OriginalSixteenU10Geometry.domain10 ∩ cell n j) f)) := by
  rw [U1011OriginalSixteenU10Geometry.domain10_eq_mixed,cell_eq_mixed,← mixedRegion_combine]
  exact tendsto_actualPrimeBox_mixedRegion _ f hf

theorem high_domain_eq_mixed :
    originalDomain ∅ = mixedRegion U1011OriginalSixteenCommonStatePrimeTest.supportGates := by
  ext v
  exact (U1011OriginalSixteenCommonStatePrimeTest.supportGates_dictionary v).symm

theorem tendsto_high_cell (n : ℕ) (j : Grid n) (f : LogFour → ℝ)
    (hf : ContinuousOn f (univ.pi (fun _ : Fin 4 => Icc (417/5000 : ℝ) (59/250 : ℝ)))) :
    Tendsto (boxTest (originalDomain ∅ ∩ cell n j) f)
      atTop (𝓝 (boxIntegral (originalDomain ∅ ∩ cell n j) f)) := by
  rw [high_domain_eq_mixed,cell_eq_mixed,← mixedRegion_combine]
  exact tendsto_actualPrimeBox_mixedRegion _ f hf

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
  exact tendsto_actualPrimeBox_mixedRegion _ f hf

end
end ImbalancedChen.P5Z.U1011V4FixedCellPrimeTests
