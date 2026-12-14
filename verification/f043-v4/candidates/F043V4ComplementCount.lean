import ImbalancedChen.F043V4SkeletonProfile

/-!
F043.11.rev1. SOURCE CANDIDATE.
Count the complement owner bank using an actual nonzero geometric
witness in the original rectangle. All rectangle points, even those
with zero profile, fit the same complete-product bound. No deletion
at a separated Fourier mode and no analytical estimate.
-/
namespace ImbalancedChen.P5Z.F043V4ComplementCount
noncomputable section
open Classical
open scoped BigOperators
open ImbalancedChen
open HBRightClosedDyadicRoles (Block owner bank owner_mem_bank bank_card)
open OrderedFactorTupleRectangleReindex
open ActualHBDyadicProductWindow (owns_bounds)
open ActualHBPostModulusLogCutoff (completeProduct)
open P4BOriginalHighRankComplementBlocks (complement)
open ActualAllRankOccurrenceFourierBridge
open AdmissibleAllRankIntegerGeometricFamily
open F043V4AtlasRowDictionary (live_ambient_upper)

/-- Coordinatewise comparison of two actual points in the same
right-closed rectangle, including the separate unit coordinate. -/
theorem rectangle_product_compare {t : ℕ} (bs : Fin t → Block)
    {y z : Fin t → ℕ} (hy : y∈rectangle bs) (hz : z∈rectangle bs) :
    completeProduct z≤2^t*completeProduct y := by
  have h : ∀ j : Fin t,z j≤2*y j := by
    intro j
    have hyj := owns_bounds ((mem_rectangle bs y).mp hy j)
    have hzj := owns_bounds ((mem_rectangle bs z).mp hz j)
    omega
  unfold completeProduct
  calc
    _ ≤ ∏ j : Fin t,2*y j := Finset.prod_le_prod
      (fun j _ => Nat.zero_le (z j)) (fun j _ => h j)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem complement_pos_le_product {t : ℕ} (bs : Fin t → Block)
    (i : Fin t) {z : Fin t → ℕ} (hz : z∈rectangle bs) :
    0<complement i z ∧ complement i z≤completeProduct z := by
  have hp : ∀ j,0<z j := fun j => owns_pos ((mem_rectangle bs z).mp hz j)
  have hc : 0<complement i z := Finset.prod_pos (fun j _ => hp j)
  have heq : completeProduct z=z i*complement i z :=
    (Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i)).symm
  refine ⟨hc,?_⟩
  rw [heq]
  simpa only [one_mul] using Nat.mul_le_mul_right (complement i z) (hp i)

def uniformCap (K N : ℕ) (C0 : ℝ) : ℕ :=
  2^(6*K)*⌈C0*(N:ℝ)⌉₊

/-- The cap is fixed from the original family upper constant and rank,
not from the complementary coefficient or a retained frequency. -/
theorem live_rectangle_owner_subset {kStar t K : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (i : Fin t) (ht : t≤6*K)
    (hlive : ∃ y∈rectangle bs,integerChartWeight F N k own R trim y≠0) :
    (rectangle bs).image (fun z => owner (complement i z)) ⊆
      bank (uniformCap K N F.upper) := by
  obtain ⟨y,hy,hw⟩ := hlive
  have hyup := live_ambient_upper F N k own R trim y hw
  have hycap : completeProduct y≤⌈F.upper*(N:ℝ)⌉₊ :=
    Nat.le_ceil.mpr hyup
  intro C hC
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨hp,hc⟩ := complement_pos_le_product bs i hz
  apply owner_mem_bank hp
  calc
    _ ≤ completeProduct z := hc
    _ ≤ 2^t*completeProduct y := rectangle_product_compare bs hy hz
    _ ≤ uniformCap K N F.upper := by
      unfold uniformCap
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0<2) ht) hycap

/-- Explicit logarithmic cardinal bound from the actual right-closed
owner bank. No artificial enumeration of complementary tuples. -/
theorem live_rectangle_owner_card {kStar t K : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (i : Fin t) (ht : t≤6*K)
    (hlive : ∃ y∈rectangle bs,integerChartWeight F N k own R trim y≠0) :
    ((rectangle bs).image (fun z => owner (complement i z))).card≤
      Nat.log2 (uniformCap K N F.upper-1)+2 := by
  rw [←bank_card]
  exact Finset.card_le_card
    (live_rectangle_owner_subset F N k own R trim bs i ht hlive)

#print axioms rectangle_product_compare
#print axioms complement_pos_le_product
#print axioms live_rectangle_owner_subset
#print axioms live_rectangle_owner_card
end
end ImbalancedChen.P5Z.F043V4ComplementCount
