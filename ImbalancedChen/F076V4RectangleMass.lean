import ImbalancedChen.F076V4BoxEnvelope
import ImbalancedChen.F076V4UniformMesh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! F076.mass.domain: literal ordered prime tuples on the fixed
half-open product cells, their Mertens limit and the corresponding
product of actual one-dimensional logarithmic integrals. -/
namespace ImbalancedChen.F076V4RectangleMass
open Filter Topology
open F076V4ProductMesh F076V4BoxEnvelope F076V4UniformMesh
open MathlibNt.SieveTheory.MertensTheorem
open scoped BigOperators
noncomputable section

def cellPrimes (N : ℕ) (a h : ℝ) (j : ℕ) : Finset ℕ :=
  primeInterval N (lower a h j) (upper a h j)

def boxPrimes {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (N : ℕ) (a h : ℝ) (j : I → Fin n) : Finset (I → ℕ) :=
  Fintype.piFinset fun i => cellPrimes N a h (j i).val

def tupleWeight {I : Type*} [Fintype I] (p : I → ℕ) : ℝ :=
  ∏ i,1/(p i:ℝ)

def rectangleMass {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (N : ℕ) (a h : ℝ) (j : I → Fin n) : ℝ :=
  ∑ p ∈ boxPrimes N a h j,tupleWeight p

def rectangleLimit {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a h : ℝ) (j : I → Fin n) : ℝ :=
  ∏ i,Real.log (upper a h (j i).val/lower a h (j i).val)

theorem rectangle_mass_product {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (N : ℕ) (a h : ℝ) (j : I → Fin n) :
    rectangleMass N a h j =
      ∏ i,mass N (lower a h (j i).val) (upper a h (j i).val) := by
  unfold rectangleMass boxPrimes tupleWeight cellPrimes mass
  exact (Finset.prod_univ_sum
    (fun i : I => primeInterval N (lower a h (j i).val) (upper a h (j i).val))
    (fun (_ : I) (p : ℕ) => 1/(p:ℝ))).symm

theorem lower_positive (a h : ℝ) (j : ℕ) (hh : 0<h) (ha : 0<a-h) :
    0<lower a h j := by
  unfold lower upper
  linarith [mul_nonneg hh.le (Nat.cast_nonneg j)]

theorem rectangle_mass_limit {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a h : ℝ) (j : I → Fin n) (hh : 0<h) (ha : 0<a-h) :
    Tendsto (fun N => rectangleMass N a h j) atTop
      (nhds (rectangleLimit a h j)) := by
  have ht : ∀ i : I, Tendsto
      (fun N => mass N (lower a h (j i).val) (upper a h (j i).val))
      atTop (nhds (Real.log (upper a h (j i).val/lower a h (j i).val))) := by
    intro i
    apply mass_limit (lower_positive a h (j i).val hh ha)
    linarith [cell_width a h (j i).val]
  simpa only [rectangle_mass_product,rectangleLimit] using
    (tendsto_finsetProd Finset.univ fun i _ => ht i)

theorem rectangle_limit_integrals {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a h : ℝ) (j : I → Fin n) (hh : 0<h) (ha : 0<a-h) :
    rectangleLimit a h j =
      ∏ i, (∫ t : ℝ in lower a h (j i).val..upper a h (j i).val,1/t) := by
  unfold rectangleLimit
  apply Finset.prod_congr rfl
  intro i _
  have hl := lower_positive a h (j i).val hh ha
  have hu : 0<upper a h (j i).val := by
    linarith [cell_width a h (j i).val]
  rw [integral_one_div_of_pos hl hu]

/-- The fixed finite mesh, with arbitrary fixed real coefficients.
In particular these may be the checked lower and upper envelope
coefficients, chosen before the target N. -/
theorem weighted_rectangles_limit {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (a h : ℝ) (cells : Finset (I → Fin n)) (w : (I → Fin n) → ℝ)
    (hh : 0<h) (ha : 0<a-h) :
    Tendsto (fun N => ∑ j ∈ cells,w j*rectangleMass N a h j)
      atTop (nhds (∑ j ∈ cells,w j*rectangleLimit a h j)) := by
  apply tendsto_finsetSum
  intro j _
  exact (rectangle_mass_limit a h j hh ha).const_mul (w j)

theorem prime_coordinates_in_box {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (N : ℕ) (a h : ℝ) (j : I → Fin n) (p : I → ℕ)
    (hN : 1<N) (hp : p ∈ boxPrimes N a h j) :
    inBox a h j (fun i => Real.log (p i:ℝ)/Real.log (N:ℝ)) := by
  have hNr : (1:ℝ)<(N:ℝ) := by exact_mod_cast hN
  have hNpos : 0<(N:ℝ) := by linarith
  have hlog := Real.log_pos hNr
  intro i
  have hi : p i ∈ cellPrimes N a h (j i).val := Fintype.mem_piFinset.mp hp i
  have hi' := Finset.mem_filter.mp hi
  obtain ⟨hl,hr⟩ := mem_Ioc_rpowFloor_iff.mp hi'.1
  have hp0 : 0<(p i:ℝ) := (Real.rpow_pos_of_pos hNpos _).trans hl
  have h1 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hNpos _) hp0).mpr hl
  have h2 := (Real.log_le_log_iff hp0 (Real.rpow_pos_of_pos hNpos _)).mpr hr
  rw [Real.log_rpow hNpos] at h1 h2
  exact ⟨(lt_div_iff₀ hlog).mpr (by simpa [mul_comm] using h1),
    (div_le_iff₀ hlog).mpr (by simpa [mul_comm] using h2)⟩

#print axioms rectangle_mass_product
#print axioms rectangle_mass_limit
#print axioms rectangle_limit_integrals
#print axioms weighted_rectangles_limit
#print axioms prime_coordinates_in_box
end
end ImbalancedChen.F076V4RectangleMass
