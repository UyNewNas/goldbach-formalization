import ImbalancedChen.P5OriginalJointPresievedWallPrimeVectors

/-! F086 V4: quantitative scalar cost of the proposed moving fine mesh.
This is a finite bank count, NOT a uniform F043 distribution estimate.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open All16MarkedFineScalarBudget All16MarkedCommonFineSource

def logFourMesh (N : ℕ) : ℕ :=
  Nat.ceil (Real.log (N : ℝ) ^ (4 : ℕ))

/-- Exact upper count of the original geometric scalar bank at any rank,
including rank zero. No prime tuple or common-beta divisor is counted
in this budget. -/
theorem scalarBudget_le_top_rank (R n m : ℕ) :
    scalarBudget R n m ≤
      (R+1:ℝ)*(n+1:ℝ)^4*(m+1:ℝ)^(4+R) := by
  have hm : 1 ≤ (m+1:ℝ) := by positivity
  unfold scalarBudget
  calc
    _ ≤ ∑ r ∈ Finset.range (R+1),
        (n+1:ℝ)^4*(m+1:ℝ)^(4+R) := by
      apply Finset.sum_le_sum
      intro r hr
      have hrR : r ≤ R := by
        have h := Finset.mem_range.mp hr
        omega
      push_cast
      rw [pow_add]
      have hp : (m+1:ℝ)^r ≤ (m+1:ℝ)^R :=
        pow_le_pow_right₀ hm hrR
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left hp (show 0 ≤ (n+1:ℝ)^4*(m+1:ℝ)^4 by positivity))
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

/-- The moving mesh pays width log^-4, while its number of intervals
is at most 3 log^4, once log N >= 1. -/
theorem logFourMesh_width_and_size {N : ℕ} (hL : 1 ≤ Real.log (N:ℝ)) :
    wallWidth (logFourMesh N) ≤ 1/(Real.log (N:ℝ))^(4:ℕ) ∧
    (logFourMesh N+1:ℝ) ≤ 3*(Real.log (N:ℝ))^(4:ℕ) := by
  let x : ℝ := (Real.log (N:ℝ))^(4:ℕ)
  have hx : 1 ≤ x := one_le_pow₀ hL
  have hceil : x ≤ (logFourMesh N:ℝ) := Nat.le_ceil _
  have hceil' : (logFourMesh N:ℝ) < x+1 :=
    Nat.ceil_lt_add_one (by linarith)
  constructor
  · unfold wallWidth logPrimeMeshStep
    simp only [sub_zero]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  · linarith

/-- Uniform per-atom savings must pay the exponent 4*(4+R).
All factors preceding the mesh are fixed, so the leading constant is
independent of N. -/
theorem logFourMesh_scalarBudget {N R n : ℕ} (hL : 1 ≤ Real.log (N:ℝ)) :
    scalarBudget R n (logFourMesh N) ≤
      ((R+1:ℝ)*(n+1:ℝ)^4*3^(4+R)) *
        (Real.log (N:ℝ))^(4*(4+R)) := by
  have hm := (logFourMesh_width_and_size hL).2
  calc
    _ ≤ (R+1:ℝ)*(n+1:ℝ)^4*(logFourMesh N+1:ℝ)^(4+R) :=
      scalarBudget_le_top_rank R n _
    _ ≤ (R+1:ℝ)*(n+1:ℝ)^4*(3*(Real.log (N:ℝ))^(4:ℕ))^(4+R) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) (by positivity)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

/-- Numerical absorption of an additional log-four atom saving.
This is a conditional algebraic consumer of a UNIFORM per-atom estimate;
it does not establish that F043 estimate. -/
theorem logFourMesh_bank_payment {N R n : ℕ} {C : ℝ}
    (hC : 0≤C) (hL : 1≤Real.log (N:ℝ)) :
    scalarBudget R n (logFourMesh N) *
      (C*(N:ℝ)/(Real.log (N:ℝ))^(4*(4+R)+4)) ≤
      (((R+1:ℝ)*(n+1:ℝ)^4*3^(4+R))*C) *
        (N:ℝ)/(Real.log (N:ℝ))^(4:ℕ) := by
  have hL0 : 0<Real.log (N:ℝ) := by linarith
  calc
    _ ≤ (((R+1:ℝ)*(n+1:ℝ)^4*3^(4+R))*
          (Real.log (N:ℝ))^(4*(4+R))) *
        (C*(N:ℝ)/(Real.log (N:ℝ))^(4*(4+R)+4)) :=
      mul_le_mul_of_nonneg_right (logFourMesh_scalarBudget hL) (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp [hL0.ne'] <;> ring

#print axioms scalarBudget_le_top_rank
#print axioms logFourMesh_width_and_size
#print axioms logFourMesh_scalarBudget
#print axioms logFourMesh_bank_payment
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
