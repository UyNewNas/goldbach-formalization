import ImbalancedChen.Part3TwoLongSmooth
import Batteries.Tactic.OpenPrivate

/-! SOURCE ONLY, uncompiled.
Exact box-average boundary correction for the existing signed physical
two-long discrepancy, after the original Brun quotient/Abel expansion.
No change of its progression kernel, primitive mean, or short coefficients.
The interval is shifted before averaging; no new convolution carrier API. -/
namespace ImbalancedChen.Part3
noncomputable section
open Classical Finset
open scoped BigOperators
open private twoLongDiscrepancyKernel twoLongProductError_eq_sum_kernel
  from ImbalancedChen.Part3TwoLongBrunComparison

/-- The box average differs from the original right-closed interval error
by the average of its two endpoint errors. This identity also holds when
the shift is longer than the interval, and for an empty interval. -/
theorem twoLongProductSignedError_sub_boxAverage_eq_boundary
    (S A Q : Finset ℕ) (a L U H : ℕ) (α ρ f : ℕ → ℂ)
    (hLU : L ≤ U) (hH : 0 < H) :
    let E (l u : ℕ) :=
      twoLongProductSignedError S (Ioc l u) A Q a α ρ (fun n _ => f n)
    E L U - (H : ℂ)⁻¹ * (∑ h ∈ range H, E (L+h) (U+h)) =
      (H : ℂ)⁻¹ * (∑ h ∈ range H, (E L (L+h) - E U (U+h))) := by
  classical
  let E (l u : ℕ) :=
    twoLongProductSignedError S (Ioc l u) A Q a α ρ (fun n _ => f n)
  change E L U - (H : ℂ)⁻¹ * (∑ h ∈ range H, E (L+h) (U+h)) =
    (H : ℂ)⁻¹ * (∑ h ∈ range H, (E L (L+h) - E U (U+h)))
  have hInt (l v u : ℕ) (hlv : l ≤ v) (hvu : v ≤ u) (g : ℕ → ℂ) :
      (∑ y ∈ Ioc l v, g y) + (∑ y ∈ Ioc v u, g y) =
        ∑ y ∈ Ioc l u, g y := by
    have hd : Disjoint (Ioc l v) (Ioc v u) := by
      apply disjoint_left.mpr
      intro y hy hy'
      simp only [mem_Ioc] at hy hy'
      omega
    have hUnion : Ioc l v ∪ Ioc v u = Ioc l u := by
      ext y
      simp only [mem_union, mem_Ioc]
      omega
    rw [← sum_union hd, hUnion]
  have hProd (q m l v u : ℕ) (hlv : l ≤ v) (hvu : v ≤ u) :
      twoLongProductError q a m S (Ioc l v) (fun n _ => f n) +
      twoLongProductError q a m S (Ioc v u) (fun n _ => f n) =
      twoLongProductError q a m S (Ioc l u) (fun n _ => f n) := by
    simp only [twoLongProductError_eq_sum_kernel]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    exact hInt l v u hlv hvu (fun y => f n * twoLongDiscrepancyKernel q a (m*n*y))
  have hAdd (l v u : ℕ) (hlv : l ≤ v) (hvu : v ≤ u) :
      E l v + E v u = E l u := by
    dsimp only [E, twoLongProductSignedError]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_add, ← sum_add_distrib]
    apply congrArg (fun z : ℂ => ρ q * z)
    apply sum_congr rfl
    intro m _
    rw [← mul_add]
    exact congrArg (fun z : ℂ => α m * z) (hProd q m l v u hlv hvu)
  have hShift (h : ℕ) : E L U - E (L+h) (U+h) =
      E L (L+h) - E U (U+h) := by
    have h₁ := hAdd L U (U+h) hLU (by omega)
    have h₂ := hAdd L (L+h) (U+h) (by omega) (by omega)
    rw [← h₂] at h₁
    linear_combination h₁
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hConst : (H : ℂ)⁻¹ * (∑ _h ∈ range H, E L U) = E L U := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hHc, one_mul]
  calc
    _ = (H : ℂ)⁻¹ * (∑ h ∈ range H, (E L U - E (L+h) (U+h))) := by
      rw [sum_sub_distrib, mul_sub, hConst]
    _ = _ := by
      apply congrArg (fun z : ℂ => (H : ℂ)⁻¹ * z)
      exact sum_congr rfl (fun h _ => hShift h)

end
end ImbalancedChen.Part3
#print axioms ImbalancedChen.Part3.twoLongProductSignedError_sub_boxAverage_eq_boundary
