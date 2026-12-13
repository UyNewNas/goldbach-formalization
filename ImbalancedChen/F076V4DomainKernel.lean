import ImbalancedChen.F076V4CommonLevel
import ImbalancedChen.F076V4AffineWall

/-! F076.mass.domain: original residual exponent and the actual
positive marked kernel on a fixed coefficient piece of the
admitted geometry. No arbitrary measurable domain limit. -/
namespace ImbalancedChen.F076V4DomainKernel
open F076V4CommonLevel F076V4EulerBinding
open scoped BigOperators
noncomputable section

/-- Literal prime coordinates in the same marked product. -/
theorem residual_coordinates (N : ℕ) (S : Finset ℕ) (lam : ℝ)
    (_hN : 1<N) (hp : ∀ p ∈ S, Nat.Prime p) :
    F076V4CommonLevel.residual N (primeProduct S) lam =
      lam - ∑ p ∈ S, Real.log (p:ℝ)/Real.log (N:ℝ) := by
  unfold F076V4CommonLevel.residual primeProduct
  rw [Nat.cast_prod, Real.log_prod (fun p hp' => by
    exact_mod_cast (hp p hp').ne_zero), Finset.sum_div]

/-- Width of the residual on a single fixed-rank box.
The residual is not frozen to one value across the box. -/
theorem residual_oscillation {I : Type*} (slots : Finset I)
    (x y : I → ℝ) (lam h : ℝ)
    (hxy : ∀ i ∈ slots, |x i-y i|≤h) :
    |(lam-∑ i ∈ slots,x i)-(lam-∑ i ∈ slots,y i)| ≤
      (slots.card:ℝ)*h := by
  have he : (lam-∑ i ∈ slots,x i)-(lam-∑ i ∈ slots,y i) =
      ∑ i ∈ slots,(y i-x i) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [he]
  calc
    _ ≤ ∑ i ∈ slots, |y i-x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ slots,h := Finset.sum_le_sum fun i hi => by
      rw [abs_sub_comm]
      exact hxy i hi
    _ = _ := by simp

/-- Explicit oscillation of the actual coefficient sigma/L on a
fixed original constant-coefficient branch; ell is a common
positive lower bound, not a common residual level. -/
theorem kernel_oscillation {ell L M sigma S d : ℝ}
    (hell : 0<ell) (hL : ell≤L) (hM : ell≤M)
    (hs : 0≤sigma) (hS : sigma≤S) (hd : |L-M|≤d) :
    |sigma/L-sigma/M|≤ S*d/(ell^2) := by
  have hLp : 0<L := hell.trans_le hL
  have hMp : 0<M := hell.trans_le hM
  have hSp : 0≤S := hs.trans hS
  have hd0 : 0≤d := (abs_nonneg _).trans hd
  have he : sigma/L-sigma/M=sigma*(M-L)/(L*M) := by
    field_simp [hLp.ne',hMp.ne']
  rw [he,abs_div,abs_mul,abs_of_nonneg hs,abs_of_pos (mul_pos hLp hMp),
    abs_sub_comm M L]
  have hnum : sigma*|L-M|≤S*d :=
    (mul_le_mul_of_nonneg_right hS (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hd hSp)
  have hden : ell^2≤L*M := by
    rw [pow_two]
    exact mul_le_mul hL hM hell.le hLp.le
  exact (div_le_div_of_nonneg_right hnum (mul_pos hLp hMp).le).trans
    (div_le_div_of_nonneg_left (mul_nonneg hSp hd0) (by positivity) hden)

/-- Uniform within-box price for the actual fixed branch kernel. -/
theorem box_kernel_oscillation {I : Type*} (slots : Finset I)
    (x y : I → ℝ) (lam h ell sigma S : ℝ)
    (hell : 0<ell)
    (hx : ell≤lam-∑ i ∈ slots,x i)
    (hy : ell≤lam-∑ i ∈ slots,y i)
    (hs : 0≤sigma) (hS : sigma≤S)
    (hxy : ∀ i ∈ slots, |x i-y i|≤h) :
    |sigma/(lam-∑ i ∈ slots,x i)-sigma/(lam-∑ i ∈ slots,y i)|≤
      S*((slots.card:ℝ)*h)/(ell^2) :=
  kernel_oscillation hell hx hy hs hS
    (residual_oscillation slots x y lam h hxy)

#print axioms residual_coordinates
#print axioms residual_oscillation
#print axioms kernel_oscillation
#print axioms box_kernel_oscillation
end
end ImbalancedChen.F076V4DomainKernel
