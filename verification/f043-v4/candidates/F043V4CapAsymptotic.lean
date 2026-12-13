import ImbalancedChen.BoundaryArbitraryLog

/-! F043.9.rev1: scalar terminal payment, after the actual finite cap
payment and geometry have supplied the envelope. The log width is chosen
before the Mellin height. This is not the physical-source binding. -/
namespace ImbalancedChen.Part3.F043V4

noncomputable section
open Filter
open scoped Topology

/-- Half of the fixed width exponent. A larger log power is permitted
to absorb the fixed finite chart and mixed-moment costs. -/
def capWidthHalfOrder (A j : ℕ) : ℕ := A+j+1

/-- The actual relative width has exponent 2B, so its square root
has exponent B exactly. -/
def capRelativeWidth (A j N : ℕ) : ℝ :=
  1 / (Real.log (N : ℝ)) ^ (2*capWidthHalfOrder A j)

theorem capRelativeWidth_sqrt (A j N : ℕ)
    (hlog : 1 ≤ Real.log (N : ℝ)) :
    Real.sqrt (capRelativeWidth A j N) =
      1 / (Real.log (N : ℝ)) ^ capWidthHalfOrder A j := by
  let l := Real.log (N : ℝ)
  let B := capWidthHalfOrder A j
  have hl : 0 < l := by dsimp [l]; linarith
  have hq : 0 < 1 / l^B := one_div_pos.mpr (pow_pos hl _)
  change Real.sqrt (1/l^(2*B)) = 1/l^B
  rw [show 2*B = B*2 by omega, pow_mul]
  have he : 1 / (l^B)^2 = (1/l^B)^2 := by rw [div_pow, one_pow]
  rw [he]
  exact Real.sqrt_sq hq.le

/-- The lattice endpoint loss has a fixed power saving even after
taking a square root. -/
theorem capEndpoint_sqrt (N : ℕ) (hN : 0 < N) (a : ℝ) :
    Real.sqrt ((N : ℝ)^(-a)) = (N : ℝ)^(-a/2) := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
  congr 1
  ring

/-- Elementary two-term square-root envelope; the proof retains the
nonnegative signs of the two actual count costs. -/
theorem capSqrt_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x+y) ≤ Real.sqrt x + Real.sqrt y := by
  have hxy := Real.sq_sqrt (add_nonneg hx hy)
  have hxs := Real.sq_sqrt hx
  have hys := Real.sq_sqrt hy
  have hc : 0 ≤ Real.sqrt x * Real.sqrt y :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum : 0 ≤ Real.sqrt x + Real.sqrt y := by positivity
  by_contra! h
  have hd : 0 < (Real.sqrt (x+y) - (Real.sqrt x + Real.sqrt y)) *
      (Real.sqrt (x+y) + (Real.sqrt x + Real.sqrt y)) :=
    mul_pos (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg ((lt_of_le_of_lt hsum h)) hsum)
  nlinarith only [hd,hxy,hxs,hys,hc]

/-- Pay the two terms of the original cap envelope with one eventual
threshold, uniform in the finite atom. j is an integer upper bound
for the fixed log order m+(H+k)/2 (and any fixed further log costs).
The physical support diagonal is paid separately. -/
theorem eventually_capScalar_le_logAccuracy
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 < a) (A j : ℕ)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop,
      C*(N:ℝ)*(Real.log (N:ℝ))^j *
        Real.sqrt (capRelativeWidth A j N + (N:ℝ)^(-a)) ≤
        epsilon*(N:ℝ)/(Real.log (N:ℝ))^A := by
  have htheta : 1-a/2 < 1 := by linarith
  have hloglarge : ∀ᶠ N : ℕ in atTop,
      2*C/epsilon ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hloglarge, ImbalancedChen.eventually_one_le_nat_log,
    eventually_ge_atTop (1:ℕ),
    ImbalancedChen.eventually_powerLog_le_logAccuracy C (1-a/2) j A
      htheta (epsilon/2) (half_pos hepsilon)] with N hlarge hlog hN hpower
  let l := Real.log (N:ℝ)
  have hl : 0 < l := by dsimp [l]; linarith
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hcoef : C/l ≤ epsilon/2 := by
    apply (div_le_iff₀ hl).mpr
    have h := (div_le_iff₀ hepsilon).mp hlarge
    dsimp [l]
    linarith
  have hmain : C*(N:ℝ)*l^j * Real.sqrt (capRelativeWidth A j N) ≤
      (epsilon/2)*(N:ℝ)/l^A := by
    rw [capRelativeWidth_sqrt A j N hlog]
    change C*(N:ℝ)*l^j*(1/l^(A+j+1)) ≤ _
    calc
      _ = (C/l)*((N:ℝ)/l^A) := by
        rw [pow_add,pow_add,pow_one]
        field_simp [hl.ne'] <;> ring
      _ ≤ (epsilon/2)*((N:ℝ)/l^A) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hrest : C*(N:ℝ)*l^j*Real.sqrt ((N:ℝ)^(-a)) ≤
      (epsilon/2)*(N:ℝ)/l^A := by
    rw [capEndpoint_sqrt N (by omega) a]
    calc
      _ = C*(N:ℝ)^(1-a/2)*l^j := by
        rw [show 1-a/2 = 1+(-a/2) by ring, Real.rpow_add hn, Real.rpow_one]
        ring
      _ ≤ _ := hpower
  calc
    _ ≤ C*(N:ℝ)*l^j *
        (Real.sqrt (capRelativeWidth A j N)+Real.sqrt ((N:ℝ)^(-a))) :=
      mul_le_mul_of_nonneg_left (capSqrt_add_le _ _
        (by unfold capRelativeWidth; positivity) (Real.rpow_nonneg hn.le _))
        (by positivity)
    _ = C*(N:ℝ)*l^j*Real.sqrt (capRelativeWidth A j N) +
        C*(N:ℝ)*l^j*Real.sqrt ((N:ℝ)^(-a)) := by ring
    _ ≤ (epsilon/2)*(N:ℝ)/l^A + (epsilon/2)*(N:ℝ)/l^A :=
      add_le_add hmain hrest
    _ = _ := by ring

#print axioms capRelativeWidth_sqrt
#print axioms capEndpoint_sqrt
#print axioms capSqrt_add_le
#print axioms eventually_capScalar_le_logAccuracy
end
end ImbalancedChen.Part3.F043V4
