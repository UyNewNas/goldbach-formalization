import ImbalancedChen.P3BM001BDHHighWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring

/-! Scalar payment of the existing high-conductor Abel bound.
The cutoff is an integer ceiling, and its matching low-conductor upper
bound is retained explicitly. No character-sum estimate is assumed here.

This module pays only the displayed scalar budget. The character-sum
supplier and the actual-family instantiation are verified separately. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset Filter Topology
open scoped BigOperators

/-- The conductor cutoff used for unweighted logarithmic precision A. -/
def bdhLogConductorCutoff (A : ℕ) (x : ℝ) : ℕ :=
  Nat.ceil ((Real.log x)^(2*(A+13)))

theorem bdhLogConductorCutoff_pos (A : ℕ) {x : ℝ}
    (hlog : 0<Real.log x) : 0<bdhLogConductorCutoff A x := by
  exact Nat.ceil_pos.mpr (pow_pos hlog _)

/-- The ceiling costs one additional logarithmic power in the low
conductor estimate, uniformly for log x at least two. -/
theorem bdhLogConductorCutoff_le_log_pow (A : ℕ) {x : ℝ}
    (hlog : 2≤Real.log x) :
    (bdhLogConductorCutoff A x : ℝ)≤(Real.log x)^(2*(A+13)+1) := by
  let l := Real.log x
  have hl0 : 0≤l := by dsimp [l]; linarith
  have hl1 : 1≤l := by dsimp [l]; linarith
  have hu : 1≤l^(2*(A+13)) := one_le_pow₀ hl1
  have hc := Nat.ceil_lt_add_one (pow_nonneg hl0 (2*(A+13)))
  change (Nat.ceil (l^(2*(A+13))) : ℝ)≤l^(2*(A+13)+1)
  calc
    _ ≤ l^(2*(A+13))+1 := hc.le
    _ ≤ 2*l^(2*(A+13)) := by linarith only [hu]
    _ ≤ l^(2*(A+13))*l := by
      have hh := mul_le_mul_of_nonneg_left hlog (pow_nonneg hl0 (2*(A+13)))
      change l^(2*(A+13))*2≤l^(2*(A+13))*l at hh
      nlinarith only [hh]
    _ = _ := (pow_succ _ _).symm

/-- A fixed power margin pays the entire high-conductor Abel expression.
The threshold precedes U, C, N and H; it depends only on A and delta.
The eta conditions are satisfied by min (delta/2) (1/2).

The numerical factor 12*5^12 retains N≤2U and the additional harmonic
logarithm. The same cutoff must be used in the low-conductor summand. -/
theorem eventually_bdhHigh_logBudget (A : ℕ) {delta eta : ℝ}
    (hdelta : 0<delta) (heta : 0≤eta) (heta_half : eta≤1/2)
    (heta_delta : eta≤delta/2) :
    ∀ᶠ x : ℝ in atTop, ∀ (U C : ℝ) (N H : ℕ),
      1≤U → U≤x → 0≤C → 0<N → 0<H →
      (N:ℝ)≤2*U → (H:ℝ)≤x → (H:ℝ)≤U*x^(-delta) →
      C*(1+Real.log (2*(N:ℝ)*(H:ℝ)))^12*
          ((N:ℝ)^2/(bdhLogConductorCutoff A x:ℝ)^(1-eta)+
            (H:ℝ)^(1+eta)*(N:ℝ))*(1+Real.log (H:ℝ)) ≤
        (12*(5:ℝ)^12*C)*U^2/(Real.log x)^A := by
  have hdecay : Tendsto (fun x : ℝ => (Real.log x)^(A+13)/x^(delta/2))
      atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop ((A+13:ℕ):ℝ)
        (by linarith : 0<delta/2)).tendsto_div_nhds_zero
  have hsmall : ∀ᶠ x : ℝ in atTop, (Real.log x)^(A+13)/x^(delta/2)<1 :=
    hdecay.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hsmall,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    eventually_ge_atTop (2:ℝ)] with x hs hl hx
  intro U C N H hU hUx hC hN hH hNU hHx hmargin
  let l := Real.log x
  let R := bdhLogConductorCutoff A x
  have hl0 : 0<l := by dsimp [l]; linarith
  have hl1 : 1≤l := by dsimp [l]; linarith
  have hx0 : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hU0 : 0<U := by linarith
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hH0 : (0:ℝ)<H := by exact_mod_cast hH
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hH1 : (1:ℝ)≤H := by exact_mod_cast hH
  have hR : 0<R := bdhLogConductorCutoff_pos A hl0
  have hR1 : (1:ℝ)≤R := by exact_mod_cast hR
  have hRlow : l^(2*(A+13))≤(R:ℝ) := Nat.le_ceil _
  have hroot : (l^(2*(A+13)))^(1/2:ℝ)=l^(A+13) := by
    rw [←Real.rpow_natCast_mul hl0.le (2*(A+13)) (1/2:ℝ)]
    have he : ((2*(A+13):ℕ):ℝ)*(1/2:ℝ)=((A+13:ℕ):ℝ) := by
      push_cast
      ring
    rw [he,Real.rpow_natCast]
  have hden : l^(A+13)≤(R:ℝ)^(1-eta) := by
    calc
      _ = (l^(2*(A+13)))^(1/2:ℝ) := hroot.symm
      _ ≤ (R:ℝ)^(1/2:ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hl0.le _) hRlow (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hpower : l^(A+13)≤x^(delta/2) := by
    have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 _)).mp hs
    simpa only [one_mul] using hh.le
  have hfirst : (N:ℝ)^2/(R:ℝ)^(1-eta)≤4*U^2/l^(A+13) := by
    calc
      _ ≤ (2*U)^2/(R:ℝ)^(1-eta) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hN0.le hNU 2)
          (Real.rpow_nonneg (Nat.cast_nonneg R) _)
      _ ≤ (2*U)^2/l^(A+13) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hl0 _) hden
      _ = _ := by ring
  have hHeta : (H:ℝ)^eta≤x^eta :=
    Real.rpow_le_rpow hH0.le hHx heta
  have hsecond : (H:ℝ)^(1+eta)*(N:ℝ)≤2*U^2/l^(A+13) := by
    have hm : (H:ℝ)*(H:ℝ)^eta≤(U*x^(-delta))*x^eta :=
      mul_le_mul hmargin hHeta (Real.rpow_nonneg hH0.le eta) (by positivity)
    calc
      _ = ((H:ℝ)*(H:ℝ)^eta)*(N:ℝ) := by
        rw [Real.rpow_add hH0,Real.rpow_one]
      _ ≤ ((U*x^(-delta))*x^eta)*(2*U) :=
        mul_le_mul hm hNU hN0.le (by positivity)
      _ = 2*U^2*x^(eta-delta) := by
        rw [show eta-delta=(-delta)+eta by ring,Real.rpow_add hx0]
        ring
      _ ≤ 2*U^2*x^(-(delta/2)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity)
      _ = 2*U^2/x^(delta/2) := by
        rw [Real.rpow_neg hx0.le]
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hl0 _) hpower
  have hinner : (N:ℝ)^2/(R:ℝ)^(1-eta)+(H:ℝ)^(1+eta)*(N:ℝ)≤
      6*U^2/l^(A+13) := by
    calc
      _ ≤ 4*U^2/l^(A+13)+2*U^2/l^(A+13) := add_le_add hfirst hsecond
      _ = _ := by ring
  have hlogN : Real.log (N:ℝ)≤Real.log 2+l := by
    calc
      _ ≤ Real.log (2*x) := Real.log_le_log hN0
        (hNU.trans (mul_le_mul_of_nonneg_left hUx (by norm_num)))
      _ = _ := by rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hx0.ne']
  have hlogH : Real.log (H:ℝ)≤l := Real.log_le_log hH0 hHx
  have hlog2 : Real.log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [hh]
  have hlogbig : 1+Real.log (2*(N:ℝ)*(H:ℝ))≤5*l := by
    rw [Real.log_mul (by positivity : 2*(N:ℝ)≠0) hH0.ne',
      Real.log_mul (by norm_num : (2:ℝ)≠0) hN0.ne']
    linarith only [hlogN,hlogH,hlog2,hl1]
  have hprod : (1:ℝ)*(1:ℝ)≤(N:ℝ)*(H:ℝ) :=
    mul_le_mul hN1 hH1 zero_le_one (Nat.cast_nonneg _)
  have hlogbig0 : 0≤1+Real.log (2*(N:ℝ)*(H:ℝ)) := by
    have hh := Real.log_nonneg (show 1≤2*(N:ℝ)*(H:ℝ) by nlinarith only [hprod])
    linarith only [hh]
  have hlogH0 : 0≤1+Real.log (H:ℝ) := by
    have hh := Real.log_nonneg hH1
    linarith only [hh]
  have hlogH2 : 1+Real.log (H:ℝ)≤2*l := by linarith only [hlogH,hl1]
  have hlogpow := pow_le_pow_left₀ hlogbig0 hlogbig 12
  have htotal :
      C*(1+Real.log (2*(N:ℝ)*(H:ℝ)))^12*
        ((N:ℝ)^2/(R:ℝ)^(1-eta)+(H:ℝ)^(1+eta)*(N:ℝ)) ≤
      C*(5*l)^12*(6*U^2/l^(A+13)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlogpow hC) hinner
      (by positivity) (by positivity)
  calc
    _ ≤ C*(5*l)^12*(6*U^2/l^(A+13))*(2*l) :=
      mul_le_mul htotal hlogH2 hlogH0 (by positivity)
    _ = _ := by
      change _=(12*(5:ℝ)^12*C)*U^2/l^A
      rw [pow_add l A 13,mul_pow]
      field_simp [hl0.ne'] <;> ring

end
end ImbalancedChen.Part3.M001
