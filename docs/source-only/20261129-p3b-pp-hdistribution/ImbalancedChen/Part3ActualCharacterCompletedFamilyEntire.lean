import ImbalancedChen.Part3ActualPrincipalFourierEntire

/-! Normal convergence and entire complex-order parameter dependence
of the literal signed completed Young character Fourier family. -/
namespace ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110

noncomputable section
open Complex ComplexOrderKBridgeSourceOnly ComplexOrderKEntire20261025a
open scoped BigOperators

theorem continuedCoefficient_entire {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (y : ℝ) (hy : 0 < y) : Differentiable ℂ (continuedCoefficient χ n y) := by
  by_cases hn : n = 0
  · unfold continuedCoefficient
    simp only [if_pos hn]
    exact differentiable_const _
  · have hnr : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have hp : Differentiable ℂ (fun s : ℂ => ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)) :=
      (differentiable_id.sub_const _).const_cpow (.inl (Complex.ofReal_ne_zero.mpr hnr.ne'))
    have hD : Differentiable ℂ (weightedDivisor χ n) := by
      unfold weightedDivisor
      apply Differentiable.fun_sum
      intro c hc
      have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hc).ne'
      exact (differentiable_const _).mul
        (((differentiable_id.const_mul (2 : ℂ)).const_sub 1).const_cpow (.inl hcC))
    have hK := (complexOrderK_differentiable_all
      (show 0 < 2 * Real.pi * |(n : ℝ)| * y by positivity)).comp (differentiable_id.sub_const (1/2 : ℂ))
    unfold continuedCoefficient amplitude
    simp only [if_neg hn]
    exact ((differentiable_const _).mul (hp.mul hD)).mul hK

end
end ImbalancedChen.Part3.ActualCharacterCompletedFourier20261110

namespace ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110

noncomputable section
open Complex Set Filter Topology UpperHalfPlane
open scoped UpperHalfPlane BigOperators Topology
open ActualCharacterCompletedFourier20261110
open ComplexOrderKBridgeSourceOnly ComplexOrderKUniformStripDecay20261025a
open ImbalancedChen.Part3ActualRamanujanDirichletSeries
open ImbalancedChen.Part3ActualRamanujanBesselNormalConvergence

private theorem divisorFactor_ofReal (N : ℕ) (w : ℝ) :
    divisorFactor N (w : ℂ) =
      ((∑ d ∈ N.divisors, (d : ℝ) ^ (1 - w) : ℝ) : ℂ) := by
  unfold divisorFactor
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro d _hd
  rw [Complex.ofReal_cpow (Nat.cast_nonneg d)]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]

private theorem weightedDivisor_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (hn : n ≠ 0) (M : ℕ) {s : ℂ} (hs : |s.re| ≤ (M : ℝ)) :
    ‖weightedDivisor χ n s‖ ≤ (n.natAbs : ℝ)^(2*M+2) := by
  let W := ∑ c ∈ n.natAbs.divisors, (c : ℝ)^(1-2*s.re)
  have hw : 0 ≤ W := Finset.sum_nonneg (fun c _ => Real.rpow_nonneg (Nat.cast_nonneg c) _)
  have hD : divisorFactor n.natAbs (2*(s.re : ℂ)) = (W : ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,W] using
      divisorFactor_ofReal n.natAbs (2*s.re)
  calc
    _ ≤ ∑ c ∈ n.natAbs.divisors,
        ‖χ (c : ZMod q)*star (χ ((n/(c : ℤ) : ℤ) : ZMod q))*(c : ℂ)^(1-2*s)‖ :=
      norm_sum_le _ _
    _ ≤ W := by
      apply Finset.sum_le_sum
      intro c hc
      have hb : ‖χ (c : ZMod q)‖*‖star (χ ((n/(c : ℤ) : ℤ) : ZMod q))‖ ≤ 1 := by
        rw [norm_star]
        exact (mul_le_mul (χ.norm_le_one _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      simp only [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_mem_divisors hc)]
      rw [show (1-2*s).re = 1-2*s.re by simp [Complex.mul_re]]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hb
    _ = ‖divisorFactor n.natAbs (2*(s.re : ℂ))‖ := by
      rw [hD,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]
    _ ≤ _ := divisorFactor_polynomial_bound (Int.natAbs_pos.mpr hn) M (by simpa using hs)

private def signedBound (M : ℕ) (y : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else (2*Real.sqrt y) * (decayConstant M y *
    (n.natAbs : ℝ)^(3*M+2) * Real.exp (-(Real.pi*y)*(n.natAbs : ℝ)))

private theorem signedBound_summable (M : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable (signedBound M y) := by
  have H := (majorant_summable M hy).mul_left (2*Real.sqrt y)
  have hp : Summable (fun k : ℕ => signedBound M y ((k+1 : ℕ) : ℤ)) := by
    refine H.congr (fun k => ?_)
    have hk : ((k+1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [signedBound, majorant, if_neg hk, Int.natAbs_natCast, mul_assoc]
  have hn : Summable (fun k : ℕ => signedBound M y (-((k+1 : ℕ) : ℤ))) := by
    refine hp.congr (fun k => ?_)
    have hk : ((k+1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [signedBound, if_neg (neg_ne_zero.mpr hk), if_neg hk, Int.natAbs_neg]
  have hp0 : Summable (fun k : ℕ => signedBound M y (k : ℤ)) :=
    (summable_nat_add_iff 1).mp hp
  exact Summable.of_nat_of_neg_add_one hp0 (by simpa only [Nat.cast_add,Nat.cast_one] using hn)

private theorem coefficient_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (M : ℕ) {s : ℂ} (hs : |s.re| ≤ (M : ℝ)) (y : ℝ) (hy : 0 < y) :
    ‖continuedCoefficient χ n y s‖ ≤ signedBound M y n := by
  by_cases hn : n = 0
  · simp [continuedCoefficient,signedBound,hn]
  have hN := Int.natAbs_pos.mpr hn
  have hN1 : 1 ≤ (n.natAbs : ℝ) := by exact_mod_cast hN
  have hAbs : (n.natAbs : ℝ) = |(n : ℝ)| := by simp
  have hq0 : 0 < 2*Real.pi*y := by positivity
  have hq : 2*Real.pi*y ≤ 2*Real.pi*(n.natAbs : ℝ)*y := by
    have H := mul_le_mul_of_nonneg_right hN1 (le_of_lt hq0)
    nlinarith
  have hν : |(s-1/2).re| ≤ (M : ℝ)+1 := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hs
    apply abs_le.mpr
    norm_num [Complex.sub_re]
    constructor <;> linarith
  have HK := complexOrderK_uniform_exp_bound hq0 hq hν
  have HA : ‖amplitude χ n s‖ ≤ (n.natAbs : ℝ)^(3*M+2) := by
    rw [amplitude,norm_mul,← hAbs,Complex.ofReal_natCast]
    calc
      _ ≤ (n.natAbs : ℝ)^M * (n.natAbs : ℝ)^(2*M+2) :=
        mul_le_mul (power_prefactor_bound hN M hs) (weightedDivisor_bound χ n hn M hs)
          (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have HE : -(2*Real.pi*(n.natAbs : ℝ)*y/2) = -(Real.pi*y)*(n.natAbs : ℝ) := by ring
  rw [HE] at HK
  rw [continuedCoefficient,if_neg hn,signedBound,if_neg hn,← hAbs]
  simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg y)]
  calc
    _ ≤ ((2*Real.sqrt y)*(n.natAbs : ℝ)^(3*M+2)) *
        (decayConstant M y * Real.exp (-(Real.pi*y)*(n.natAbs : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left HA (by positivity)) HK
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem coefficient_norm_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (y : ℝ) (hy : 0 < y) (s : ℂ) :
    Summable (fun n : ℤ => ‖continuedCoefficient χ n y s‖) :=
  (signedBound_summable (Nat.ceil |s.re|) hy).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => coefficient_bound χ n _ (Nat.le_ceil _) y hy)

theorem completedFamily_entire {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℍ) :
    Differentiable ℂ (fun s => completedFamily χ s z) := by
  intro s
  let M := Nat.ceil |s.re| + 1
  let U : Set ℂ := {w | |w.re| < (M : ℝ)}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hmem : s ∈ U := by
    have H := Nat.le_ceil |s.re|
    dsimp [U,M]
    push_cast
    linarith
  have hD : DifferentiableOn ℂ (fun w => completedFamily χ w z) U := by
    apply differentiableOn_tsum_of_summable_norm (signedBound_summable M z.im_pos)
      (fun n => ((continuedCoefficient_entire χ n z.im z.im_pos).mul_const _).differentiableOn) hU
    intro n w hw
    simpa only [norm_mul,fourier_apply,Circle.norm_coe,mul_one] using
      coefficient_bound χ n M hw.le z.im z.im_pos
  exact (hD s hmem).differentiableAt (hU.mem_nhds hmem)

end
end ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110
