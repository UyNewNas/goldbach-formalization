import ImbalancedChen.P3BCausalTailFiniteDefect
import ImbalancedChen.ActualSmallEulerNormalization

/-! Pointwise normalized majorant for the actual finite lower residual
density, with no positive lower bound on the third prime's log coordinate. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Finset
open scoped Classical BigOperators
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

private theorem euler_le_one (N cap : ℕ) (w : ℝ) (he : Even N) :
    actualSmallEulerProduct N cap w≤1 := by
  unfold actualSmallEulerProduct
  apply Finset.prod_le_one
  · intro p hp
    have hp2 : (2:ℝ)<p := by exact_mod_cast (actualSmallPrimeFinset_odd_of_even he hp).2
    have h := (div_le_one (by linarith : 0<(p:ℝ)-1)).mpr (by linarith : (1:ℝ)≤p-1)
    linarith
  · intro p hp
    have hp2 : (2:ℝ)<p := by exact_mod_cast (actualSmallPrimeFinset_odd_of_even he hp).2
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith : 0≤(p:ℝ)-1))

/-- Extend the existing Euler normalization down to the smallest allowed
third prime (3), without deleting that finite endpoint. -/
theorem exists_euler_bound_all_third_primes :
    ∃ B : ℝ, 0<B ∧ ∀ N cap : ℕ, 0<N → Even N → ∀ w : ℝ,
      2<w → w≤(cap:ℝ) →
      actualSmallEulerProduct N cap w≤B*singularSeries N/Real.log w := by
  obtain ⟨B,hB,hupper⟩ := exists_actualSmallEulerProduct_le_singularSeries_log
  let B' := max B (Real.log 4/twinPrimeConstant)
  have hB' : 0<B' := hB.trans_le (le_max_left _ _)
  refine ⟨B',hB',?_⟩
  intro N cap hn he w hw hwcap
  have hwlog : 0<Real.log w := Real.log_pos (by linarith)
  by_cases h4 : 4≤w
  · exact (hupper N cap hn he w h4 hwcap).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (singularSeries_pos N).le) hwlog.le)
  · have hsmall := Real.log_le_log (by linarith : 0<w) (le_of_not_ge h4)
    have hC := twinPrimeConstant_le_singularSeries N
    have hlog4 : 0<Real.log 4 := Real.log_pos (by norm_num)
    have hmul : Real.log 4≤B'*singularSeries N := by
      calc
        _ = (Real.log 4/twinPrimeConstant)*twinPrimeConstant := by field_simp [twinPrimeConstant_pos.ne']
        _ ≤ B'*twinPrimeConstant :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) twinPrimeConstant_pos.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hC hB'.le
    exact (euler_le_one N cap w he).trans
      ((le_div_iff₀ hwlog).mpr (by simpa using hsmall.trans hmul))

/-- The actual defect, with the Euler factor paid, is linear in log w
and inverse-quadratic in log L. The rounded level only strengthens
this bound. Constants precede all arithmetic parameters. -/
theorem exists_deficit_log_linear :
    ∃ M : ℝ, 0<M ∧ ∀ N cap : ℕ, 0<N → Even N → ∀ w L : ℝ,
      2<w → w≤(cap:ℝ) → 2≤L → w≤L →
      2 ≤ roundedSieveCoordinate L w →
      Real.exp 1≤Real.log (⌈L⌉₊:ℝ) →
      deficit N cap w L≤M*singularSeries N*Real.log w/(Real.log L)^2 := by
  obtain ⟨A,hA,hdef⟩ := exists_deficit_uniform_inv_square
  obtain ⟨B,hB,hV⟩ := exists_euler_bound_all_third_primes
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro N cap hn he w L hw hwcap hL hwL hs hlog
  let s := roundedSieveCoordinate L w
  have hlogw : 0<Real.log w := Real.log_pos (by linarith)
  have hlogL : 0<Real.log L := Real.log_pos (by linarith)
  have hs0 : 0<s := by linarith
  have hlogceil : Real.log L≤Real.log (⌈L⌉₊:ℝ) :=
    Real.log_le_log (by linarith) (Nat.le_ceil L)
  have hratio : Real.log L/Real.log w ≤ s :=
    div_le_div_of_nonneg_right hlogceil hlogw.le
  have hsq : (Real.log L/Real.log w)^2 ≤ s^2 := by gcongr
  have hinv : A/s^2≤A/(Real.log L/Real.log w)^2 :=
    div_le_div_of_nonneg_left hA.le (by positivity) hsq
  calc
    _ ≤ actualSmallEulerProduct N cap w*(A/s^2) := hdef N cap he w L hw hL hwL hs hlog
    _ ≤ actualSmallEulerProduct N cap w*(A/(Real.log L/Real.log w)^2) :=
      mul_le_mul_of_nonneg_left hinv (actualSmallEulerProduct_pos N cap w he).le
    _ ≤ (B*singularSeries N/Real.log w)*(A/(Real.log L/Real.log w)^2) :=
      mul_le_mul_of_nonneg_right (hV N cap hn he w hw hwcap) (by positivity)
    _ = _ := by field_simp [hlogw.ne',hlogL.ne'] <;> ring

/-- At a residual scale bounded below by N^a, the normalized finite
defect is at most a constant times the actual third log-coordinate. -/
theorem exists_deficit_normalized_tail :
    ∃ M : ℝ, 0<M ∧ ∀ N cap : ℕ, 1<N → Even N → ∀ w L a : ℝ,
      2<w → w≤(cap:ℝ) → 2≤L → w≤L → 0<a →
      (N:ℝ)^a≤L → 2 ≤ roundedSieveCoordinate L w →
      Real.exp 1≤Real.log (⌈L⌉₊:ℝ) →
      (Real.log (N:ℝ)/singularSeries N)*deficit N cap w L ≤
        (M/a^2)*(Real.log w/Real.log (N:ℝ)) := by
  obtain ⟨M,hM,hdef⟩ := exists_deficit_log_linear
  refine ⟨M,hM,?_⟩
  intro N cap hn he w L a hw hwcap hL hwL ha hpow hs hlog
  have hnR : (1:ℝ)<N := by exact_mod_cast hn
  have hlogN : 0<Real.log (N:ℝ) := Real.log_pos hnR
  have hlogL : 0<Real.log L := Real.log_pos (by linarith)
  have hlogw : 0<Real.log w := Real.log_pos (by linarith)
  have hC := singularSeries_pos N
  have hscale := Real.log_le_log (Real.rpow_pos_of_pos (by positivity : (0:ℝ)<N) a) hpow
  rw [Real.log_rpow (by positivity : (0:ℝ)<N)] at hscale
  have hsquare : (a*Real.log (N:ℝ))^2≤(Real.log L)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc
    _ ≤ (Real.log (N:ℝ)/singularSeries N)*
        (M*singularSeries N*Real.log w/(Real.log L)^2) :=
      mul_le_mul_of_nonneg_left (hdef N cap (by omega) he w L hw hwcap hL hwL hs hlog) (by positivity)
    _ = M*Real.log (N:ℝ)*Real.log w/(Real.log L)^2 := by field_simp [hC.ne']
    _ ≤ M*Real.log (N:ℝ)*Real.log w/(a*Real.log (N:ℝ))^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsquare
    _ = _ := by field_simp [ha.ne',hlogN.ne']

end
end ImbalancedChen.P3BCausalTailBV
