import ActualMaassOldspaceBlockPacketCandidate
import ImbalancedChen.Part3ActualMaassBasisFourierRows
import Batteries.Tactic.OpenPrivate

/-! The actual common probe for S03/S04, with the original physical
orderRadial and orderProbe. No new classical input. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Filter Complex
open OriginalContinuousPoincarePackets20261110
open ComplexOrderKBridgeSourceOnly ComplexOrderKQCalculus
open RealBesselTailKSelection20261026a
open ImaginaryRadialCanonicalKSelection20261026b
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

private theorem actual_radial_anchor (lambda : ℝ) :
    ∃ a : ℝ, 0 < a ∧ orderRadial 1 (maassOrderAt lambda) a ≠ 0 := by
  by_cases h : (1/4 : ℝ) ≤ lambda
  · obtain ⟨q,hq,hK⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (actual_imaginary_orderK_eventually_re_pos (Real.sqrt (lambda-1/4)))).exists
    let a := q/(2*Real.pi)
    have ha : 0 < a := div_pos hq (by positivity)
    refine ⟨a,ha,?_⟩
    have harg : 2*Real.pi*(abs ((1 : ℤ) : ℝ))*a = q := by
      simp only [Int.cast_one,abs_one,mul_one,a]
      field_simp [Real.pi_ne_zero]
    have hk : complexOrderK ((Real.sqrt (lambda-1/4) : ℂ)*I) q ≠ 0 := by
      intro hz
      rw [hz,Complex.zero_re] at hK
      exact (lt_irrefl 0) hK
    unfold orderRadial maassOrderAt
    rw [if_pos h,harg]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne')) hk
  · refine ⟨1,by norm_num,?_⟩
    unfold orderRadial maassOrderAt
    rw [if_neg h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
      (actualRealK_ne_zero _ (by simp only [Int.cast_one,abs_one,mul_one]; positivity))

/-- The same nonzero probe works for all signed nonzero frequencies in one
actual eigenvalue block, via common_orderProbe. -/
theorem actual_maass_common_probe_exists (lambda : ℝ) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioi (0:ℝ) ∧ orderProbe 1 ψ (maassOrderAt lambda) ≠ 0 := by
  obtain ⟨a,ha,hR⟩ := actual_radial_anchor lambda
  let ν := maassOrderAt lambda
  let R := orderRadial 1 ν
  have hRcont : ContinuousOn R (Ioi (0:ℝ)) := by
    have hK : ContinuousOn (complexOrderK ν) (Ioi (0:ℝ)) := by
      intro x hx
      exact (complexOrderK_hasDerivAt_q ν hx).continuousAt.continuousWithinAt
    have hm : Continuous (fun y : ℝ => 2*Real.pi*(abs ((1 : ℤ) : ℝ))*y) :=
      continuous_const.mul continuous_id
    have hmap : MapsTo (fun y : ℝ => 2*Real.pi*(abs ((1 : ℤ) : ℝ))*y) (Ioi 0) (Ioi 0) := by
      intro y hy
      change 0 < y at hy
      change 0 < 2*Real.pi*(abs ((1 : ℤ) : ℝ))*y
      simp only [Int.cast_one,abs_one,mul_one]
      positivity
    exact (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt)).continuousOn.mul
      (hK.comp hm.continuousOn hmap)
  let C : ℝ → ℂ := fun y => R (max y (a/2))
  have hC : Continuous C :=
    hRcont.comp_continuous (continuous_id.max continuous_const)
      (fun y => lt_of_lt_of_le (by positivity) (le_max_right y (a/2)))
  let g : ℝ → ℝ := fun y => max 0 (min (y-a/2) (3*a/2-y))
  have hg : Continuous g :=
    continuous_const.max ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))
  have hg0 : ∀ y, 0 ≤ g y := fun y => le_max_left _ _
  have hgs : Function.support g ⊆ Icc (a/2) (3*a/2) := by
    intro y hy
    change g y ≠ 0 at hy
    have hy' : 0 < g y := lt_of_le_of_ne (hg0 y) (Ne.symm hy)
    dsimp [g] at hy'
    have hmin : 0 < min (y-a/2) (3*a/2-y) := by
      rw [lt_max_iff] at hy'
      exact hy'.resolve_left (lt_irrefl 0)
    exact ⟨by linarith [min_le_left (y-a/2) (3*a/2-y)],by linarith [min_le_right (y-a/2) (3*a/2-y)]⟩
  have hgts : tsupport g ⊆ Icc (a/2) (3*a/2) := closure_minimal hgs isClosed_Icc
  have hgc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset isClosed_closure hgts
  let ψ : ℝ → ℂ := fun y => ((g y : ℝ) : ℂ) * (((y : ℝ)^2 : ℝ) : ℂ) * C y
  have hψ : Continuous ψ := ((Complex.continuous_ofReal.comp hg).mul
    (Complex.continuous_ofReal.comp (continuous_id.pow 2))).mul hC
  have hsψ : Function.support ψ ⊆ Function.support g := by
    intro y hy
    change ψ y ≠ 0 at hy
    change g y ≠ 0
    intro hz
    exact hy (by simp [ψ,hz])
  have htsψ : tsupport ψ ⊆ tsupport g := closure_mono hsψ
  have hcψ : HasCompactSupport ψ := hgc.of_isClosed_subset isClosed_closure htsψ
  have hpψ : tsupport ψ ⊆ Ioi (0:ℝ) := fun y hy =>
    lt_of_lt_of_le (by positivity) (hgts (htsψ hy)).1
  let F : ℝ → ℝ := fun y => g y * Complex.normSq (C y)
  have hF : Continuous F := hg.mul (Complex.continuous_normSq.comp hC)
  have hFc : HasCompactSupport F := hgc.mul_right
  have hF0 : 0 ≤ F := fun y => mul_nonneg (hg0 y) (Complex.normSq_nonneg _)
  have hCa : C a = R a := by
    dsimp [C]
    rw [max_eq_left (by linarith)]
  have hga : 0 < g a := by
    dsimp [g]
    apply lt_of_lt_of_le _ (le_max_right _ _)
    exact lt_min (by linarith) (by linarith)
  have hFa : F a ≠ 0 := (mul_pos hga (Complex.normSq_pos.mpr (by rw [hCa]; exact hR))).ne'
  have hi : 0 < ∫ y : ℝ, F y :=
    hF.integral_pos_of_hasCompactSupport_nonneg_nonzero hFc hF0 hFa
  have hEq : orderProbe 1 ψ ν = ∫ y : ℝ, (F y : ℂ) := by
    unfold orderProbe
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    apply ae_of_all _
    intro y
    by_cases hy : y ∈ Ioi (0:ℝ)
    · rw [Set.indicator_of_mem hy]
      have hypos : 0 < y := hy
      by_cases hclip : a/2 ≤ y
      · have he : C y = R y := by simp [C,max_eq_left hclip]
        change ((y⁻¹)^2 : ℝ) • (star (ψ y)*R y) = (F y : ℂ)
        rw [← he]
        dsimp only [ψ,F]
        simp only [Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        calc
          _ = ((↑(y⁻¹ ^ 2) : ℂ) * ↑(g y * y ^ 2)) *
              (C y * starRingEnd ℂ (C y)) := by ring
          _ = (F y : ℂ) := by
            rw [Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1
            dsimp only [F]
            field_simp [hypos.ne']
      · have hz : g y = 0 := by
          by_contra hne
          exact hclip (hgs hne).1
        simp [ψ,F,hz]
    · rw [Set.indicator_of_notMem hy]
      have hz : g y = 0 := by
        by_contra hne
        exact hy (lt_of_lt_of_le (by positivity) (hgs hne).1)
      simp [F,hz]
  refine ⟨ψ,hψ,hcψ,hpψ,?_⟩
  change orderProbe 1 ψ ν ≠ 0
  rw [hEq,integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hi.ne'

end
end ImbalancedChen.Part3.M001
#print axioms ImbalancedChen.Part3.M001.actual_maass_common_probe_exists
