import ImbalancedChen.P5HBLogFourierSlots
import ImbalancedChen.P5ActualHBSelectedGroupProduct
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace ImbalancedChen.P5Z.HBLogChartExtension
noncomputable section
open Classical MeasureTheory
open scoped BigOperators ContDiff SchwartzMap
open HBLogFourierSlots SmoothChartHBDyadicPartition

/-- The real original-group product, keeping each HB occurrence labelled. -/
def groupValue {m k : ℕ} (owner : Fin m → Fin k) (U : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (a : Fin k) : ℝ :=
  ∏ b ∈ Finset.univ.filter (fun b => owner b = a), U b * Real.exp (u b)

private theorem groupValue_contDiff {m k : ℕ} (owner : Fin m → Fin k)
    (U : Fin m → ℝ) (a : Fin k) :
    ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin m) => groupValue owner U u a) := by
  unfold groupValue
  apply contDiff_prod
  intro b hb
  exact contDiff_const.mul (Real.contDiff_exp.comp
    ((PiLp.proj 2 ℝ (fun _ : Fin m => ℝ) b).contDiff))

private theorem groupValue_logPoint {m k : ℕ} (owner : Fin m → Fin k)
    (U : Fin m → ℝ) (p : Fin m → ℕ) (hU : ∀ b, 0 < U b) (hp : ∀ b, 0 < p b)
    (a : Fin k) :
    groupValue owner U (logPoint U p) a =
      ((∏ b ∈ Finset.univ.filter (fun b => owner b = a), p b : ℕ) : ℝ) := by
  unfold groupValue
  push_cast
  apply Finset.prod_congr rfl
  intro b hb
  change U b * Real.exp (Real.log ((p b : ℝ) / U b)) = _
  rw [Real.exp_log (div_pos (by exact_mod_cast hp b) (hU b))]
  field_simp

private theorem logPoint_norm {m : ℕ} (U : Fin m → ℝ) (p : Fin m → ℕ)
    (hU : ∀ b, 0 < U b)
    (hrect : ∀ b, U b ≤ (p b : ℝ) ∧ (p b : ℝ) ≤ 2 * U b) :
    ‖logPoint U p‖ ≤ (m : ℝ) + 1 := by
  have hcoord (b : Fin m) : ‖(logPoint U p) b‖ ≤ 1 := by
    change |Real.log ((p b : ℝ) / U b)| ≤ 1
    have hlow : 1 ≤ (p b : ℝ) / U b := (le_div_iff₀ (hU b)).2 (by simpa using (hrect b).1)
    have hhigh : (p b : ℝ) / U b ≤ 2 := (div_le_iff₀ (hU b)).2 (hrect b).2
    rw [abs_of_nonneg (Real.log_nonneg hlow)]
    exact (Real.log_le_log (zero_lt_one.trans_le hlow) hhigh).trans
      (by have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith)
  rw [EuclideanSpace.norm_eq]
  apply (Real.sqrt_le_iff (by positivity : 0 ≤ (m : ℝ) + 1)).2
  calc
    _ ≤ ∑ _b : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun b _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (hcoord b) 2).trans_eq (one_pow 2))
    _ = (m : ℝ) := by simp
    _ ≤ ((m : ℝ) + 1)^2 := by nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

/-- The original group chart factors and complete smooth trim pulled back
to the individual HB logarithmic coordinates. A fixed bump is identically
one on the entire retained dyadic rectangle. The real profiles here must
be instantiated by the production W chart (including its reciprocal-log
extension); the equality does not assert arbitrary integer weights smooth. -/
theorem exists_chart_log_extension {m k : ℕ}
    (owner : Fin m → Fin k) (U : Fin m → ℝ) (hU : ∀ b, 0 < U b)
    (R : Fin k → ℝ) (psi w : Fin k → ℝ → ℂ)
    (hpsi : ∀ a, ContDiff ℝ ∞ (psi a))
    (hw : ∀ a, ContDiff ℝ ∞ (w a))
    (G : (Fin k → ℝ) → ℂ) (hG : ContDiff ℝ ∞ G)
    (T : ℝ) :
    ∃ f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      tsupport f ⊆ Metric.closedBall 0 ((m : ℝ) + 2) ∧
      ∀ p : Fin m → ℕ,
        (∀ b, U b ≤ (p b : ℝ) ∧ (p b : ℝ) ≤ 2 * U b) →
        let n := fun a => ∏ b ∈ Finset.univ.filter (fun b => owner b = a), p b
        f (logPoint U p) =
          (∏ a : Fin k, chartWeight (psi a) (R a) (fun l => w a (l : ℝ)) (n a)) *
            G (fun a => (n a : ℝ)) *
            (Real.smoothTransition ((∏ a : Fin k, (n a : ℝ)) / T - 1) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin m)
  let bump : ContDiffBump (0 : E) :=
    ⟨(m : ℝ)+1,(m : ℝ)+2,by positivity,by linarith⟩
  let v := fun u : E => groupValue owner U u
  let prof := fun u : E =>
    (∏ a : Fin k, psi a (v u a / R a) * w a (v u a)) *
      G (v u) * (Real.smoothTransition ((∏ a : Fin k, v u a) / T - 1) : ℂ)
  have hv : ∀ a, ContDiff ℝ ∞ (fun u => v u a) := groupValue_contDiff owner U
  have hvc : ContDiff ℝ ∞ v := contDiff_pi.mpr hv
  have hprod : ContDiff ℝ ∞ (fun u => ∏ a : Fin k, v u a) :=
    contDiff_prod (fun a _ => hv a)
  have htrim : ContDiff ℝ ∞ (fun u : E =>
      (Real.smoothTransition ((∏ a : Fin k, v u a) / T - 1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((hprod.div_const T).sub contDiff_const))
  have hprof : ContDiff ℝ ∞ prof :=
    ((contDiff_prod (fun a _ => (hpsi a |>.comp ((hv a).div_const (R a))).mul
      (hw a |>.comp (hv a)))).mul (hG.comp hvc)).mul htrim
  let F := fun u : E => (bump u : ℂ) * prof u
  have hF : ContDiff ℝ ∞ F :=
    (Complex.ofRealCLM.contDiff.comp bump.contDiff).mul hprof
  have hsub : Function.support F ⊆ Metric.closedBall (0 : E) ((m : ℝ)+2) := by
    intro u hu
    by_contra hn
    have hd : bump.rOut ≤ dist u 0 := by
      change (m : ℝ)+2 ≤ dist u 0
      exact le_of_lt (lt_of_not_ge (fun hh => hn (Metric.mem_closedBall.mpr hh)))
    exact hu (by simp [F,bump.zero_of_le_dist hd])
  have hc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact isCompact_closedBall hsub
  refine ⟨hc.toSchwartzMap hF, ?_, ?_⟩
  · exact closure_minimal hsub isClosed_closedBall
  · intro p hp
    have hpos (b : Fin m) : 0 < p b := by
      exact_mod_cast (hU b).trans_le (hp b).1
    have hb : bump (logPoint U p) = 1 := bump.one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall,dist_zero_right,bump] using logPoint_norm U p hU hp)
    have he : v (logPoint U p) = fun a =>
        ((∏ b ∈ Finset.univ.filter (fun b => owner b = a), p b : ℕ) : ℝ) := by
      funext a
      exact groupValue_logPoint owner U p hU hpos a
    change F (logPoint U p) = _
    simp only [F,prof,hb,Complex.ofReal_one,one_mul,he,chartWeight]

end
end ImbalancedChen.P5Z.HBLogChartExtension
