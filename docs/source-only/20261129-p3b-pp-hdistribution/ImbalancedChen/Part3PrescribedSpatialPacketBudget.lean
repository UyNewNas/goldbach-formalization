import ImbalancedChen.Part3PrescribedProbeSpatialL2

namespace ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202

noncomputable section

open MeasureTheory
open Gamma0QuotientCellPushforward20261025a
open ActualContinuousPoincarePairing20261110
open PrescribedLogTensorWindows20261112
open OriginalContinuousPoincarePackets20261110 (scaledSeed)

private theorem finite_sum_ae {N : ℕ} [NeZero N] {ι : Type*}
    (s : Finset ι) (F : ι → Lp ℂ 2 (carrierPushforward N))
    (f : ι → Gamma0OrbitSpace N → ℂ)
    (h : ∀ b, ⇑(F b) =ᵐ[carrierPushforward N] f b) :
    ⇑(∑ b ∈ s, F b) =ᵐ[carrierPushforward N] fun u => ∑ b ∈ s, f b u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (carrierPushforward N)] with u hu
    change ((0 : Lp ℂ 2 (carrierPushforward N)) : Gamma0OrbitSpace N → ℂ) u = 0 at hu
    simpa only [Finset.sum_empty] using hu
  | @insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    filter_upwards [Lp.coeFn_add (F b) (∑ t ∈ s, F t), h b, ih] with u hu h₁ h₂
    simpa only [Pi.add_apply, h₁, h₂] using hu

/-- The finite spatial packet budget for the exact original probes, signed
indices, and conjugate weights. -/
theorem original_spatial_packet_budget (N : ℕ) [NeZero N] (one right : Bool)
    (S : Finset ℕ) (w : ℕ → ℂ) (ind : ℕ → ℤ) (hn : ∀ b ∈ S, ind b ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i k : ℤ) (F : Lp ℂ 2 (carrierPushforward N)),
      (⇑F =ᵐ[carrierPushforward N] fun u =>
        ∑ b ∈ S, star (w b) * originalPoincare N one (ind b)
          (scaledSeed (ind b) (if right then rightPattern i k else pattern i k)) u) →
      ‖F‖ ≤ C * Real.exp (12 * |(i : ℝ)|) := by
  classical
  refine ⟨∑ b : S, ‖w b‖ * prescribedProbeL2Constant N (ind b), ?_, ?_⟩
  · exact Finset.sum_nonneg fun b _ =>
      mul_nonneg (norm_nonneg _) (prescribedProbeL2Constant_nonneg N (ind b))
  intro i k F hF
  let φ := if right then rightPattern i k else pattern i k
  let f (b : S) := originalPoincare N one (ind b) (scaledSeed (ind b) φ)
  let A (b : S) : Lp ℂ 2 (carrierPushforward N) :=
    (original_prescribed_probe_memLp N (hn b b.property) one right i k).toLp (f b)
  have hA (b : S) : ⇑(A b) =ᵐ[carrierPushforward N] f b :=
    (original_prescribed_probe_memLp N (hn b b.property) one right i k).coeFn_toLp
  have hSum := finite_sum_ae (N := N) (Finset.univ : Finset S)
    (fun b => star (w b) • A b) (fun b u => star (w b) * f b u) (fun b => by
      filter_upwards [Lp.coeFn_smul (star (w b)) (A b), hA b] with u hu hv
      simpa only [Pi.smul_apply, smul_eq_mul, hv] using hu)
  have hEq : F = ∑ b : S, star (w b) • A b := by
    apply Lp.ext
    apply hF.trans
    filter_upwards [hSum] with u hu
    change (∑ b ∈ S, star (w b) * originalPoincare N one (ind b) (scaledSeed (ind b) φ) u) = _
    rw [← Finset.sum_coe_sort S
      (fun b : ℕ => star (w b) * originalPoincare N one (ind b) (scaledSeed (ind b) φ) u)]
    exact hu.symm
  rw [hEq, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro b _
  rw [norm_smul, norm_star, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (original_prescribed_probe_L2_bound N (hn b b.property) one right i k (A b) (hA b))
    (norm_nonneg _)

end

end ImbalancedChen.Part3.PrescribedProbeSpatialOverlap20261202
