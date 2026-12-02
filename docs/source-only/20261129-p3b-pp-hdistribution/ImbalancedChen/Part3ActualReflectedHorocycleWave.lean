import ImbalancedChen.Part3ActualIncompleteCriticalColumnNorms
import ImbalancedChen.Part3ActualCompactHeightMellinMoments

/-! The original reflected wave on the actual angular Hilbert space. -/
namespace ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112

noncomputable section
open Set Filter MeasureTheory Complex Matrix
open scoped MatrixGroups UpperHalfPlane BigOperators
open SmoothZeroHeightSeedProfiles20261026b AngularFourierUnitary20261026b
open ActualIncompleteCriticalColumns20261110 ActualCriticalScatteringEntry20261110
open ActualCriticalScatteringUnitarity20261110 ActualCharacterCuspExpansion20261110
open ActualCriticalCuspEvaluation20261110

private theorem reflected_measure :
    MeasurePreserving (fun t : ℝ => -t) angularMeasure angularMeasure :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).smul_measure _

private def reverseWave (ψ : SmoothHeightSeed) : AngularL2 :=
  Lp.compMeasurePreserving (fun t : ℝ => -t) reflected_measure (waveVector ψ)

private theorem reverse_ae (ψ : SmoothHeightSeed) :
    reverseWave ψ =ᵐ[angularMeasure] fun t => wave ψ (-t) :=
  (Lp.coeFn_compMeasurePreserving _ reflected_measure).trans
    (reflected_measure.quasiMeasurePreserving.ae_eq_comp (waveVector_ae ψ))

private theorem scattering_cont (N : ℕ) [NeZero N] (a b : CuspRowClass N) :
    Continuous (fun t : ℝ => scatteringMatrix N t a b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have T := (critical_parameters t).2
  exact ((continuedEntry_regularity N (NeZero.pos N) (classFrame a) (classFrame b)).2 _
    T.1 T.2.2).continuousAt.comp (show Continuous criticalPoint by unfold criticalPoint; fun_prop).continuousAt

private def reflectedValue (N : ℕ) [NeZero N] (a b : CuspRowClass N) (ψ : SmoothHeightSeed) (t : ℝ) :=
  star (scatteringMatrix N t a b)*wave ψ (-t)

private theorem reflected_memLp (N : ℕ) [NeZero N] (a b : CuspRowClass N) (ψ : SmoothHeightSeed) :
    MemLp (reflectedValue N a b ψ) 2 angularMeasure := by
  have H : MemLp (fun t : ℝ => wave ψ (-t)) 2 angularMeasure :=
    MemLp.ae_eq (reverse_ae ψ) (Lp.memLp (reverseWave ψ))
  apply H.of_le ((scattering_cont N a b).star.aestronglyMeasurable.mul H.1)
  exact ae_of_all _ (fun t => by
    change ‖star (scatteringMatrix N t a b) * wave ψ (-t)‖ ≤ ‖wave ψ (-t)‖
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm_le N t a b))

def reflectedVector (N : ℕ) [NeZero N] (a b : CuspRowClass N) (ψ : SmoothHeightSeed) : AngularL2 :=
  (reflected_memLp N a b ψ).toLp _

theorem reflected_norm_le (N : ℕ) [NeZero N] (a b : CuspRowClass N) (ψ : SmoothHeightSeed) :
    ‖reflectedVector N a b ψ‖ ≤ ‖waveVector ψ‖ := by
  have H : ‖reflectedVector N a b ψ‖ ≤ ‖reverseWave ψ‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(reflected_memLp N a b ψ).coeFn_toLp,reverse_ae ψ] with t ht hu
    rw [show reflectedVector N a b ψ t = _ from ht,hu,reflectedValue,norm_mul,norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm_le N t a b)
  exact H.trans_eq ((Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) _ reflected_measure).norm_map _)

end
end ImbalancedChen.Part3.ActualHorocycleSynthesisBound20261112
