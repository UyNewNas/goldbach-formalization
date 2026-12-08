import ImbalancedChen.Part3ActualHolomorphicTrace

/-!
One private original-consumer check. The new actual H theorem supplies
exactly its weighted-norm summability and its original holSpectrum sum.
The original Maass summability, native continuous integrability, and full
native geometric trace identity remain explicit inputs. This is not a
construction of the complete classical spectral instance or F041 root.
-/
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203

noncomputable section
open MeasureTheory Complex
open scoped BigOperators ENNReal
open ActualCuspDenominatorClasses20261110 (Parameters)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open OriginalHolomorphicWeightSum20261112 (holSpectrum)
open scoped OriginalHolomorphicPeterssonSpace20261112
attribute [local instance] cuspMeasurable cuspSingleton sumSingleton
  holomorphicMeasurable holomorphicSingleton

private theorem checked_original_holomorphic_trace
    (N : ℕ) [NeZero N]
    {M E : Type*} [Countable M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype E]
    (t : M → ℝ) (RM : Bool → M → ℤ → ℂ)
    (level : E → ℕ+) (lambda : E → ℝ) (RE : Bool → E → ℤ → ℂ)
    (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y)
    {m : ℤ} (hm : m ≠ 0) {n : ℕ} (hn : 0 < n) :
    let z : ℕ+ := ⟨N, NeZero.pos N⟩
    let G := regularAtom (z := z) t (holomorphicWeight N)
      RM (holomorphicRow N) (decide (m < 0)) ell Y m n
    Summable (fun v : M =>
      (1 / Real.cosh (Real.pi * t v)) * ‖G (.inl v)‖) →
    (∀ b : Parameters N, Integrable (nativeContinuous b ell Y m n)) →
    geometry z ell Y m n =
      (∑' v : M,
        ((1 / Real.cosh (Real.pi * t v) : ℝ) : ℂ) * G (.inl v)) +
      (if 0 < m then holSpectrum N n m.natAbs (spectralTest ell Y) else 0) +
      ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        (∑ b : Parameters N, ∫ s, nativeContinuous b ell Y m n s) +
      exceptionalSum level lambda RE z ell Y m n →
    Integrable G (regularMeasure t) ∧
      geometry z ell Y m n =
        (∫ v, G v ∂regularMeasure t) +
          exceptionalSum level lambda RE z ell Y m n := by
  classical
  intro z G hMaass hContinuous hGeometry
  obtain ⟨hHolNorm, hHolSum⟩ :=
    holomorphic_trace_sum N t RM ell hY hm hn
  have hSource : sourceTrace z t (holomorphicWeight N) RM (holomorphicRow N)
      level lambda RE ell Y m n := by
    refine ⟨hMaass, hHolNorm, hContinuous, ?_⟩
    rw [hHolSum]
    exact hGeometry
  exact termwise_trace z t (holomorphicWeight N) RM (holomorphicRow N)
    level lambda RE ell Y hm hn hSource

end
end ImbalancedChen.Part3.M001.F041Drappeau20261203
