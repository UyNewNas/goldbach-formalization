import ImbalancedChen.P4AOriginalNewFifthMean
import ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePreservation
import ImbalancedChen.P1Full87ActualCompilerPayment

/-!
SOURCE ONLY / UNCOMPILED. S1 exact G3 union instantiation, not a density
endpoint or a G3 gain proof. Reuse existing fourth admission and actual
union first-coordinate separation; use the same d in both paid suppliers.
Do not import into production before compatible source/object audit.
-/
namespace ImbalancedChen.P4AStageOneUnionFallbackPaymentCandidate
noncomputable section
open P4AOriginalNewFifthUnion (data)
open P1HistoricalFifthFiniteFallbackArchivePreservation (raw5)
open P1Full87ActualCompilerPayment (count)
open P1Full87ActualCompilerReads (keep tag)
open P4AFull87PhysicalReserveFromRate (WallRate)

/-- The actual union changes only J5/rows5. The original admission test
still certifies all licensed fourth rows. -/
private theorem fourth_geometry (e : ℚ) (q : ℕ) (a : ℝ) :
    ∀ r ∈ (data e q a).rows4, (data e q a).licensed4 r → r.Geometry := by
  intro r _ hr
  exact P5OriginalFourthFifthSourceInputs.originalAdmission4_geometry r hr

/-- Reuse the actual old+new union's own separation, not the old bank's
geometry theorem applied to a different J5/rows5. -/
private theorem fifth_geometry (e : ℚ) (q : ℕ) (a : ℝ) :
    ∀ r ∈ (data e q a).rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible
        (data e q a).e (data e q a).chi (data e q a).m
        (data e q a).omega (data e q a).J5 r t →
        t 0 ≤ VariableEnvelope.mu := by
  intro r hr t ht
  exact (P4AOriginalNewFifthMean.eligible_first_lt_mu e q a r hr t ht).le

/-- The unchanged arbitrary-data fallback payment is instantiated at
the actual G3 union, with the original positive mesh buffer e/20. -/
theorem exists_union_fifth_raw_density_payment
    (e : ℚ) (q : ℕ) (a eta : ℝ)
    (he : 0 < (e : ℝ)) (hes : (e : ℝ) < (3/256 : ℝ)/100)
    (heta : 0 < eta) :
    let d := data e q a
    ∃ m N0 : ℕ, 2 ≤ m ∧ 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
      |(raw5 d m N false - raw5 d m N true) *
        Real.log (N : ℝ) / singularSeries N| < eta := by
  have hchi : (data e q a).chi < ((data e q a).e : ℝ)/10 := by
    change (e : ℝ)/20 < (e : ℝ)/10
    linarith only [he]
  exact P1HistoricalFifthFiniteFallbackArchivePreservation.exists_fifth_raw_density_payment
    (data e q a) he hes hchi (fourth_geometry e q a)
    (fifth_geometry e q a) eta heta

/-- On the same actual union, the finite native wall catalogue is
available without a caller-supplied geometry condition. This is not
a second reserve or an assertion of the final tagged density. -/
theorem union_actual_compiler_rate (delta : ℝ) (n : ℕ)
    (e : ℚ) (q : ℕ) (a : ℝ) (he : 0 ≤ e) (m : ℕ) :
    let d := data e q a
    WallRate (count n d m) (keep delta n d m) (tag delta n d m) := by
  exact P1Full87ActualCompilerPayment.actual_rate delta n (data e q a) he
    (fourth_geometry e q a) (fifth_geometry e q a) m

end
end ImbalancedChen.P4AStageOneUnionFallbackPaymentCandidate

#print axioms ImbalancedChen.P4AStageOneUnionFallbackPaymentCandidate.exists_union_fifth_raw_density_payment
#print axioms ImbalancedChen.P4AStageOneUnionFallbackPaymentCandidate.union_actual_compiler_rate
