import ImbalancedChen.F075V4RawRev1
import ImbalancedChen.P5OriginalLowerGainOddResidual

/-!
F075.raw.rev1: actual odd residual / finite continuous source comparison.

The arithmetic side is the original, untruncated actualSmallRosserPlusDensity
at the actual quotient level. The approximant is a finite CONTINUOUS odd
source sum. The closed-parameter arithmetic supplier is reused without
changing its coefficients, gates, normalization, or covering cap.
This does not assert that a finite arithmetic rank truncation equals its
continuous counterpart, nor does it assert a signed PP bound.
Source candidate; strict compilation and replay pending.
-/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open Filter Topology Set
open scoped Classical BigOperators Topology
open MathlibNt.SieveTheory

/-- Finite positive odd source profile at the literal residual ratio. -/
def f075FiniteOddSourceProfile {k : ℕ} (m : ℕ) (lambda : ℝ)
    (t : Fin (k+1) → ℝ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) / t (Fin.last k)) *
    (1 + suzukiOddSourceUpperPartialSum m ((lambda - ∑ i, t i) / t (Fin.last k)))

/-- Uniform finite-source comparison on the ORIGINAL positive box.
One source truncation depth is chosen first and one large target threshold
second. Both are independent of the actual prime tuple and covering cap.
The strict legal condition is retained at the actual upper profile. -/
theorem exists_f075_actual_odd_residual_finite_source_threshold
    (k : ℕ) (a b lambda eta : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ m N : ℕ, m0 ≤ m → N0 ≤ N → Even N →
        ∀ cap : ℕ, (N : ℝ)^b ≤ (cap : ℝ) →
        ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b),
          (∑ i, actualPrimeTupleLog N p i) +
            actualPrimeTupleLog N p (Fin.last k) < lambda →
          |lowerGainPlusResidual N cap lambda p -
            f075FiniteOddSourceProfile m lambda (actualPrimeTupleLog N p)| < eta := by
  let C : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) / a
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall : 0 < eta / (2 * C) := by positivity
  have hsource := (Metric.tendstoUniformlyOn_iff.mp
    (f075_raw_rev1_actual_source_uniform_Ioc (lambda / a)))
      (eta / (2 * C)) hsmall
  obtain ⟨m1, hm1⟩ := eventually_atTop.mp hsource
  obtain ⟨N0, hN0, harith⟩ :=
    exists_lowerGainPlus_uniform_threshold k a b lambda ha (eta / 2) (half_pos heta)
  refine ⟨max 1 m1, le_max_left _ _, N0, hN0, ?_⟩
  intro m N hm hN hEven cap hcap p hp hlegal
  let t := actualPrimeTupleLog N p
  let u := t (Fin.last k)
  let s := (lambda - ∑ i, t i) / u
  have hN1 : 1 < N := by omega
  have ht : t ∈ logPrimeBox (fun _ : Fin (k+1) => a) (fun _ => b) :=
    ((mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mp hp).2
  have hcoord (i : Fin (k+1)) : a ≤ t i := (mem_logPrimeBox.mp ht i).1
  have hau : a ≤ u := hcoord (Fin.last k)
  have hu : 0 < u := ha.trans_le hau
  have hsum : 0 ≤ ∑ i, t i :=
    Finset.sum_nonneg (fun i _ => (ha.trans_le (hcoord i)).le)
  change (∑ i, t i) + u < lambda at hlegal
  have hlambda : 0 < lambda := by linarith
  have hs1 : 1 < s := by
    dsimp [s]
    apply (lt_div_iff₀ hu).mpr
    linarith
  have hsmax : s ≤ lambda / a := by
    dsimp [s]
    exact (div_le_div_of_nonneg_right (sub_le_self _ hsum) hu.le).trans
      (div_le_div_of_nonneg_left hlambda.le ha hau)
  have hs := hm1 m ((le_max_right 1 m1).trans hm) s ⟨hs1, hsmax⟩
  rw [Real.dist_eq] at hs
  have hA := harith N hN hEven cap hcap p hp hlegal.le
  change |lowerGainPlusResidual N cap lambda p - lowerGainPlusExtended lambda t| <
    eta / 2 at hA
  rw [lowerGainPlusExtended_eq_profile lambda t hu hlegal] at hA
  let c : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) / u
  have hc : 0 < c := by dsimp [c]; positivity
  have hcC : c ≤ C := by
    dsimp [c, C]
    exact div_le_div_of_nonneg_left (by positivity) ha hau
  have hB : |lowerGainPlusProfile lambda t - f075FiniteOddSourceProfile m lambda t| <
      eta / 2 := by
    change |c * suzukiContinuousUpperFactor s -
      c * (1 + suzukiOddSourceUpperPartialSum m s)| < eta / 2
    unfold suzukiContinuousUpperFactor
    rw [show c * (1 + suzukiProposition118SourceTPlus s) -
        c * (1 + suzukiOddSourceUpperPartialSum m s) =
        c * (suzukiProposition118SourceTPlus s -
          suzukiOddSourceUpperPartialSum m s) by ring,
      abs_mul, abs_of_pos hc]
    calc
      _ ≤ C * |suzukiProposition118SourceTPlus s -
          suzukiOddSourceUpperPartialSum m s| :=
        mul_le_mul_of_nonneg_right hcC (abs_nonneg _)
      _ < C * (eta / (2 * C)) := mul_lt_mul_of_pos_left hs hC
      _ = eta / 2 := by field_simp [hC.ne'] <;> ring
  change |lowerGainPlusResidual N cap lambda p - f075FiniteOddSourceProfile m lambda t| < eta
  exact (abs_sub_le _ (lowerGainPlusProfile lambda t) _).trans_lt (by linarith)

/-- The actual signed odd gain (parent minus child) is compared with the
finite source difference on the same prime tuple, with one common depth
and one common target threshold. No cancellation of different carriers
or replacement of a physical coefficient is used. -/
theorem exists_f075_actual_odd_gain_finite_source_threshold
    (k : ℕ) (a b parent child eta : ℝ) (ha : 0 < a) (heta : 0 < eta) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∃ N0 : ℕ, 2 ≤ N0 ∧
      ∀ m N : ℕ, m0 ≤ m → N0 ≤ N → Even N →
        ∀ cap : ℕ, (N : ℝ)^b ≤ (cap : ℝ) →
        ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k+1) => a) (fun _ => b),
          (∑ i, actualPrimeTupleLog N p i) +
            actualPrimeTupleLog N p (Fin.last k) < parent →
          (∑ i, actualPrimeTupleLog N p i) +
            actualPrimeTupleLog N p (Fin.last k) < child →
          |(lowerGainPlusResidual N cap parent p - lowerGainPlusResidual N cap child p) -
            (f075FiniteOddSourceProfile m parent (actualPrimeTupleLog N p) -
              f075FiniteOddSourceProfile m child (actualPrimeTupleLog N p))| < eta := by
  obtain ⟨mp, hmp, Np, hNp, hp⟩ :=
    exists_f075_actual_odd_residual_finite_source_threshold k a b parent
      (eta / 2) ha (half_pos heta)
  obtain ⟨mc, _hmc, Nc, _hNc, hc⟩ :=
    exists_f075_actual_odd_residual_finite_source_threshold k a b child
      (eta / 2) ha (half_pos heta)
  refine ⟨max mp mc, hmp.trans (le_max_left _ _),
    max Np Nc, hNp.trans (le_max_left _ _), ?_⟩
  intro m N hm hN hEven cap hcap p hpbox hparent hchild
  have ep := hp m N ((le_max_left _ _).trans hm)
    ((le_max_left _ _).trans hN) hEven cap hcap p hpbox hparent
  have ec := hc m N ((le_max_right _ _).trans hm)
    ((le_max_right _ _).trans hN) hEven cap hcap p hpbox hchild
  obtain ⟨epl, epu⟩ := abs_lt.mp ep
  obtain ⟨ecl, ecu⟩ := abs_lt.mp ec
  exact abs_lt.mpr ⟨by linarith only [epl, ecu], by linarith only [epu, ecl]⟩

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_actual_odd_residual_finite_source_threshold
#print axioms ImbalancedChen.P5OriginalRestoreThirdEnvelope.exists_f075_actual_odd_gain_finite_source_threshold
