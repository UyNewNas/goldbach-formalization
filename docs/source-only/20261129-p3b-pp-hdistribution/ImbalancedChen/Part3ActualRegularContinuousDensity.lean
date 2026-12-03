import ImbalancedChen.Part3ActualContinuousPacketSpectrum
import ImbalancedChen.Part3ActualNativeRPacketDensity

/-! The original signed dyadic row and full native-cusp mass in the two
continuous large-sieve conventions. -/
namespace ImbalancedChen.Part3.OriginalContinuousCuspGram20261110

noncomputable section
open scoped BigOperators
open ActualCuspDenominatorClasses20261110

def nativeMass (N : ℕ) [NeZero N] (X : Parameters N → ℂ) : ℝ :=
  ∑ a : Parameters N,‖X a‖^2/(4*Real.pi)

end
end ImbalancedChen.Part3.OriginalContinuousCuspGram20261110

namespace ImbalancedChen.Part3.OriginalRegularPacketTest20261113

noncomputable section
open scoped BigOperators
open ActualContinuousClassFourier20261110 ActualCuspDenominatorClasses20261110
open OriginalContinuousClassRemoval20261110 OriginalContinuousCuspGram20261110
open GeometricCriticalEisenstein20261123

def mark (neg : Bool) : ℕ ↪ ℤ where
  toFun n := if neg then -(n:ℤ) else (n:ℤ)
  inj' := by cases neg <;> intro a b h <;> simp_all

@[simp] theorem mark_natAbs (neg : Bool) (n : ℕ) : (mark neg n).natAbs=n := by
  cases neg <;> simp [mark]

theorem mark_abs (neg : Bool) (n : ℕ) : |((mark neg n:ℤ):ℝ)|=(n:ℝ) := by
  cases neg <;> simp [mark]

def Dyadic (L : ℝ) (S : Finset ℕ) : Prop := ∀ n∈S,L<(n:ℝ) ∧ (n:ℝ)≤2*L

theorem mark_ne {L : ℝ} (hL : 0<L) (S : Finset ℕ) (band : Dyadic L S) (neg : Bool) :
    ∀ n∈S,mark neg n≠0 := by
  intro n hn hz
  have s := hL.trans (band n hn).1
  have e := congrArg Int.natAbs hz
  simp only [mark_natAbs,Int.natAbs_zero] at e
  simp [e] at s

variable (N : ℕ) [NeZero N]

def nativeRow (one neg : Bool) (S : Finset ℕ) (a : ℕ→ℂ) (b : Parameters N) (t : ℝ) : ℂ :=
  markedRow S a (mark neg) (fun m => nativeR b one m t)

def lineMass (one neg : Bool) (S : Finset ℕ) (a : ℕ→ℂ) (t : ℝ) : ℝ :=
  nativeMass N (fun b => nativeRow N one neg S a b t)

/-- The printed coefficient on the identical positive label and signed index. -/
def printedRow (one neg : Bool) (S : Finset ℕ) (a : ℕ → ℂ)
    (b : Parameters N) (t : ℝ) : ℂ :=
  markedRow S a (mark neg) (fun n => printedR b one n t)

end
end ImbalancedChen.Part3.OriginalRegularPacketTest20261113

namespace ImbalancedChen.Part3.OriginalRegularBaseCumulative20261113

noncomputable section
open Set MeasureTheory
open scoped BigOperators
open ActualCuspDenominatorClasses20261110 OriginalContinuousClassRemoval20261110
open OriginalContinuousCuspGram20261110 OriginalRegularPacketTest20261113
open GeometricCriticalEisenstein20261123

variable (N : ℕ) [NeZero N]

def lineTerm (one neg : Bool) (S : Finset ℕ) (a : ℕ→ℂ) (t : ℝ) : ℝ :=
  lineMass N one neg S a t/Real.cosh (Real.pi*t)

/-- The full finite sum over the original incoming cusp family. -/
def printedLineTerm (one neg : Bool) (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ b : Parameters N, ‖printedRow N one neg S a b t‖ ^ 2 / Real.pi

theorem printedLineTerm_eq_four (one neg : Bool) {L : ℝ} (hL : 0 < L)
    (S : Finset ℕ) (a : ℕ → ℂ) (band : Dyadic L S) (t : ℝ) :
    printedLineTerm N one neg S a t = 4 * lineTerm N one neg S a t := by
  classical
  have nz (n : ℤ) (hn : n ∈ S.map (mark neg)) : n ≠ 0 := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hn
    exact mark_ne hL S band neg k hk
  have mapRow (R : ℤ → ℂ) : markedRow S a (mark neg) R =
      ∑ n ∈ S.map (mark neg), a n.natAbs * R n := by
    simp only [markedRow, Finset.sum_map, mark_natAbs]
  unfold printedLineTerm lineTerm lineMass nativeMass
  rw [Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  change ‖printedRow N one neg S a b t‖ ^ 2 / Real.pi =
    4 * (‖nativeRow N one neg S a b t‖ ^ 2 / (4 * Real.pi) / Real.cosh (Real.pi*t))
  unfold printedRow nativeRow
  rw [mapRow, mapRow, div_div]
  exact nativeR_packet_density N b one _ (fun n => a n.natAbs) nz t

/-- The same conversion on the interval of the original cumulative sieve. -/
theorem printedLineTerm_band (one neg : Bool) {L : ℝ} (hL : 0 < L)
    (S : Finset ℕ) (a : ℕ → ℂ) (band : Dyadic L S) (T : ℝ) :
    (IntegrableOn (printedLineTerm N one neg S a) (Icc (-T) T) ↔
      IntegrableOn (lineTerm N one neg S a) (Icc (-T) T)) ∧
    (∫ t in Icc (-T) T, printedLineTerm N one neg S a t) =
      4 * ∫ t in Icc (-T) T, lineTerm N one neg S a t := by
  have eq : printedLineTerm N one neg S a = fun t => 4 * lineTerm N one neg S a t :=
    funext (printedLineTerm_eq_four N one neg hL S a band)
  rw [eq]
  exact ⟨integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0)) _,
    integral_const_mul _ _⟩

end
end ImbalancedChen.Part3.OriginalRegularBaseCumulative20261113
