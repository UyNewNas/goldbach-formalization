import ImbalancedChen.Part3Gamma0FiniteCarrierExactMeasure
import ImbalancedChen.Part3Gamma0QuotientCellPushforward
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
The genuine constant mode in the actual finite-volume Gamma0 quotient L2.
The original quotient pushforward has positive finite mass, equal to the
actual subgroup index times the actual modular fundamental-domain volume.
The constant function belongs to L2, is nonzero, and has squared norm equal
to that physical quotient volume.

-/

namespace ImbalancedChen.Part3.Gamma0ActualConstantMode20261025a

noncomputable section
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane
open Gamma0FiniteMeasureCarrier20261024z Gamma0FiniteCarrierExactMeasure20261024zz
open ModularFundamentalFiniteMeasure20261024z Gamma0QuotientCellPushforward20261025a

abbrev QuotientL2 (N : ℕ) [NeZero N] := Lp ℂ 2 (carrierPushforward N)

theorem quotient_mass_exact (N : ℕ) [NeZero N] :
    carrierPushforward N univ=((CongruenceSubgroup.Gamma0 N).index:ℝ≥0∞)*
      (volume : Measure UpperHalfPlane) modularFD := by
  rw [carrierPushforward,cellPushforward_univ,gamma0Carrier_measure_eq_index]

theorem quotient_mass_pos (N : ℕ) [NeZero N] : 0<carrierPushforward N univ := by
  have hi : 0<(CongruenceSubgroup.Gamma0 N).index :=
    Nat.pos_of_ne_zero (CongruenceSubgroup.Gamma0 N).index_ne_zero_of_finite
  have hiE : (0:ℝ≥0∞)<((CongruenceSubgroup.Gamma0 N).index:ℝ≥0∞) := by exact_mod_cast hi
  rw [quotient_mass_exact]
  exact ENNReal.mul_pos hiE.ne' modularFD_pos.ne'

def actualVolume (N : ℕ) [NeZero N] : ℝ := (carrierPushforward N).real univ

theorem actualVolume_pos (N : ℕ) [NeZero N] : 0<actualVolume N :=
  ENNReal.toReal_pos (quotient_mass_pos N).ne' (carrierPushforward_finite N).ne

local instance quotientFiniteMeasure (N : ℕ) [NeZero N] : IsFiniteMeasure (carrierPushforward N) where
  measure_univ_lt_top := carrierPushforward_finite N

theorem constant_memLp_two (N : ℕ) [NeZero N] :
    MemLp (fun _ : Gamma0OrbitSpace N => (1:ℂ)) 2 (carrierPushforward N) := memLp_const 1

/-- The literal constant one, represented canonically in the actual L2. -/
def constantL2 (N : ℕ) [NeZero N] : QuotientL2 N :=
  indicatorConstLp 2 MeasurableSet.univ (carrierPushforward_finite N).ne (1:ℂ)

theorem constantL2_ae (N : ℕ) [NeZero N] :
    (constantL2 N : Gamma0OrbitSpace N → ℂ)=ᵐ[carrierPushforward N] (fun _ => 1) := by
  simpa only [constantL2,Set.indicator_univ] using
    (indicatorConstLp_coeFn (p := 2) (μ := carrierPushforward N)
      (s := Set.univ) (c := (1:ℂ)) (hs := MeasurableSet.univ)
      (hμs := (carrierPushforward_finite N).ne))

theorem constantL2_eq_toLp (N : ℕ) [NeZero N] :
    constantL2 N=(constant_memLp_two N).toLp (fun _ => (1:ℂ)) :=
  Lp.ext ((constantL2_ae N).trans (constant_memLp_two N).coeFn_toLp.symm)

theorem constantL2_inner (N : ℕ) [NeZero N] (f : QuotientL2 N) :
    inner ℂ (constantL2 N) f=∫ q,f q ∂carrierPushforward N := by
  simpa only [constantL2,Measure.restrict_univ] using
    (L2.inner_indicatorConstLp_one MeasurableSet.univ (carrierPushforward_finite N).ne f)

theorem constantL2_inner_self (N : ℕ) [NeZero N] :
    inner ℂ (constantL2 N) (constantL2 N)=(actualVolume N:ℂ) := by
  rw [constantL2_inner, integral_congr_ae (constantL2_ae N)]
  simp only [integral_const, Complex.real_smul, mul_one, actualVolume]

theorem constantL2_norm_sq (N : ℕ) [NeZero N] : ‖constantL2 N‖^2=actualVolume N := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), constantL2_inner_self]
  exact Complex.ofReal_re _

theorem constantL2_ne_zero (N : ℕ) [NeZero N] : constantL2 N≠0 := by
  intro hz
  have hpos := actualVolume_pos N
  rw [← constantL2_norm_sq N,hz,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0)] at hpos
  exact (lt_irrefl (0:ℝ)) hpos

end
end ImbalancedChen.Part3.Gamma0ActualConstantMode20261025a
