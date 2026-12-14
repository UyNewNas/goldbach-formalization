import ImbalancedChen.F043V4AtlasTailAssembly

/-!
F043.11.rev1. SOURCE CANDIDATE.
The single actual Fourier cutoff uses the global linear scale, whereas
the manuscript SW receiver uses a local complete scale.  Pay only fixed
logarithmic powers, with the exponent chosen before N and the atom.
No new frequency or phase is substituted.
-/
namespace ImbalancedChen.P5Z.F043V4RetainedFrequency
noncomputable section
open Classical Filter
open ImbalancedChen
open ActualHBPostModulusLogCutoff (selectedCutoff paymentExponent)
open CompleteProductTailDivisorBudgets (logScale)
open F043V4CommonBetaTail (commonCutoff)
open F043V4AtlasTailAssembly (globalFactor globalX)
open AdmissibleAllRankIntegerGeometricFamily
open F043V4AllGroupLiveWindow (retained_frequency_local)

def cutoffOrder (K accuracy E : ℕ) : ℕ :=
  accuracy+7*K+E+paymentExponent (6*K) 0+3

theorem commonCutoff_eq_pow (K accuracy E : ℕ) (X : ℝ) :
    commonCutoff K X accuracy E=logScale X^cutoffOrder K accuracy E := by
  rfl

/-- Fixed constant multiplication of N and the finite factor 2^P
are absorbed once into an additional logarithmic power. -/
theorem cutoff_le_global_log {C : ℝ} (hC : 1≤C) {N : ℕ} (hN : 0<N)
    (K accuracy E : ℕ)
    (hlog : 1+Real.log (7*C)≤Real.log (N:ℝ))
    (hpow : (2:ℝ)^cutoffOrder K accuracy E≤Real.log (N:ℝ)) :
    commonCutoff K (C*N) accuracy E≤
      Real.log (N:ℝ)^(cutoffOrder K accuracy E+1) := by
  have hNp : (0:ℝ)<N := by exact_mod_cast hN
  have hL : 0≤Real.log (N:ℝ) := (by positivity : 0≤(2:ℝ)^cutoffOrder K accuracy E).trans hpow
  have hCpos : 0<C := zero_lt_one.trans_le hC
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN
  have hCN : 1≤C*(N:ℝ) := one_le_mul hC hNr
  have hX : 0≤logScale (C*N) :=
    zero_le_one.trans (CompleteProductTailDivisorBudgets.logScale_one_le hCN)
  rw [commonCutoff_eq_pow]
  have hscale : logScale (C*N)≤2*Real.log (N:ℝ) := by
    unfold logScale
    rw [show 7*(C*(N:ℝ))=(7*C)*N by ring,
      Real.log_mul (by positivity : 7*C≠0) hNp.ne']
    linarith
  calc
    _≤(2*Real.log (N:ℝ))^cutoffOrder K accuracy E :=
      pow_le_pow_left₀ hX hscale _
    _=(2:ℝ)^cutoffOrder K accuracy E*Real.log (N:ℝ)^cutoffOrder K accuracy E := by
      rw [mul_pow]
    _≤Real.log (N:ℝ)*Real.log (N:ℝ)^cutoffOrder K accuracy E :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg hL _)
    _=_ := by rw [pow_succ,mul_comm]

/-- The original common cutoff is uniform in every retained atom.
No dependence on the sign or magnitude of its arithmetic discrepancy. -/
theorem exists_global_frequency_order {K : ℕ} (F : Family K) (accuracy E : ℕ) :
    ∃ N0 : ℕ, 2≤N0 ∧ ∀ N≥N0,
      commonCutoff K (globalX F N) accuracy E≤
        Real.log (N:ℝ)^(cutoffOrder K accuracy E+1) := by
  let C := globalFactor F
  have hC : 1≤C := by
    unfold C globalFactor
    exact one_le_mul (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
      (by linarith [le_max_left (1:ℝ) F.upper])
  let T := max (1+Real.log (7*C)) ((2:ℝ)^cutoffOrder K accuracy E)
  let N0 : ℕ := max 2 ⌈Real.exp T⌉₊
  refine ⟨N0,le_max_left _ _,?_⟩
  intro N hN
  have hN2 : 2≤N := (le_max_left _ _).trans hN
  have hNe : Real.exp T≤(N:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈Real.exp T⌉₊).trans hN)
  have hlog := Real.log_le_log (Real.exp_pos _) hNe
  rw [Real.log_exp] at hlog
  change commonCutoff K (C*N) accuracy E≤_
  exact cutoff_le_global_log hC (by omega) K accuracy E
    ((le_max_left _ _).trans hlog) ((le_max_right _ _).trans hlog)

/-- One further power transfers the actual retained global frequency
to the original SW local scale, using precisely the residue gate
N<=x^(1+kappa). -/
theorem retained_mode_SW_frequency {K : ℕ} (F : Family K) (accuracy E : ℕ)
    {N : ℕ} {x kappa xi : ℝ} (hN : 1<N) (hx : 1<x) (hk : kappa≤1)
    (hres : (N:ℝ)≤x^(1+kappa))
    (hlarge : (2:ℝ)^(cutoffOrder K accuracy E+1)≤Real.log x)
    (hcut : commonCutoff K (globalX F N) accuracy E≤
      Real.log (N:ℝ)^(cutoffOrder K accuracy E+1))
    (hxi : |xi|≤commonCutoff K (globalX F N) accuracy E) :
    |xi|≤Real.log x^(cutoffOrder K accuracy E+2) := by
  simpa only [Nat.add_assoc] using retained_frequency_local
    (cutoffOrder K accuracy E+1) hN hx hk hres hlarge (hxi.trans hcut)

#print axioms commonCutoff_eq_pow
#print axioms cutoff_le_global_log
#print axioms exists_global_frequency_order
#print axioms retained_mode_SW_frequency
end
end ImbalancedChen.P5Z.F043V4RetainedFrequency
