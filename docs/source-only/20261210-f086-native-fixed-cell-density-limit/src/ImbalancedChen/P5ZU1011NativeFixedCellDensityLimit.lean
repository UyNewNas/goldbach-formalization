import ImbalancedChen.P5ZU1011OriginalSixteenJointNearCapModulusConvolution
import ImbalancedChen.ActualRosserUpperGeneralLimit

/-! F086 S1 isolated historical fixed-cell ordinary density limits.
Exact original declaration bodies; no new asymptotic premise. This
module is an alternative isolated provider of the retained declarations.
Do not coimport it with the original complete NativePrimeBoxDensity
module before unique-provider migration. -/

namespace ImbalancedChen.P5Z.U1011SameRhoNativePrimeBoxDensity
noncomputable section
open Set Classical Filter Topology
open scoped BigOperators
open MathlibNt.SieveTheory
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenStaticNativeCompiler (boxPolicy tupleTag selectedPolicy ownerBox)
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalSixteenJointNearCapModulusConvolution
open P5U1011JointOverlap

def cellDensity (p : Policy) (B : Box) (eta : ℚ) (N : ℕ) : ℝ :=
  actualSmallRosserPlusDensity N (Nat.ceil (rowZ p B eta N))
    (rowZ p B eta N) (rowD p B eta N)

def ownerDensity (n N : ℕ) (eta : ℚ) (v : LogFour) : ℝ :=
  let B := gridBox n (owner n v)
  cellDensity (boxPolicy B) B eta N

def ordinaryKeep (n N : ℕ) (t : Four) : Prop := tupleTag n N t ≠ 0

theorem ownerDensity_at_native_tuple (n N : ℕ) (eta : ℚ) (t : Four) :
    ownerDensity n N eta (coordinates N t) =
      actualSmallRosserPlusDensity N (Nat.ceil (Z n N eta t)) (Z n N eta t) (D n N eta t) := rfl

def ordinaryLimit (p : Policy) (B : Box) (eta : ℚ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) /
      (U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta : ℝ)) *
    suzukiContinuousUpperFactor
      ((U1011OriginalSixteenNearCapBoxProfiles.physicalResidual p B eta : ℝ) /
        (U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta : ℝ))

/-- The true residual/cutoff ratio is >1, derived from the actual all16
certificate and the max(2+rho,...) physical cutoff circuit. -/
theorem actual_cell_density_parameters (p : Policy) (B : Box) (eta : ℚ)
    (hB : B.Valid) (hw : 0 < B.lo 3) (hcert : wholeBoxEligibleTest p B = true) (heta : 0 < eta) :
    0 < (U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta : ℝ) ∧
      1 < (U1011OriginalSixteenNearCapBoxProfiles.physicalResidual p B eta : ℝ) /
        (U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta : ℝ) := by
  have hp := U1011OriginalSixteenNearCapBoxProfiles.rational_parameters p B eta hB hw hcert heta
  have hrho : 0 < U1011OriginalSixteenNearCapBoxProfiles.rho p B eta := hp.2.2.2.2.1
  have hZ : 0 < U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta := hp.2.2.2.2.2.2
  have hcut : U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta ≤
      U1011OriginalSixteenNearCapBoxProfiles.physicalResidual p B eta /
        (2 + U1011OriginalSixteenNearCapBoxProfiles.rho p B eta) := min_le_right _ _
  have hmul := (le_div_iff₀ (by linarith only [hrho] :
    (0 : ℚ) < 2 + U1011OriginalSixteenNearCapBoxProfiles.rho p B eta)).mp hcut
  have hprod : 0 ≤ U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta *
      U1011OriginalSixteenNearCapBoxProfiles.rho p B eta := mul_nonneg hZ.le hrho.le
  have hstrict : U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta <
      U1011OriginalSixteenNearCapBoxProfiles.physicalResidual p B eta := by nlinarith only [hmul, hZ, hprod]
  have hzR : (0 : ℝ) < (U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta : ℝ) := by exact_mod_cast hZ
  refine ⟨hzR, (one_lt_div hzR).mpr ?_⟩
  exact_mod_cast hstrict

/-- The actual coefficient has its genuine ordinary-density limit, with
positive eta fixed BEFORE N. There is no hDensity/hK/hMean input. -/
theorem tendsto_actual_certified_cell_density (p : Policy) (B : Box) (eta : ℚ)
    (hB : B.Valid) (hw : 0 < B.lo 3) (hcert : wholeBoxEligibleTest p B = true) (heta : 0 < eta) :
    Tendsto (fun N : ℕ => cellDensity p B eta N * Real.log (N : ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 (ordinaryLimit p B eta)) := by
  have hparam := actual_cell_density_parameters p B eta hB hw hcert heta
  let u : ℝ := (U1011OriginalSixteenNearCapBoxProfiles.cutoffExponent p B eta : ℝ)
  let R : ℝ := (U1011OriginalSixteenNearCapBoxProfiles.physicalResidual p B eta : ℝ)
  have hu : 0 < u := hparam.1
  have hs : 1 < R / u := hparam.2
  have hlim := tendsto_actualSmallRosserPlusDensity_general_normalized u hu (R / u) hs
    (fun N => Nat.ceil ((N : ℝ) ^ u)) (Eventually.of_forall (fun N => Nat.le_ceil _))
  have hmul : (R / u) * u = R := div_mul_cancel₀ R hu.ne'
  simpa only [hmul, cellDensity, rowZ, rowD, ordinaryLimit, u, R] using hlim

def ownerLimit (n : ℕ) (eta : ℚ) (v : LogFour) : ℝ :=
  let B := gridBox n (owner n v)
  ordinaryLimit (boxPolicy B) B eta

/-- Fix the finite causal mesh and positive precision FIRST. A single
threshold then covers every selected original tuple and every outer E.
The finite maximum is over geometric cells, not over N-dependent rows. -/
theorem eventually_uniform_native_owner_density (n : ℕ) (eta : ℚ) (heta : 0 < eta)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      ∀ E : ℕ × ℕ → Prop, ∀ t ∈ ordinaryTuples n N E,
        |ownerDensity n N eta (coordinates N t) * Real.log (N : ℝ) / singularSeries N -
          ownerLimit n eta (coordinates N t)| < epsilon := by
  have hcells : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      ∀ j : Grid n, U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n j) ≠ 0 →
        |cellDensity (boxPolicy (gridBox n j)) (gridBox n j) eta N * Real.log (N : ℝ) /
          singularSeries N - ordinaryLimit (boxPolicy (gridBox n j)) (gridBox n j) eta| < epsilon := by
    apply eventually_all.mpr
    intro j
    by_cases hj : U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n j) ≠ 0
    · have hc := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate (gridBox n j) hj).2
      have ht := tendsto_actual_certified_cell_density (boxPolicy (gridBox n j)) (gridBox n j) eta
        (gridBox_valid n j) (gridBox_lower_positive n j 3) hc heta
      have he := (Metric.tendsto_nhds.mp ht) epsilon hepsilon
      exact he.mono (fun N hN _ => by simpa only [Real.dist_eq] using hN)
    · exact Eventually.of_forall (fun N h => (hj h).elim)
  filter_upwards [hcells] with N hN
  intro E t ht
  have htag := (Finset.mem_filter.mp ht).2
  simpa only [ownerDensity, ownerLimit, tupleTag, ownerBox] using
    hN (owner n (coordinates N t)) htag

end
end ImbalancedChen.P5Z.U1011SameRhoNativePrimeBoxDensity
