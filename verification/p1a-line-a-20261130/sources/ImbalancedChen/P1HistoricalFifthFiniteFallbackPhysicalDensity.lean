import ImbalancedChen.P1HistoricalFifthFiniteFallbackArchivePayment
import ImbalancedChen.ActualFirstExitDensityProjection

/-! F035/F037 input: the physical upper coefficient uses the ACTUAL
finite fifth policy, with its sign-sensitive small-prime attachment.
The raw finiteization reserve is carried through a one-sided projection;
it is not an absolute comparison of two physical coefficients. -/
namespace ImbalancedChen.P1HistoricalFifthFiniteFallbackPhysicalDensity
noncomputable section
open scoped Classical BigOperators
open P5OriginalCommonRefinedConstructor (OriginalData)
open P1HistoricalFifthFiniteFallbackPolicy
open P1HistoricalFifthFiniteFallbackArchivePayment
open P1HistoricalFifthFiniteFallbackArchivePreservation
open P1HistoricalFifthFiniteFallbackLateLedger
open P1HistoricalFifthFiniteFallbackSignedTree (raw raw_eq_polynomial)
open P1HistoricalFifthCommonSourceData
open P1OriginalPrefixRowDecodeSoundness (FourthWireRow)
open P2OriginalFourthCapProducerInterface
open P4AAll22OriginalKLedger20261024zSourceOnly (densityReserve)

attribute [local irreducible] P1HistoricalFifthIndexBridge.archiveRow
attribute [local irreducible] ImbalancedChen.Data.P1HistoricalFifthSavedTableData.rows

abbrev normalize (N : ℕ) (x : ℝ) := x * Real.log (N:ℝ) / singularSeries N

abbrev physical5 (d : OriginalData) (m N : ℕ) (w z L : ℝ) :=
  physicalDensitySum (finiteModuli d m true N N w z)
    (finiteRho d m true N N w z L)

abbrev rough5 (d : OriginalData) (m N : ℕ) (w z : ℝ) :=
  reciprocalTotientDensity (fixedRoughSupport (finitePolicy5 d m N true false) N N w z)
    (fixedRoughCoefficient (finitePolicy5 d m N true false) N N w z)

def attachment5 (d : OriginalData) (m N : ℕ) (w z L : ℝ) : ℝ :=
  physical5 d m N w z L - actualSmallEulerProduct N N w * rough5 d m N w z

def projection5 (d : OriginalData) (m N : ℕ) (w z : ℝ) : ℝ :=
  rough5 d m N 0 z - actualSmallEulerProduct N N w * rough5 d m N w z

theorem projection5_nonneg (d : OriginalData) (m N : ℕ) (w z : ℝ) (hwz : w ≤ z) :
    0 ≤ projection5 d m N w z :=
  sub_nonneg.mpr (fixedRoughDensity_presieveProjection (finitePolicy5 d m N true false)
    N N w z hwz)

/-- A literal identity for this physical rho, not a density difference
between two unrelated retained trees. -/
theorem physical5_eq_full_sub_projection_add_attachment
    (d : OriginalData) (m N : ℕ) (w z L : ℝ) :
    physical5 d m N w z L = rough5 d m N 0 z - projection5 d m N w z +
      attachment5 d m N w z L := by
  unfold projection5 attachment5
  ring

theorem rough5_at_original_cutoff (d : OriginalData) (m N : ℕ) :
    rough5 d m N 0 ((N:ℝ)^(19/96:ℝ)) = raw5 d m N true := by
  unfold raw5
  rw [finite_policy5_exact]

/-- Exactly the already certified finite rho and its actual carrier are
used in the upper majorant and the density estimate. -/
theorem finite_physical_majorant (d : OriginalData) (m N : ℕ)
    (w z L : ℝ) (hL : 1 < L) (hwL : w ≤ L) (hwz : w ≤ z) (hzN : z ≤ (N:ℝ))
    (n : ℤ) :
    actualSmallRoughIndicator N z n ≤
      physicalDivisorSum (finiteModuli d m true N N w z)
        (finiteRho d m true N N w z L) n.natAbs :=
  actualSmallRoughRho_majorant (finitePolicy5 d m N true false) N N w z L hL hwL hwz hzN n

private theorem normalize_mono (N : ℕ) (hN : 2 ≤ N) {x y : ℝ} (h : x ≤ y) :
    normalize N x ≤ normalize N y := by
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.log_pos hN1).le) (singularSeries_pos N).le

private theorem normalize_reserve (N : ℕ) (hN : 2 ≤ N) (eta : ℝ) :
    normalize N (eta * singularSeries N / Real.log (N:ℝ)) = eta := by
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  unfold normalize
  field_simp [(Real.log_pos hN1).ne',(singularSeries_pos N).ne']

/-- Choose the actual finite mesh BEFORE the small-prime parameter.
A free positive upper bound on epsilon is retained, and the attachment
exponent nu*epsilon is smaller than both .001 and the finite native
mask's positive reserve divided by 128. These are just scalar room;
the selected-tail and medium-distribution estimates remain separate.
The actual original integer-checked fourth record construction and
indexed fifth source discharge their geometry conditions. -/
theorem exists_actual_finite_fifth_physical_density
    (records : List FourthWireRow) (e : ℚ) (q : ℕ) (chi omega : ℝ)
    (he : 0 < (e:ℝ)) (hes : (e:ℝ) < (3/256:ℝ)/100)
    (hchi : chi < (e:ℝ)/10)
    (nu eta epsilonMax : ℝ) (hnu : 0 < nu) (heta : 0 < eta)
    (hepsilonMax : 0 < epsilonMax) :
    let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
    ∃ m : ℕ, 2 ≤ m ∧ ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1/8 ∧
      epsilon < epsilonMax ∧ nu*epsilon < 1/1000 ∧ nu*epsilon < sigma m/128 ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N ≥ N0, Even N →
        let w := (N:ℝ)^(nu*epsilon^2)
        let z := (N:ℝ)^(19/96:ℝ)
        let L := (N:ℝ)^(nu*epsilon)
        1 < w ∧ 1 < L ∧ w ≤ z ∧ w ≤ L ∧ z ≤ (N:ℝ) ∧
        0 ≤ attachment5 d m N w z L ∧
        normalize N (attachment5 d m N w z L) ≤ eta ∧
        normalize N (physical5 d m N w z L) ≤
          normalize N (raw5 d m N false) + densityReserve/8 + eta ∧
        (∀ n : ℤ, actualSmallRoughIndicator N z n ≤
          physicalDivisorSum (finiteModuli d m true N N w z)
            (finiteRho d m true N N w z L) n.natAbs) := by
  let d := sourceData (rowsFromRecords records) (admissionFromRecords records) e q chi omega
  obtain ⟨m,Nd,hm,hNd,Hd⟩ :=
    exists_checked_fourth_actual_fifth_raw_density_eighth records e q chi omega he hes hchi
  let r : ℝ := (19/96:ℝ)/nu
  have hr : 0 < r := div_pos (by norm_num) hnu
  have hnr : nu*r = (19/96:ℝ) := by
    dsimp only [r]
    field_simp [hnu.ne']
  let E := min epsilonMax (min ((1/1000:ℝ)/nu) (sigma m/(128*nu)))
  have hE : 0 < E := lt_min hepsilonMax
    (lt_min (div_pos (by norm_num) hnu) (div_pos (sigma_pos m) (by positivity)))
  obtain ⟨epsilon,hε,hε8,hεE,hεr,Nb,hNb,Hb⟩ :=
    exists_actualSmallRoughRho_density_error_le_target_reserve nu r eta E hnu hr heta hE
  have hεmax : epsilon < epsilonMax := hεE.trans_le (min_le_left _ _)
  have hεsmall : nu*epsilon < 1/1000 := by
    have h := hεE.trans_le ((min_le_right epsilonMax _).trans (min_le_left _ _))
    have H := (lt_div_iff₀ hnu).mp h
    linarith only [H]
  have hεsigma : nu*epsilon < sigma m/128 := by
    have h := hεE.trans_le ((min_le_right epsilonMax _).trans (min_le_right _ _))
    have H := (lt_div_iff₀ (show 0 < 128*nu by positivity)).mp h
    linarith only [H]
  refine ⟨m,hm,epsilon,hε,hε8,hεmax,hεsmall,hεsigma,max Nd Nb,hNd.trans (le_max_left _ _),?_⟩
  intro N hN hEven
  have hN2 : 2 ≤ N := hNd.trans ((le_max_left _ _).trans hN)
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let w := (N:ℝ)^(nu*epsilon^2)
  let z := (N:ℝ)^(19/96:ℝ)
  let L := (N:ℝ)^(nu*epsilon)
  have hw : 1 < w := Real.one_lt_rpow hNr (mul_pos hnu (sq_pos_of_pos hε))
  have hL : 1 < L := Real.one_lt_rpow hNr (mul_pos hnu hε)
  have hwz : w ≤ z := by
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    rw [←hnr]
    exact mul_le_mul_of_nonneg_left hεr hnu.le
  have hwL : w ≤ L := by
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    apply mul_le_mul_of_nonneg_left _ hnu.le
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1-epsilon by linarith)]
  have hzN : z ≤ (N:ℝ) := by
    simpa only [z,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNr.le
      (by norm_num : (19/96:ℝ) ≤ 1)
  have hc : (N:ℝ)^(nu*r) ≤ (N:ℝ) := by simpa only [hnr] using hzN
  have hβ := Hb N ((le_max_right _ _).trans hN) hEven N hc (finitePolicy5 d m N true false)
  dsimp only at hβ
  simp only [hnr] at hβ
  change 0 ≤ attachment5 d m N w z L ∧
    attachment5 d m N w z L ≤ eta * singularSeries N / Real.log (N:ℝ) at hβ
  have hβnorm := normalize_mono N hN2 hβ.2
  rw [normalize_reserve N hN2 eta] at hβnorm
  have hraw := Hd N ((le_max_left _ _).trans hN) hEven
  change |(raw5 d m N false-raw5 d m N true)*Real.log (N:ℝ)/singularSeries N| <
    densityReserve/8 at hraw
  have hrawNorm : normalize N (raw5 d m N true) <
      normalize N (raw5 d m N false) + densityReserve/8 := by
    have H := (abs_lt.mp hraw).1
    unfold normalize
    rw [sub_mul,sub_div] at H
    linarith
  have hp : normalize N (physical5 d m N w z L) ≤
      normalize N (rough5 d m N 0 z) + normalize N (attachment5 d m N w z L) := by
    have H := normalize_mono N hN2
      (show physical5 d m N w z L ≤ rough5 d m N 0 z + attachment5 d m N w z L by
        rw [physical5_eq_full_sub_projection_add_attachment]
        linarith only [projection5_nonneg d m N w z hwz])
    unfold normalize at H ⊢
    rw [add_mul,add_div] at H
    exact H
  change normalize N (physical5 d m N w z L) ≤
    normalize N (rough5 d m N 0 ((N:ℝ)^(19/96:ℝ))) + _ at hp
  rw [rough5_at_original_cutoff] at hp
  exact ⟨hw,hL,hwz,hwL,hzN,hβ.1,hβnorm,by linarith only [hp,hrawNorm,hβnorm],
    finite_physical_majorant d m N w z L hL hwL hwz hzN⟩

/-- The same finite policy is contained in the already licensed ideal
policy8 as a retention predicate, not as a signed density comparison. -/
theorem finite_roughSupport_lt_theta (d : OriginalData) (m N cap : ℕ)
    (w z : ℝ) (he : 0 ≤ d.e) (hN : 2 ≤ N) {b : ℕ}
    (hb : b ∈ fixedRoughSupport (finitePolicy5 d m N true false) N cap w z) :
    (b:ℝ) < (N:ℝ)^(299/500:ℝ) := by
  let P := finitePolicy5 d m N true
  let Q := P5OriginalCommonRefinedConstructor.policy8 d (N:ℝ)
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
    P (finitePolicy5_even d m N true) N cap w z] at hb
  obtain ⟨ps,hs,hv,hprod⟩ := (mem_firstExitRetainedModuli_iff_validSelection P _ b).mp hb
  have hd : ∀ pos pre, P pos pre = true → Q pos pre = true := by
    intro pos pre hp
    exact P5OriginalCommonRefinedPreservation.sixth_approval_preserved_by_eighth d N hNr pos pre
      (P5OriginalCommonRefinedPreservation.fifth_approval_preserved_by_sixth d N hNr pos pre
        (finitePolicy5_implies_ideal_common d m N hNr true pos pre hp))
  have hQ := P5Z.OriginalFifthPhysicalRange.validSelection_mono P Q hd [] ps true hv
  have hbQ : b ∈ firstExitRetainedModuli Q (roughPrimeUniverse N cap w z) :=
    (mem_firstExitRetainedModuli_iff_validSelection Q _ b).mpr ⟨ps,hs,hQ,hprod⟩
  have hb' : b ∈ fixedRoughSupport (Q false) N cap w z := by
    rw [UpperPolicyFiniteBridge.fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained
      Q (P5OriginalCommonRefinedConstructor.policy8_even d N) N cap w z]
    exact hbQ
  exact P5Z.ActualCommonRefinedRange.actualRoughSupport_lt_theta d he N cap w z hN hb'

/-- A nonzero attached coefficient uses a real small factor and the
actual finite retained rough support. The original .599 ceiling is
therefore valid for the same rho that appears in the density bound. -/
theorem finite_physical_active_lt_theta (d : OriginalData) (m N cap : ℕ)
    (w z L eps : ℝ) (he : 0 ≤ d.e) (hN : 2 ≤ N)
    (heps : eps ≤ 1/1000) (hL : L ≤ (N:ℝ)^eps) {b : ℕ}
    (hb : finiteRho d m true N cap w z L b ≠ 0) :
    (b:ℝ) < (N:ℝ)^(599/1000:ℝ) := by
  have hNr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0:ℝ) < N := zero_lt_one.trans hNr
  obtain ⟨a,_,c,hc,hprod,haL,_⟩ := actualSmallRoughRho_ne_zero_factors
    (finitePolicy5 d m N true false) N cap w z L hb
  have hcR := finite_roughSupport_lt_theta d m N cap w z he hN hc
  calc
    (b:ℝ) = (a:ℝ)*(c:ℝ) := by rw [hprod,Nat.cast_mul]
    _ ≤ (N:ℝ)^eps*(c:ℝ) := mul_le_mul_of_nonneg_right (haL.le.trans hL) (Nat.cast_nonneg _)
    _ < (N:ℝ)^eps*(N:ℝ)^(299/500:ℝ) :=
      mul_lt_mul_of_pos_left hcR (Real.rpow_pos_of_pos hN0 _)
    _ = (N:ℝ)^(eps+299/500:ℝ) := (Real.rpow_add hN0 _ _).symm
    _ ≤ (N:ℝ)^(599/1000:ℝ) := Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith)

/-- Exact ideal fifth density entry, expressed using the actual finite
fourth and fifth signed charges. No positive-gain assumption is needed. -/
theorem ideal_raw5_eq_raw3_sub_finite_charges
    (d : OriginalData) (m N : ℕ) (hN : 1 ≤ (N:ℝ))
    (h4 : ∀ r ∈ d.rows4, d.licensed4 r → r.Geometry)
    (h5 : ∀ r ∈ d.rows5, ∀ t,
      P1OriginalVariableFifthContinuation.eligible d.e d.chi d.m d.omega d.J5 r t →
        t 0 ≤ VariableEnvelope.mu) :
    normalize N (raw5 d m N false) =
      normalize N (raw d m N false) -
        charge4 d m N N true ((N:ℝ)^(19/96:ℝ)) -
        charge5 d m N N true ((N:ℝ)^(19/96:ℝ)) := by
  let z := (N:ℝ)^(19/96:ℝ)
  have H := late_density_telescope d m N N false hN z
  rw [fourth_gain_preserved d m N N z hN h4,
    fifth_gain_preserved d m N N z hN h5] at H
  rw [raw5_eq_poly,raw_eq_polynomial]
  change (poly (policy5 d m N false) N N z)*Real.log (N:ℝ)/singularSeries N =
    (poly (parent d m N false) N N z)*Real.log (N:ℝ)/singularSeries N -
      charge4 d m N N true z - charge5 d m N N true z
  rw [sub_mul,sub_div] at H
  linarith only [H]

end
end ImbalancedChen.P1HistoricalFifthFiniteFallbackPhysicalDensity
