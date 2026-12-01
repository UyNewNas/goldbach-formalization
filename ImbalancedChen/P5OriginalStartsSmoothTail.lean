import ImbalancedChen.P5OriginalStartsClassicalTail
import ImbalancedChen.P5OriginalU5SelectedLowerTrim
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
The actual rounded singleton tail with a concrete smooth prime weight.

The lower scale is N^(1-kappa), with the original inclusive trim at
ceil (2*N^(1-kappa)). The upper collar has real width N/log(N)^7.
Here kappa is the fixed lower-trim parameter kappa_0 of the manuscript,
not its separately constrained medium-distribution residue parameter.
One explicit C-infinity profile is fixed before the physical modulus q.
The exact same rounded rho, full physical q, signed primitive mean and
inclusive prime source occur in every transfer below.

Only the endpoint and lower-trim errors are paid. Neither a smooth PP
estimate nor its factorization, derivative-family or SW licence is an
input or a conclusion. Proof evidence is recorded separately.
-/

namespace ImbalancedChen.P5OriginalStartsSmoothTail

noncomputable section
open Filter
open scoped Classical BigOperators List Topology
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerWholeBoxBranchSelect
open P5OriginalStartsCommonBetaCount P5OriginalRestoreThirdEnvelope
open P5OriginalStartsClassicalTail P5OriginalPrimeEndpoint P5S1SingletonPP
open P5OriginalU5CausalFinite (originalSingletonLowerCut
  eventually_originalSingletonLowerCut_bounds singletonLowerTrimWeight)

/-- Fixed logarithmic collar; exponent seven is strictly larger than
the exponent 3+3 needed for the eventual H_N payment. -/
def singletonUpperWidth (N : ℕ) : ℝ :=
  (N : ℝ) / Real.log (N : ℝ) ^ 7

/-- The same genuine smooth prime profile for every physical modulus.
It rises between N^(1-kappa) and 2*N^(1-kappa), is one up to N, and
falls to zero across the original upper logarithmic collar. -/
def singletonSmoothProfile (kappa : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (x / (N : ℝ) ^ (1 - kappa) - 1) *
    Real.smoothTransition (1 + ((N : ℝ) - x) / singletonUpperWidth N)

def singletonSmoothWeight (kappa : ℝ) (N p : ℕ) : ℝ :=
  singletonSmoothProfile kappa N (p : ℝ)

/-- Actual smooth singleton target on exactly the original active tail.
The prime cap is 2*N, but the centre and the full physical modulus remain
N and q. The larger cap contains the entire smooth collar eventually. -/
def compiledSmoothTailPP (B kappa epsilon : ℝ) (N : ℕ) (z tau : ℝ)
    (policy : List ℕ → Bool) : ℝ :=
  Part3.primeProductSignedError 1 (2 * N) N
    (compiledTailModuli B epsilon N z tau policy)
    (P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N))
    (singletonWeight (2 * N) (singletonSmoothWeight kappa N))

theorem singletonSmoothProfile_contDiff (kappa : ℝ) (N : ℕ) {n : ℕ∞} :
    ContDiff ℝ n (singletonSmoothProfile kappa N) := by
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const _).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.add ((contDiff_const.sub contDiff_id).div_const _)))

theorem singletonSmoothProfile_bounds (kappa : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ singletonSmoothProfile kappa N x ∧
      singletonSmoothProfile kappa N x ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem singletonUpperWidth_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < singletonUpperWidth N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  exact div_pos hNpos (pow_pos hlog 7)

theorem singletonSmoothProfile_eq_zero_below (kappa : ℝ) {N : ℕ} (hN : 2 ≤ N)
    {x : ℝ} (hx : x ≤ (N : ℝ) ^ (1 - kappa)) :
    singletonSmoothProfile kappa N x = 0 := by
  have hscale : 0 < (N : ℝ) ^ (1 - kappa) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hdiv : x / (N : ℝ) ^ (1 - kappa) ≤ 1 :=
    (div_le_iff₀ hscale).mpr (by simpa only [one_mul] using hx)
  have hz : Real.smoothTransition (x / (N : ℝ) ^ (1 - kappa) - 1) = 0 :=
    Real.smoothTransition.zero_iff_nonpos.mpr (by linarith only [hdiv])
  simp only [singletonSmoothProfile, hz, zero_mul]

theorem singletonSmoothProfile_eq_one_middle (kappa : ℝ) {N : ℕ} (hN : 2 ≤ N)
    {x : ℝ} (hlo : 2 * (N : ℝ) ^ (1 - kappa) ≤ x) (hhi : x ≤ N) :
    singletonSmoothProfile kappa N x = 1 := by
  have hscale : 0 < (N : ℝ) ^ (1 - kappa) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hdiv : 2 ≤ x / (N : ℝ) ^ (1 - kappa) := (le_div_iff₀ hscale).mpr hlo
  have hleft : Real.smoothTransition (x / (N : ℝ) ^ (1 - kappa) - 1) = 1 :=
    Real.smoothTransition.eq_one_iff_one_le.mpr (by linarith only [hdiv])
  have hrdiv : 0 ≤ ((N : ℝ) - x) / singletonUpperWidth N :=
    div_nonneg (sub_nonneg.mpr hhi) (singletonUpperWidth_pos hN).le
  have hright : Real.smoothTransition (1 + ((N : ℝ) - x) / singletonUpperWidth N) = 1 :=
    Real.smoothTransition.eq_one_iff_one_le.mpr (by linarith only [hrdiv])
  simp only [singletonSmoothProfile, hleft, hright, one_mul]

theorem singletonSmoothProfile_eq_zero_above (kappa : ℝ) {N : ℕ} (hN : 2 ≤ N)
    {x : ℝ} (hx : (N : ℝ) + singletonUpperWidth N ≤ x) :
    singletonSmoothProfile kappa N x = 0 := by
  have hdiv : ((N : ℝ) - x) / singletonUpperWidth N ≤ -1 :=
    (div_le_iff₀ (singletonUpperWidth_pos hN)).mpr (by linarith only [hx])
  have hz : Real.smoothTransition (1 + ((N : ℝ) - x) / singletonUpperWidth N) = 0 :=
    Real.smoothTransition.zero_iff_nonpos.mpr (by linarith only [hdiv])
  simp only [singletonSmoothProfile, hz, mul_zero]

theorem singletonSmoothProfile_nonzero_support (kappa : ℝ) {N : ℕ} (hN : 2 ≤ N)
    {x : ℝ} (hx : singletonSmoothProfile kappa N x ≠ 0) :
    (N : ℝ) ^ (1 - kappa) < x ∧ x < (N : ℝ) + singletonUpperWidth N := by
  constructor
  · by_contra h
    exact hx (singletonSmoothProfile_eq_zero_below kappa hN (le_of_not_gt h))
  · by_contra h
    exact hx (singletonSmoothProfile_eq_zero_above kappa hN (le_of_not_gt h))

theorem singletonSmoothProfile_hasCompactSupport (kappa : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    HasCompactSupport (singletonSmoothProfile kappa N) := by
  have hs : tsupport (singletonSmoothProfile kappa N) ⊆
      Set.Icc ((N : ℝ) ^ (1 - kappa)) ((N : ℝ) + singletonUpperWidth N) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have h := singletonSmoothProfile_nonzero_support kappa hN hx
    exact ⟨h.1.le, h.2.le⟩
  exact isCompact_Icc.of_isClosed_subset isClosed_closure hs

/-- Generic finite endpoint lemmas are instantiated at the concrete
profile. The support and unit bound are supplied by the actual compiler
in the downstream theorem, rather than by a new smoothing certificate. -/
private theorem eventually_singleton_endpoint_paid
    (kappa : ℝ) (hk : 0 < kappa) (hk1 : kappa < 1) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (Q : Finset ℕ) (R : ℕ → ℝ), Q ⊆ Finset.Icc 1 N →
        (∀ q ∈ Q, |R q| ≤ 1) →
        |Part3.primeProductSignedError 1 N N Q R (singletonWeight N (fun _ => 1)) -
          (Part3.primeProductSignedError 1 (2 * N) N Q R
              (singletonWeight (2 * N) (singletonSmoothWeight kappa N)) +
            Part3.primeProductSignedError 1 (2 * N) N Q R
              (singletonWeight (2 * N)
                (singletonLowerTrimWeight (originalSingletonLowerCut kappa N)
                  (singletonSmoothWeight kappa N))))| ≤
          40 * (N : ℝ) / Real.log (N : ℝ) ^ 4 := by
  filter_upwards [eventually_log_window_cost_le 4,
    eventually_originalSingletonLowerCut_bounds kappa hk hk1,
    eventually_ge_atTop (3 : ℕ)] with N hcost hcut hN
  intro heven Q R hQ hR
  let D := Nat.ceil (singletonUpperWidth N)
  let Y := originalSingletonLowerCut kappa N
  let smooth := singletonSmoothWeight kappa N
  let S := (chenPrimePrefix (2 * N)).filter (fun p => distance N p ≤ D)
  let sharp : ℕ → ℝ := fun p => if p ≤ N then 1 else 0
  let patched : ℕ → ℝ := fun p => smooth p + singletonLowerTrimWeight Y smooth p
  have hN2 : 2 ≤ N := by omega
  have hYN : Y ≤ N := hcut.1.le
  have hYreal : 2 * (N : ℝ) ^ (1 - kappa) ≤ (Y : ℝ) := Nat.le_ceil _
  have hD : D ≤ Nat.ceil ((N : ℝ) / Real.log (N : ℝ) ^ (4 + 3)) := le_rfl
  have hS : S ⊆ chenPrimePrefix (2 * N) := Finset.filter_subset _ _
  have hwindow : ∀ p ∈ S, p ≠ N ∧ distance N p ≤ D := by
    intro p hp
    obtain ⟨hprime, hdist⟩ := Finset.mem_filter.mp hp
    refine ⟨?_, hdist⟩
    intro heq
    have hprimeN : Nat.Prime N := heq ▸ (mem_chenPrimePrefix.mp hprime).2
    have := hprimeN.even_iff.mp heven
    omega
  have hagree : ∀ p ∈ chenPrimePrefix (2 * N), p ∉ S → sharp p = patched p := by
    intro p hp hout
    have hdist : ¬distance N p ≤ D := fun h => hout (Finset.mem_filter.mpr ⟨hp, h⟩)
    by_cases hpY : p ≤ Y
    · simp only [sharp, patched, singletonLowerTrimWeight, if_pos hpY, if_pos (hpY.trans hYN)]
      ring
    · by_cases hpN : p ≤ N
      · have hs : smooth p = 1 := singletonSmoothProfile_eq_one_middle kappa hN2
          (hYreal.trans (Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hpY))))
          (Nat.cast_le.mpr hpN)
        simp only [sharp, patched, singletonLowerTrimWeight, if_neg hpY, if_pos hpN, hs, add_zero]
      · have hfar : N + D < p := by
          simp only [distance, if_neg hpN] at hdist
          omega
        have hfarReal : (N : ℝ) + (D : ℝ) < p := by exact_mod_cast hfar
        have hs : smooth p = 0 := singletonSmoothProfile_eq_zero_above kappa hN2
          (by linarith only [hfarReal, (Nat.le_ceil (singletonUpperWidth N))])
        simp only [sharp, patched, singletonLowerTrimWeight, if_neg hpY, if_neg hpN, hs, add_zero]
  have hdelta : ∀ p ∈ S, |sharp p - patched p| ≤ 1 := by
    intro p _
    have hsharpRange : 0 ≤ sharp p ∧ sharp p ≤ 1 := by
      dsimp only [sharp]
      split_ifs <;> norm_num
    have hpRange : 0 ≤ patched p ∧ patched p ≤ 1 := by
      by_cases hpY : p ≤ Y
      · simp only [patched, singletonLowerTrimWeight, if_pos hpY]
        constructor <;> linarith
      · simpa only [patched, singletonLowerTrimWeight, if_neg hpY, add_zero,
          smooth, singletonSmoothWeight] using
          singletonSmoothProfile_bounds kappa N (p : ℝ)
    exact abs_le.mpr
      ⟨by linarith only [hsharpRange.1, hpRange.2],
        by linarith only [hsharpRange.2, hpRange.1]⟩
  have hsharpOriginal :
      Part3.primeProductSignedError 1 N N Q R (singletonWeight N (fun _ => 1)) =
        Part3.primeProductSignedError 1 (2 * N) N Q R (singletonWeight (2 * N) sharp) := by
    rw [primeProductSignedError_singleton_eq, primeProductSignedError_singleton_eq]
    apply Finset.sum_congr rfl
    intro q _
    exact congrArg (fun x => R q * x)
      (prefix_truncation_discrepancy_eq (2 * N) N N q (by omega)).symm
  have hsplit : Part3.primeProductSignedError 1 (2 * N) N Q R
      (singletonWeight (2 * N) patched) =
        Part3.primeProductSignedError 1 (2 * N) N Q R (singletonWeight (2 * N) smooth) +
          Part3.primeProductSignedError 1 (2 * N) N Q R
            (singletonWeight (2 * N) (singletonLowerTrimWeight Y smooth)) := by
    rw [primeProductSignedError_singleton_eq, primeProductSignedError_singleton_eq,
      primeProductSignedError_singleton_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [← mul_add, ← finitePrimitiveDiscrepancy_add]
  change |Part3.primeProductSignedError 1 N N Q R (singletonWeight N (fun _ => 1)) -
    (Part3.primeProductSignedError 1 (2 * N) N Q R (singletonWeight (2 * N) smooth) +
      Part3.primeProductSignedError 1 (2 * N) N Q R
        (singletonWeight (2 * N) (singletonLowerTrimWeight Y smooth)))| ≤ _
  rw [hsharpOriginal, ← hsplit,
    singleton_test_difference_eq_endpoint (2 * N) N S Q R sharp patched hS hagree]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hmean : (∑ q ∈ Q, |R q| / (Nat.totient q : ℝ)) ≤ 4 * (1 + Real.log (N : ℝ)) := by
    have hbudget := sum_reciprocal_totient_subset_le_log Q N hQ
    rw [max_eq_right hN1] at hbudget
    refine le_trans ?_ hbudget
    exact Finset.sum_le_sum fun q hq => div_le_div_of_nonneg_right (hR q hq) (Nat.cast_nonneg _)
  have hDlog : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
    by_cases hD0 : D = 0
    · simpa only [hD0, Nat.cast_zero, Real.log_zero] using Real.log_nonneg hN1
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0))
        (Nat.cast_le.mpr (hcost D hD).1)
  have hdiv := (sum_divisors_card_le_log D).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDlog) (Nat.cast_nonneg D))
  have hmeanNonneg : 0 ≤ ∑ q ∈ Q, |R q| / (Nat.totient q : ℝ) := by positivity
  calc
    _ ≤ 2 * (∑ n ∈ Finset.Icc 1 D, (n.divisors.card : ℝ)) +
        (S.card : ℝ) * ∑ q ∈ Q, |R q| / (Nat.totient q : ℝ) :=
      abs_signed_primitive_endpoint_le S Q R _ N D hwindow hR hdelta
    _ ≤ 2 * ((D : ℝ) * (1 + Real.log (N : ℝ))) +
        (2 * (D : ℝ)) * (4 * (1 + Real.log (N : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left hdiv (by norm_num))
        (mul_le_mul (endpoint_card_le S N D hwindow) hmean hmeanNonneg (by positivity))
    _ = 10 * (D : ℝ) * (1 + Real.log (N : ℝ)) := by ring
    _ ≤ _ := (hcost D hD).2

/-- The lower cutoff and tau bound are the existing manuscript suppliers.
Only the reciprocal-totient mass is instantiated differently: the actual
rounded active support is a subset of 1..N, so its mass is at most
4*(1+log N). No U5 coefficient is identified with the current rho. -/
private theorem exists_singletonLowerTrim_power
    (kappa : ℝ) (hk : 0 < kappa) (hk1 : kappa < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (Q : Finset ℕ) (R : ℕ → ℝ), Q ⊆ Finset.Icc 1 N →
        (∀ q ∈ Q, |R q| ≤ 1) →
        |Part3.primeProductSignedError 1 (2 * N) N Q R
          (singletonWeight (2 * N)
            (singletonLowerTrimWeight (originalSingletonLowerCut kappa N)
              (singletonSmoothWeight kappa N)))| ≤
          C * (N : ℝ) ^ (1 - kappa / 2) := by
  obtain ⟨Ctau, hCtau, htau⟩ :=
    Part3.M001.divisor_pow_subpower 1 (half_pos hk)
  refine ⟨3 * (Ctau + 8 / (kappa / 2)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_one_le_nat_log,
    eventually_originalSingletonLowerCut_bounds kappa hk hk1] with N hN hlog hcut
  intro Q R hQ hR
  let Y := originalSingletonLowerCut kappa N
  let S := chenPrimePrefix Y
  let smooth := singletonSmoothWeight kappa N
  let weight := singletonLowerTrimWeight Y smooth
  have hYN : Y < N := hcut.1
  have hS : S ⊆ chenPrimePrefix (2 * N) := by
    intro p hp
    obtain ⟨hpY, hp⟩ := mem_chenPrimePrefix.mp hp
    exact mem_chenPrimePrefix.mpr ⟨by omega, hp⟩
  have hcard : (S.card : ℝ) ≤ Y := by
    have hsub : S ⊆ Finset.Icc 1 Y := by
      intro p hp
      obtain ⟨hpY, hp⟩ := mem_chenPrimePrefix.mp hp
      exact Finset.mem_Icc.mpr ⟨hp.pos, hpY⟩
    exact_mod_cast (show S.card ≤ Y by simpa [Nat.card_Icc] using Finset.card_le_card hsub)
  have hweight : ∀ p ∈ S, |weight p| ≤ 1 := by
    intro p hp
    have hs : 0 ≤ smooth p ∧ smooth p ≤ 1 :=
      singletonSmoothProfile_bounds kappa N (p : ℝ)
    rw [show weight p = 1 - smooth p from if_pos (mem_chenPrimePrefix.mp hp).1]
    exact abs_le.mpr ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [primeProductSignedError_singleton_eq]
  have hreduce : (∑ q ∈ Q, R q * finitePrimitiveDiscrepancy
        (chenPrimePrefix (2 * N)) weight N q) =
      ∑ q ∈ Q, R q * finitePrimitiveDiscrepancy S weight N q := by
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (fun x => R q * x)
    apply finitePrimitiveDiscrepancy_eq_of_subset S (chenPrimePrefix (2 * N)) _ N q hS
    intro p hp hnot
    have hn : ¬ p ≤ Y := fun h => hnot
      (mem_chenPrimePrefix.mpr ⟨h, (mem_chenPrimePrefix.mp hp).2⟩)
    exact if_neg hn
  rw [hreduce]
  have hcong : (∑ q ∈ Q, R q * finiteCongruenceMass S weight N q) =
      ∑ p ∈ S, weight p * ∑ q ∈ Q with Nat.ModEq q p N, R q := by
    simp only [finiteCongruenceMass, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : Nat.ModEq q p N <;> simp [h, mul_comm]
  have hAP : |∑ q ∈ Q, R q * finiteCongruenceMass S weight N q| ≤
      (S.card : ℝ) * (Ctau * (N : ℝ) ^ (kappa / 2)) := by
    rw [hcong]
    calc
      _ ≤ ∑ p ∈ S, |weight p * ∑ q ∈ Q with Nat.ModEq q p N, R q| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S, Ctau * (N : ℝ) ^ (kappa / 2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpN := (mem_chenPrimePrefix.mp hp).1.trans_lt hYN
        have hd := distance_pos hpN.ne
        have hdN : distance N p ≤ N := by
          simp only [distance, if_pos hpN.le]
          omega
        have ht := htau (distance N p) hd
        rw [pow_one] at ht
        rw [abs_mul]
        calc
          _ ≤ 1 * ∑ q ∈ Q with Nat.ModEq q p N, |R q| :=
            mul_le_mul (hweight p hp) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
          _ ≤ ((distance N p).divisors.card : ℝ) := by
            rw [one_mul]
            exact sum_abs_rho_congruence_le_divisors Q R N p hpN.ne hR
          _ ≤ Ctau * (N : ℝ) ^ (kappa / 2) := ht.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hdN) (half_pos hk).le)
            hCtau.le)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hrec : (∑ q ∈ Q, |R q| / (Nat.totient q : ℝ)) ≤
      (8 / (kappa / 2)) * (N : ℝ) ^ (kappa / 2) := by
    have hbudget := sum_reciprocal_totient_subset_le_log Q N hQ
    rw [max_eq_right hN1] at hbudget
    calc
      _ ≤ ∑ q ∈ Q, 1 / (Nat.totient q : ℝ) := Finset.sum_le_sum fun q hq =>
        div_le_div_of_nonneg_right (hR q hq) (Nat.cast_nonneg _)
      _ ≤ 4 * (1 + Real.log (N : ℝ)) := hbudget
      _ ≤ 8 * Real.log (N : ℝ) := by linarith only [hlog]
      _ ≤ 8 * ((N : ℝ) ^ (kappa / 2) / (kappa / 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_rpow_div (Nat.cast_nonneg N) (half_pos hk)) (by norm_num)
      _ = _ := by ring
  have hmean : |∑ q ∈ Q, R q * (finiteCoprimeMass S weight q / (Nat.totient q : ℝ))| ≤
      (S.card : ℝ) * ((8 / (kappa / 2)) * (N : ℝ) ^ (kappa / 2)) :=
    (abs_signed_coprime_mean_le S Q R weight hweight).trans
      (mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _))
  simp only [finitePrimitiveDiscrepancy, mul_sub, Finset.sum_sub_distrib]
  calc
    _ ≤ (S.card : ℝ) * (Ctau * (N : ℝ) ^ (kappa / 2)) +
        (S.card : ℝ) * ((8 / (kappa / 2)) * (N : ℝ) ^ (kappa / 2)) :=
      (abs_sub _ _).trans (add_le_add hAP hmean)
    _ = (S.card : ℝ) * ((Ctau + 8 / (kappa / 2)) * (N : ℝ) ^ (kappa / 2)) := by ring
    _ ≤ (3 * (N : ℝ) ^ (1 - kappa)) *
        ((Ctau + 8 / (kappa / 2)) * (N : ℝ) ^ (kappa / 2)) :=
      mul_le_mul_of_nonneg_right (hcard.trans hcut.2) (by positivity)
    _ = 3 * (Ctau + 8 / (kappa / 2)) *
        ((N : ℝ) ^ (1 - kappa) * (N : ℝ) ^ (kappa / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hNpos, show 1 - kappa + kappa / 2 = 1 - kappa / 2 by ring]

private theorem eventually_compiledTail_sub_smooth_normalized
    (kappa : ℝ) (hk : 0 < kappa) (hk1 : kappa < 1) (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (B epsilon z tau : ℝ) (policy : List ℕ → Bool),
        (∀ q : ℕ, P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
          (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q ≠ 0 → q ≤ N) →
        |compiledTailPP B epsilon N z tau policy -
          compiledSmoothTailPP B kappa epsilon N z tau policy| ≤
          eta * singularNormalization N := by
  obtain ⟨C, _hC, htrim⟩ := exists_singletonLowerTrim_power kappa hk hk1
  filter_upwards [eventually_singleton_endpoint_paid kappa hk hk1, htrim,
    p5z_eventually_logCube_le_singularNormalization 40 (eta / 2) (half_pos heta),
    eventually_powerLog_le_singularNormalization C (1 - kappa / 2) 0
      (by linarith) (eta / 2) (half_pos heta),
    eventually_one_le_nat_log] with N hendpoint htrimN hupper hpower hlog
  intro heven B epsilon z tau policy hlevel
  let Q := compiledTailModuli B epsilon N z tau policy
  let R := P2LowerFiniteCellBetaCompiler.rho policy N (commonCap N)
    (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N)
  have hQ : Q ⊆ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hqTail, hne⟩ := Finset.mem_filter.mp hq
    have hqSupport := (Finset.mem_filter.mp hqTail).1
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero (compiled_support_squarefree N (commonCap N)
        (commonPresieve epsilon N) z hqSupport).ne_zero, hlevel q hne⟩
  have hR : ∀ q ∈ Q, |R q| ≤ 1 := fun q _ =>
    P2LowerFiniteCellBetaCompiler.rho_abs_le_one policy N (commonCap N)
      (commonPresieve epsilon N) z tau (commonBetaLevel epsilon N) q
  have hlogPos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlog
  have hpowers : Real.log (N : ℝ) ^ 3 ≤ Real.log (N : ℝ) ^ 4 := by
    calc
      _ = Real.log (N : ℝ) ^ 3 * 1 := by ring
      _ ≤ Real.log (N : ℝ) ^ 3 * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlog (pow_nonneg hlogPos.le _)
      _ = _ := by ring
  have hleft := (hendpoint heven Q R hQ hR).trans
    ((div_le_div_of_nonneg_left (by positivity : 0 ≤ 40 * (N : ℝ))
      (pow_pos hlogPos 3) hpowers).trans hupper)
  have hright := (htrimN Q R hQ hR).trans
    (by simpa only [pow_zero, mul_one] using hpower)
  have hsum := (abs_add_le _ _).trans (add_le_add hleft hright)
  simpa only [compiledTailPP, compiledSmoothTailPP, Q, R,
    sub_add_eq_sub_sub, sub_add_cancel, ← add_mul, add_halves] using hsum

/-- Both literal rounded starts use one concrete smooth prime profile.
Only kappa and the requested normalized reserve are fixed before N;
the resulting threshold is uniform in every displayed actual policy,
classical cutoff, shared beta and allowed fine mesh. The genuine smooth
signed PP estimate remains as the target of the downstream analytic work. -/
theorem eventually_sourceBank_restored_starts_tailPP_sub_smooth_normalized
    (kappa : ℝ) (hk : 0 < kappa) (hk1 : kappa < 1) (eta : ℝ) (heta : 0 < eta) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (Sa Sh : CompactStart) (ma mh : ℕ)
        (Ta : BranchTable ma) (bank : CandidateBank mh)
        (buffer : ℚ) (B rho epsilon tau : ℝ),
        0 ≤ rho → rho ≤ 1 / 2500 → 0 < epsilon → epsilon < 1 / 10000 →
          0 < tau → tau ≤ ordinaryNu * epsilon ^ 2 / 10000 →
          let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
            (startCutoff Sa.start : ℝ) (baselineCap rho) N
          let rh := sourceBankRestoredPolicy Sh bank buffer rho N
          |(3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
              compiledTailPP B epsilon N (cutoffH N) tau rh) -
            (3 * compiledSmoothTailPP B kappa epsilon N (cutoffA N) tau ra +
              compiledSmoothTailPP B kappa epsilon N (cutoffH N) tau rh)| ≤
            eta * singularNormalization N := by
  filter_upwards [eventually_compiledTail_sub_smooth_normalized kappa hk hk1
      (eta / 4) (by positivity), eventually_ge_atTop (2 : ℕ)] with N hbridgeN hN
  intro heven Sa Sh ma mh Ta bank buffer B rho epsilon tau hr hrMax he heMax ht htMax
  let ra := retainEven (compactPlan Sa Ta rho) (Sa.epsilon : ℝ)
    (startCutoff Sa.start : ℝ) (baselineCap rho) N
  let rh := sourceBankRestoredPolicy Sh bank buffer rho N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow : (N : ℝ) ^ (299 / 500 : ℝ) ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (show (299 / 500 : ℝ) ≤ 1 by norm_num)
  have hbase : baselineCap rho ≤ topCap := by
    norm_num [baselineCap, topCap]
    linarith
  have hmA : 2 * (417 / 5000 : ℝ) < baselineCap rho := by
    norm_num [baselineCap]
    linarith
  have hA := hbridgeN heven B epsilon (cutoffA N) tau ra (by
    intro q hq
    have hqPow := common_rounded_physical_modulus_lt_theta Sa Ta rho hN
      epsilon (417 / 5000) tau he heMax ht htMax hmA hbase hq
    exact_mod_cast hqPow.le.trans hpow)
  have hH := hbridgeN heven B epsilon (cutoffH N) tau rh (by
    intro q hq
    have hqPow := sourceBank_restored_physical_modulus_lt_theta Sh bank buffer rho
      hr hrMax hN epsilon tau he heMax ht htMax hq
    exact_mod_cast hqPow.le.trans hpow)
  change |(3 * compiledTailPP B epsilon N (cutoffA N) tau ra +
      compiledTailPP B epsilon N (cutoffH N) tau rh) -
    (3 * compiledSmoothTailPP B kappa epsilon N (cutoffA N) tau ra +
      compiledSmoothTailPP B kappa epsilon N (cutoffH N) tau rh)| ≤ _
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hA).1, (abs_le.mp hH).1]
  · linarith only [(abs_le.mp hA).2, (abs_le.mp hH).2]

end

end ImbalancedChen.P5OriginalStartsSmoothTail
