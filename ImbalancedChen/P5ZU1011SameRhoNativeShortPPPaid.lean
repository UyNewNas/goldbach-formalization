import ImbalancedChen.P5ZU1011SameRhoNativePrimeCutoff
import ImbalancedChen.BoundaryLogMesh

/-!
# F086: normalized native short PP, using the q=1 instance of the SAME BV

SOURCE ONLY / UNCOMPILED / NOT ROOT ACCEPTED.
No new prime number theorem input. The cutoff is the physical BV cutoff.
The q=1 instance of the very same uniform BV estimate pays the pi/li
recentering. No long-modulus cancellation is asserted.
-/

namespace ImbalancedChen.P5Z.U1011SameRhoNativePrimeCutoff

noncomputable section
open Classical Filter
open scoped BigOperators
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011SameRhoNativePrimeMeanTransport
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

theorem primeAPError_one_eq (N : ℕ) :
    part3PrimeAPError N N 1 =
      ((chenPrimePrefix N).card : ℝ) - trueLogarithmicIntegral N := by
  simp [part3PrimeAPError, chenPrimeAPCount, Nat.ModEq]

def shortPiError (n N Q : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : ℝ :=
  ∑ q ∈ shortSupport n N Q eta E, sigma n N eta E q *
    (chenPrimeAPCount N N q - ((chenPrimePrefix N).card : ℝ) / (Nat.totient q : ℝ))

theorem shortPiError_eq_li_add (n N Q : ℕ) (eta : ℚ)
    (E : ℕ × ℕ → Prop) :
    shortPiError n N Q eta E = shortLiError n N Q eta E +
      (trueLogarithmicIntegral N - ((chenPrimePrefix N).card : ℝ)) *
        physicalDensitySum (shortSupport n N Q eta E) (sigma n N eta E) := by
  unfold shortPiError shortLiError physicalDensitySum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  unfold part3PrimeAPError
  ring

/-- A single BV threshold controls both the native short weighted sum
and the recentering at modulus one. For Q=0 the native support is empty. -/
theorem eventually_shortPiError_log_four :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, Q ≤ panModulusCutoff N B → Q ≤ N →
        ∀ n : ℕ, ∀ eta : ℚ, 0 < eta → ∀ E : ℕ × ℕ → Prop,
          |shortPiError n N Q eta E| ≤ 9 * C * (N : ℝ) / Real.log (N : ℝ) ^ (4 : ℕ) := by
  obtain ⟨B, hB, C, hC, hBV⟩ :=
    part3_abs_sum_mul_primeAPError_log_saving 5 (by norm_num)
  refine ⟨B, hB, C, hC, ?_⟩
  filter_upwards [hBV, eventually_one_le_nat_log, eventually_gt_atTop (1 : ℕ)]
    with N hBVn hlog hN
  intro Q hQ hQN n eta heta E
  by_cases hzero : Q = 0
  · subst Q
    have hempty : shortSupport n N 0 eta E = ∅ := by
      ext q
      simp only [Finset.notMem_empty, iff_false]
      intro hq
      have hh := Finset.mem_Icc.mp (shortSupport_subset hN heta E hq)
      omega
    simp only [shortPiError, hempty, Finset.sum_empty, abs_zero]
    positivity
  have hQ1 : 1 ≤ Q := by omega
  have hli := hBVn Q hQ (shortSupport n N Q eta E) (shortSupport_subset hN heta E)
    N le_rfl (fun _ => N)
    (fun q hq => (modulusSupport_profile hN heta (Finset.mem_filter.mp hq).1).2.2.1.symm)
    (sigma n N eta E) (fun q _ => sigma_abs_le_one hN heta E q)
  have h1 := hBVn Q hQ ({1} : Finset ℕ)
    (by intro q hq; simp only [Finset.mem_singleton] at hq; subst q
        exact Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩)
    N le_rfl (fun _ => N) (by intro q hq; simp only [Finset.mem_singleton] at hq
                            subst q; simp)
    (fun _ => 1) (by intro q hq; norm_num)
  have hrpow : Real.log (N : ℝ) ^ (5 : ℝ) = Real.log (N : ℝ) ^ (5 : ℕ) := by
    exact Real.rpow_natCast _ 5
  rw [hrpow] at hli h1
  change |shortLiError n N Q eta E| ≤ _ at hli
  simp only [Finset.sum_singleton, one_mul, primeAPError_one_eq] at h1
  have hcentre : |trueLogarithmicIntegral N - ((chenPrimePrefix N).card : ℝ)| ≤
      C * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ) := by
    rwa [abs_sub_comm]
  have hlogQ : Real.log (max 1 (Q : ℝ)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (max_le (by exact_mod_cast (Nat.le_of_lt hN)) (by exact_mod_cast hQN))
  have hdensity : |physicalDensitySum (shortSupport n N Q eta E) (sigma n N eta E)| ≤
      8 * Real.log (N : ℝ) :=
    (abs_shortDensity_le_log hN heta E).trans (by linarith)
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hdenom : Real.log (N : ℝ) ^ (4 : ℕ) ≤ Real.log (N : ℝ) ^ (5 : ℕ) := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ]
    exact le_mul_of_one_le_right (by positivity) hlog
  have hli4 : C * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ) ≤
      C * (N : ℝ) / Real.log (N : ℝ) ^ (4 : ℕ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
  rw [shortPiError_eq_li_add]
  calc
    _ ≤ |shortLiError n N Q eta E| +
        |(trueLogarithmicIntegral N - ((chenPrimePrefix N).card : ℝ)) *
          physicalDensitySum (shortSupport n N Q eta E) (sigma n N eta E)| :=
      abs_add_le _ _
    _ ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ (4 : ℕ) +
        (C * (N : ℝ) / Real.log (N : ℝ) ^ (5 : ℕ)) *
          (8 * Real.log (N : ℝ)) := by
      rw [abs_mul]
      exact add_le_add (hli.trans hli4)
        (mul_le_mul hcentre hdensity (abs_nonneg _) (by positivity))
    _ = _ := by field_simp [hLpos.ne']; <;> ring

/-- The short primitive PP is uniformly negligible in the unchanged H_N.
Q<=N is explicit; the eventual cutoff can be taken as min N (BV cutoff).
Both thresholds precede all meshes, rational precisions and actual masks. -/
theorem eventually_shortPP_paid (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, Q ≤ panModulusCutoff N B → Q ≤ N →
        ∀ n : ℕ, ∀ eta : ℚ, 0 < eta → ∀ E : ℕ × ℕ → Prop,
          |shortPP n N Q eta E| ≤ epsilon * singularNormalization N := by
  obtain ⟨B, hB, C, hC, hshort⟩ := eventually_shortPiError_log_four
  refine ⟨B, hB, ?_⟩
  filter_upwards [hshort, eventually_one_le_nat_log, eventually_gt_atTop (1 : ℕ),
    eventually_boundaryLogMesh_main_le_singularNormalization (9*C)
      (k := 6) (by norm_num) (epsilon/2) (half_pos hepsilon),
    P5PrimeDivisorMean.eventually_log_square_cap_le_normalization (epsilon/2)
      (half_pos hepsilon)] with N hs hlog hN hmain hmod
  intro Q hQ hQN n eta heta E
  have hL : Real.log (N : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have heq : 9*C*(N : ℝ) / Real.log (N : ℝ) ^ (4 : ℕ) =
      (9*C)*boundaryLogMesh 6 N*(N : ℝ)*Real.log (N : ℝ)^2 := by
    unfold boundaryLogMesh
    field_simp [hL] <;> ring
  have hpi := hs Q hQ hQN n eta heta E
  rw [heq] at hpi
  have hdiff := abs_shortPP_sub_piError_le_log_square (n := n) (Q := Q) hN heta E
  change |shortPP n N Q eta E - shortPiError n N Q eta E| ≤ _ at hdiff
  have hsplit : shortPP n N Q eta E =
      shortPiError n N Q eta E + (shortPP n N Q eta E - shortPiError n N Q eta E) := by ring
  calc
    _ ≤ |shortPiError n N Q eta E| +
        |shortPP n N Q eta E - shortPiError n N Q eta E| := by
      conv_lhs => rw [hsplit]
      exact abs_add_le _ _
    _ ≤ (epsilon/2)*singularNormalization N + (epsilon/2)*singularNormalization N :=
      add_le_add (hpi.trans hmain) (hdiff.trans (hmod Q hQN))
    _ = _ := by ring

/-- Only the native long PP remains in this receiver, in addition to the
original fallback and piMain. No bound on longPP is provided. -/
theorem eventually_original_count_upper_longPP (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, ∀ eta : ℚ, 0 < eta → ∀ E : ℕ × ℕ → Prop,
        currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
          (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
            U11Adaptive.weight N t) + piMain n N eta E +
          longPP n N (min N (panModulusCutoff N B)) eta E +
          epsilon * singularNormalization N := by
  obtain ⟨B, hB, hshort⟩ := eventually_shortPP_paid (epsilon/2) (half_pos hepsilon)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hshort, eventually_original_count_upper_split (epsilon/2)
    (half_pos hepsilon)] with N hs hu
  intro n eta heta E
  let Q := min N (panModulusCutoff N B)
  have hh := hs Q (min_le_right _ _) (min_le_left _ _) n eta heta E
  have h := hu n Q eta heta E
  have hupper := (le_abs_self (shortPP n N Q eta E)).trans hh
  change _ ≤ _ + longPP n N Q eta E + epsilon * singularNormalization N
  linarith only [h, hupper]

end
end ImbalancedChen.P5Z.U1011SameRhoNativePrimeCutoff
