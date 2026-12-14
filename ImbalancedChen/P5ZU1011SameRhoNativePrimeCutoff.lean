import ImbalancedChen.P5ZU1011SameRhoNativePrimeMeanTransport
import ImbalancedChen.Part3PrimeAPDistribution

/-!
# F086 V4: exact same-sigma physical cutoff and short-range BV payment

SOURCE ONLY / NOT COMPILED / NOT ROOT ACCEPTED.

The cutoff partitions the native all16 physical support, not the alternate
overlap-mark representation. Both pieces use the identical sigma and
primitive prime mass. The low range has a genuine li-centred BV supplier.
The pi-to-li change and modulus-prime correction are explicit; the high
primitive PP tail is not paid by this file.
-/

namespace ImbalancedChen.P5Z.U1011SameRhoNativePrimeCutoff

noncomputable section
open Classical Filter
open scoped BigOperators
open U1011OriginalSixteenJointNearCapModulusConvolution
open U1011SameRhoNativePrimeMeanTransport
open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)

def shortSupport (n N Q : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : Finset ℕ :=
  (modulusSupport n N eta E).filter (fun q => q ≤ Q)

def longSupport (n N Q : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : Finset ℕ :=
  (modulusSupport n N eta E).filter (fun q => Q < q)

def shortPP (n N Q : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : ℝ :=
  Part3.primeProductSignedError 1 N N (shortSupport n N Q eta E)
    (sigma n N eta E) (P5S1SingletonPP.singletonWeight N (fun _ => 1))

def longPP (n N Q : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : ℝ :=
  Part3.primeProductSignedError 1 N N (longSupport n N Q eta E)
    (sigma n N eta E) (P5S1SingletonPP.singletonWeight N (fun _ => 1))

/-- The same actual signed weight is retained on both sides of the cutoff. -/
theorem singletonPP_eq_short_add_long (n N Q : ℕ) (eta : ℚ)
    (E : ℕ × ℕ → Prop) :
    singletonPP n N eta E = shortPP n N Q eta E + longPP n N Q eta E := by
  unfold singletonPP shortPP longPP
  simp only [P5S1SingletonPP.primeProductSignedError_singleton_eq,
    shortSupport, longSupport, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : q ≤ Q
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

theorem shortSupport_subset {n N Q : ℕ} {eta : ℚ}
    (hN : 1 < N) (heta : 0 < eta) (E : ℕ × ℕ → Prop) :
    shortSupport n N Q eta E ⊆ Finset.Icc 1 Q := by
  intro q hq
  obtain ⟨hm, hcut⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_Icc.mpr ⟨(modulusSupport_profile hN heta hm).1, hcut⟩

def shortLiError (n N Q : ℕ) (eta : ℚ) (E : ℕ × ℕ → Prop) : ℝ :=
  ∑ q ∈ shortSupport n N Q eta E, sigma n N eta E q * part3PrimeAPError N N q

/-- Exact recentering of the native short PP; neither correction is dropped. -/
theorem shortPP_eq_li_add_corrections (n N Q : ℕ) (eta : ℚ)
    (E : ℕ × ℕ → Prop) :
    shortPP n N Q eta E = shortLiError n N Q eta E +
      (trueLogarithmicIntegral N - ((chenPrimePrefix N).card : ℝ)) *
        physicalDensitySum (shortSupport n N Q eta E) (sigma n N eta E) +
      ∑ q ∈ shortSupport n N Q eta E, sigma n N eta E q *
        (chenPrimeDivisorCount N q / (Nat.totient q : ℝ)) := by
  unfold shortPP shortLiError
  rw [P5S1SingletonPP.primeProductSignedError_singleton_unit_eq_AP]
  congr 1
  unfold physicalDensitySum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  unfold part3PrimeAPError
  ring

/-- Genuine BV estimate for the literal native short support, uniform
in mesh, positive rational precision and outer mask. The bound is for the
li-centred part, NOT yet for the complete primitive PP. -/
theorem eventually_shortLiError_log_saving (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, Q ≤ panModulusCutoff N B →
        ∀ n : ℕ, ∀ eta : ℚ, 0 < eta → ∀ E : ℕ × ℕ → Prop,
          |shortLiError n N Q eta E| ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ A := by
  obtain ⟨B, hB, C, hC, hBV⟩ := part3_abs_sum_mul_primeAPError_log_saving A hA
  refine ⟨B, hB, C, hC, ?_⟩
  filter_upwards [hBV, eventually_gt_atTop (1 : ℕ)] with N hN hN1
  intro Q hQ n eta heta E
  exact hN Q hQ (shortSupport n N Q eta E) (shortSupport_subset hN1 heta E)
    N le_rfl (fun _ => N)
    (fun q hq => (modulusSupport_profile hN1 heta (Finset.mem_filter.mp hq).1).2.2.1.symm)
    (sigma n N eta E) (fun q _ => sigma_abs_le_one hN1 heta E q)

/-- Short density mass is logarithmic, not the number of native rows. -/
theorem abs_shortDensity_le_log {n N Q : ℕ} {eta : ℚ}
    (hN : 1 < N) (heta : 0 < eta) (E : ℕ × ℕ → Prop) :
    |physicalDensitySum (shortSupport n N Q eta E) (sigma n N eta E)| ≤
      4 * (1 + Real.log (max 1 (Q : ℝ))) := by
  unfold physicalDensitySum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ shortSupport n N Q eta E, 1 / (Nat.totient q : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (sigma_abs_le_one hN heta E q)
        (Nat.cast_nonneg _)
    _ ≤ _ := sum_reciprocal_totient_subset_le_log _ Q (shortSupport_subset hN heta E)

/-- The actual short primitive PP differs from its pi-centred AP sum
by only the existing finite squarefree modulus-prime budget. -/
theorem abs_shortPP_sub_piError_le_log_square {n N Q : ℕ} {eta : ℚ}
    (hN : 1 < N) (heta : 0 < eta) (E : ℕ × ℕ → Prop) :
    |shortPP n N Q eta E -
      ∑ q ∈ shortSupport n N Q eta E, sigma n N eta E q *
        (chenPrimeAPCount N N q - ((chenPrimePrefix N).card : ℝ) /
          (Nat.totient q : ℝ))| ≤ 4 * (1 + Real.log (max 1 (Q : ℝ))) ^ 2 := by
  exact P5PrimeDivisorMean.abs_singleton_PP_sub_total_pi_error_le N Q
    (shortSupport n N Q eta E) (sigma n N eta E) (shortSupport_subset hN heta E)
    (fun q hq => (modulusSupport_profile hN heta (Finset.mem_filter.mp hq).1).2.1)
    (fun q _ => sigma_abs_le_one hN heta E q)

/-- The original count now exposes exactly the short and long primitive
PP obligations separately; no long-range estimate is inferred. -/
theorem eventually_original_count_upper_split (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, ∀ n Q : ℕ, ∀ eta : ℚ, 0 < eta → ∀ E : ℕ × ℕ → Prop,
      currentChenUpsilon10 N + currentChenUpsilon11 N E ≤
        (∑ t ∈ U1011OriginalSixteenJointNearCapCompiler.fallbackTuples n N E,
          U11Adaptive.weight N t) + piMain n N eta E + shortPP n N Q eta E +
          longPP n N Q eta E + epsilon * singularNormalization N := by
  filter_upwards [eventually_original_count_upper_primitivePP epsilon hepsilon] with N hN
  intro n Q eta heta E
  have h := hN n eta heta E
  rw [singletonPP_eq_short_add_long n N Q eta E] at h
  linarith only [h]

end
end ImbalancedChen.P5Z.U1011SameRhoNativePrimeCutoff
