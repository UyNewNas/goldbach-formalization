import ImbalancedChen.Part3PrimeAPDistribution
import MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrincipalPNT

/-! F086 isolated quantitative pi-Li supplier, using the original
ordinary BV result at modulus one. No F086 source-only imports.
SOURCE ONLY until isolated replay. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter
open scoped BigOperators
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open MathlibNt.SieveTheory.BombieriVinogradov (trueLogarithmicIntegral)

theorem singleton_AP_modulus_one_eq_piLi (N : ℕ) :
    part3PrimeAPError N N 1 =
      ((chenPrimePrefix N).card:ℝ)-trueLogarithmicIntegral N := by
  have h : chenPrimeAPCount N N 1 = ((chenPrimePrefix N).card:ℝ) := by
    simp [chenPrimeAPCount,Nat.ModEq,Nat.mod_one]
  unfold part3PrimeAPError
  rw [h,Nat.totient_one,Nat.cast_one,div_one]

/-- The q=1 cutoff lemma is the literal existing PanPrincipal supplier
already used by P5OriginalU5ClassicalBV. -/
theorem eventually_piLi_log_four :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      |((chenPrimePrefix N).card:ℝ)-trueLogarithmicIntegral N| ≤
        C*(N:ℝ)/(Real.log (N:ℝ))^4 := by
  obtain ⟨B,hB,C,hC,hBV⟩ := part3_sum_abs_primeAPError_log_saving 4 (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hBV,
    AnalyticNumberTheory.LargeSieve.PanPrincipal.eventually_one_le_panModulusCutoff B]
    with N hBVN hD
  have h := hBVN (panModulusCutoff N B) le_rfl {1} (by
    intro q hq
    simpa only [Finset.mem_singleton.mp hq] using Finset.mem_Icc.mpr ⟨le_rfl,hD⟩)
    N le_rfl (fun _=>N) (by intro q hq; simp [Finset.mem_singleton.mp hq])
  simpa only [Finset.sum_singleton,singleton_AP_modulus_one_eq_piLi,
    show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast] using h


#print axioms singleton_AP_modulus_one_eq_piLi
#print axioms eventually_piLi_log_four
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
