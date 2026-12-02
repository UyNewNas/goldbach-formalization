import ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullCusp
import ImbalancedChen.Part3OriginalFullModulusTestJets

/-! Trace-test admissibility and the joint derivative norm of the actual
F041 W4 cusp-one Fourier modes. The order is fixed before choosing the
same common Poisson allowance used by the existing Fourier cost bound. -/

namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset CommonIntervalFourier MeasureTheory
open scoped ContDiff BigOperators
open ActualPoissonNormalizedFSourceOnly OriginalFullModulusTestJets20261102
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (actualCoeff spectralTest spectralTest_contDiff)
open P3ActualWeightedSpectralBudgetSourceOnly (actualW budgetOrder)
open private spectralTest_compact actual_mode_weight_summable from
  ImbalancedChen.Part3OriginalFullModulusTestJets
open private f041SignedPoisson_ratios from ImbalancedChen.P3BM001ActualSquareE2W4PoissonSeparation
open private f041PosOfDyadicRatio from ImbalancedChen.P3BM001ActualSquareE2W4PoissonFullModuli

/-- The sum of the supremum derivative norms through order `d`, with each
order restored to the actual spectral scale. The mode and derivative order
can attain their suprema at different points. -/
def f041CuspModeJetSeminorm (d : ℕ) (ell : D4 → ℤ) (Y₀ : ℝ) : ℝ :=
  ∑ n ∈ range (d + 1), Y₀ ^ n *
    sSup (Set.range (fun t : ℝ => ‖iteratedDeriv n (spectralTest ell Y₀) t‖))

private def f041CuspModeJetConstant (d : ℕ) : ℝ :=
  1 + ∑ n ∈ range (d + 1), testJetConstant n

private theorem f041CuspModeJetConstant_pos (d : ℕ) : 0 < f041CuspModeJetConstant d := by
  have h : 0 ≤ ∑ n ∈ range (d + 1), testJetConstant n :=
    sum_nonneg (fun n _ => (testJetConstant_pos n).le)
  unfold f041CuspModeJetConstant
  linarith

private theorem f041CuspModeJetSeminorm_bounds (d : ℕ) (ell : D4 → ℤ) {Y₀ : ℝ} (hY : 0 < Y₀) :
    0 ≤ f041CuspModeJetSeminorm d ell Y₀ ∧
      f041CuspModeJetSeminorm d ell Y₀ ≤
        f041CuspModeJetConstant d * (1 + |(ell 0 : ℝ)|) ^ d := by
  let B : ℝ := 1 + |(ell 0 : ℝ)|
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg (ell 0 : ℝ)]
  let normAt (n : ℕ) (t : ℝ) := ‖iteratedDeriv n (spectralTest ell Y₀) t‖
  have hUpper (n : ℕ) : ∀ u ∈ Set.range (normAt n), u ≤ testJetConstant n * B ^ n / Y₀ ^ n := by
    rintro _ ⟨t, rfl⟩
    exact spectralTest_jet_bound n ell hY t
  have hSup (n : ℕ) :
      0 ≤ sSup (Set.range (normAt n)) ∧
        sSup (Set.range (normAt n)) ≤ testJetConstant n * B ^ n / Y₀ ^ n := by
    have hBdd : BddAbove (Set.range (normAt n)) := ⟨_, hUpper n⟩
    exact ⟨(norm_nonneg _).trans (le_csSup hBdd ⟨0, rfl⟩),
      csSup_le (Set.range_nonempty _) (hUpper n)⟩
  unfold f041CuspModeJetSeminorm
  constructor
  · exact sum_nonneg fun n _ => mul_nonneg (pow_nonneg hY.le n) (hSup n).1
  · calc
      _ ≤ ∑ n ∈ range (d + 1), testJetConstant n * B ^ d := by
        apply sum_le_sum
        intro n hn
        have hnd : n ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hn)
        calc
          _ ≤ Y₀ ^ n * (testJetConstant n * B ^ n / Y₀ ^ n) :=
            mul_le_mul_of_nonneg_left (hSup n).2 (pow_nonneg hY.le n)
          _ = testJetConstant n * B ^ n := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hnd) (testJetConstant_pos n).le
      _ = (∑ n ∈ range (d + 1), testJetConstant n) * B ^ d := (sum_mul _ _ _).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hB) d)
        unfold f041CuspModeJetConstant
        linarith

/-- The tests in the exact B15 cusp-one sum have the required positive,
smooth support and zero endpoint jets, and their joint Fourier-weighted
derivative cost is paid by the existing occupied-block budget. -/
theorem f041ActualCuspTests_admissible_and_budget
    (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K x₀ : ℝ, 0 < K ∧ 1 ≤ x₀ ∧
      ∀ (a : MediumAtom) (k S : ℕ) (i : Fin 3) (y : E2GridIndex → ℕ) (H : ℝ)
        (p : F041W4Block) (Y Z : ℝ) (negativeU negativeM : Bool) (j : ℕ),
      a.residue ≠ 0 → x₀ ≤ a.scale →
      let X := a.scale ^ (ε / (budgetOrder d : ℝ))
      let T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negativeU
      let D : ℝ := 2 ^ p.1
      let C : ℝ := 2 ^ p.2.1
      let P : ℝ := 2 ^ j
      let A : ℝ := a.residue.natAbs
      let I := commonBlock (f041CommonPoissonCutoff D C X) j
      let σ : ℝ := if negativeM then -1 else 1
      let Y₀ := spectralScale A P Y Z C
      T.Nonempty → I.Nonempty →
      0 < Y₀ ∧
      (∀ ell : D4 → ℤ,
        ContDiff ℝ ∞ (spectralTest ell Y₀) ∧
        HasCompactSupport (spectralTest ell Y₀) ∧
        tsupport (spectralTest ell Y₀) ⊆ Set.Ioo (Y₀ / 16) (16 * Y₀) ∧
        Integrable (fun t : ℝ => spectralTest ell Y₀ t / (t : ℂ)) ∧
        ∀ (t : ℝ) (n : ℕ), t ≤ Y₀ / 16 ∨ 16 * Y₀ ≤ t →
          iteratedDeriv n (spectralTest ell Y₀) t = 0) ∧
      (Summable (fun ell : D4 → ℤ => ‖actualCoeff (P * D / C) σ ell‖ *
        f041CuspModeJetSeminorm d ell Y₀)) ∧
      (∑' ell : D4 → ℤ, ‖actualCoeff (P * D / C) σ ell‖ *
        f041CuspModeJetSeminorm d ell Y₀) ^ 2 ≤ K * a.scale ^ ε := by
  obtain ⟨x₀, hx₀, hFourier⟩ := f041_occupied_signedPoisson_fourier_cost d hε
  let M := f041CuspModeJetConstant d
  have hM : 0 < M := f041CuspModeJetConstant_pos d
  refine ⟨M^2, x₀, sq_pos_of_pos hM, hx₀, ?_⟩
  intro a k S i y H p Y Z negativeU negativeM j ha hx X T D C P A I σ Y₀ hT hI
  obtain ⟨q, hq⟩ := hT
  obtain ⟨n, hn⟩ := hI
  obtain ⟨_, huRatio, hzRatio⟩ :=
    f041SignedPoisson_ratios a k S i y H p Y Z negativeU hq X j hn
  have hY := (f041PosOfDyadicRatio (Nat.cast_nonneg _) huRatio).2
  have hZ := (f041PosOfDyadicRatio (Nat.cast_nonneg _) hzRatio).2
  have hA : 0 < A := by
    dsimp only [A]
    exact_mod_cast Int.natAbs_pos.mpr ha
  have hP : 0 < P := by dsimp [P]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hY₀ : 0 < Y₀ := by dsimp only [Y₀, spectralScale]; positivity
  have hAdmissible (ell : D4 → ℤ) :
      ContDiff ℝ ∞ (spectralTest ell Y₀) ∧ HasCompactSupport (spectralTest ell Y₀) ∧
      tsupport (spectralTest ell Y₀) ⊆ Set.Ioo (Y₀ / 16) (16 * Y₀) ∧
      Integrable (fun t : ℝ => spectralTest ell Y₀ t / (t : ℂ)) ∧
      ∀ (t : ℝ) (n : ℕ), t ≤ Y₀ / 16 ∨ 16 * Y₀ ≤ t →
        iteratedDeriv n (spectralTest ell Y₀) t = 0 :=
    ⟨spectralTest_contDiff ell Y₀, spectralTest_compact ell hY₀,
      spectralTest_tsupport_strict ell hY₀, spectralTest_div_q_integrable ell hY₀,
      fun _ n h => spectralTest_all_endpoint_jets ell hY₀ h n⟩
  refine ⟨hY₀, hAdmissible, ?_⟩
  let ρ := P * D / C
  let F (ell : D4 → ℤ) := ‖actualCoeff ρ σ ell‖ * f041CuspModeJetSeminorm d ell Y₀
  let G (ell : D4 → ℤ) := M * (‖actualCoeff ρ σ ell‖ * (1 + |(ell 0 : ℝ)|) ^ d)
  have hG : Summable G := (actual_mode_weight_summable ρ σ d).mul_left M
  have hF0 (ell : D4 → ℤ) : 0 ≤ F ell :=
    mul_nonneg (norm_nonneg _) (f041CuspModeJetSeminorm_bounds d ell hY₀).1
  have hFG (ell : D4 → ℤ) : F ell ≤ G ell := by
    calc
      _ ≤ ‖actualCoeff ρ σ ell‖ * (M * (1 + |(ell 0 : ℝ)|) ^ d) :=
        mul_le_mul_of_nonneg_left (f041CuspModeJetSeminorm_bounds d ell hY₀).2 (norm_nonneg _)
      _ = _ := by dsimp only [G]; ring
  have hF : Summable F := hG.of_nonneg_of_le hF0 hFG
  refine ⟨hF, ?_⟩
  have hsum : (∑' ell, F ell) ≤ M * actualW ρ σ d := by
    refine (hF.tsum_le_tsum hFG hG).trans_eq ?_
    change (∑' ell : D4 → ℤ, M * _) = _
    rw [tsum_mul_left]
    rfl
  calc
    _ ≤ (M * actualW ρ σ d)^2 := pow_le_pow_left₀ (tsum_nonneg hF0) hsum 2
    _ = M^2 * (actualW ρ σ d)^2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hFourier a p j negativeM hx ⟨n, hn⟩) (sq_nonneg _)

end
end ImbalancedChen.Part3.M001
