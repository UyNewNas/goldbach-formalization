import ImbalancedChen.F043V4OriginalCap
import ImbalancedChen.F043V4CapCount
import ImbalancedChen.F043V4CapMixedMoment
import ImbalancedChen.F043V4CapRowMoment
import ImbalancedChen.F043V4CapOrdinaryMoment

/-! F043.9.rev1 terminal finite payment. Imports refer to candidate modules
only after promotion. This assembly must not be counted as compiled
before that dependency chain has passed. The effective original band
count and product support remain explicit geometry obligations. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Classical Finset
open scoped BigOperators

theorem capKernel_real_binding (N : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ) (b : ℕ) :
    (capKernel N Q rho b : ℂ) =
      capPhysicalRow N Q (fun q => (rho q : ℂ)) b := by
  unfold capKernel capPhysicalRow
  push_cast
  apply Finset.sum_congr rfl
  intro q _
  split_ifs <;> push_cast <;> ring

/-- Terminal finite payment for the actual original-slot residual. The
bound K is the count of nonzero residual tuples, supplied by the
original-chart geometry. No new signed PP estimate is a hypothesis.
The ordinary divisor moments are consumed, not postulated. -/
theorem capOriginal_payment (k P N X J : ℕ) (Q : Finset ℕ) (rho : ℕ → ℝ)
    (i : Fin k) (R δ : ℝ) (χ : ℝ → ℝ)
    (W : (Fin k → Fin (P+1)) → ℝ)
    (hN : N ≠ 0) (hNX : N ≤ X)
    (hδ : 0 ≤ δ) (hlo : ∀ x < R-δ, χ x = 1)
    (hhi : ∀ x > R+δ, χ x = 0)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    {M Cρ K : ℝ} (hM : 0 ≤ M) (hCρ : 0 ≤ Cρ) (hK : 0 ≤ K)
    (hW : ∀ t, |W t| ≤ M)
    (hQ : Q ⊆ Ioc 0 X)
    (hρ : ∀ q ∈ Q, |rho q| ≤ Cρ * (q.divisors.card : ℝ)^J)
    (hCount : (((capBand k P i R δ).filter
       (fun t => capResidual i R χ W t ≠ 0)).card : ℝ) ≤ K)
    (hprod : ∀ t ∈ capBand k P i R δ, capResidual i R χ W t ≠ 0 →
       1 ≤ labelledProduct t ∧ labelledProduct t ≤ X) :
    |primeProductSignedError k P N Q rho (fun t => W t * capSharp i R t) -
      primeProductSignedError k P N Q rho (fun t => W t * χ ((t i).val : ℝ))| ≤
      Real.sqrt (K*M^2*(5*Cρ^2*(X:ℝ)*
        (1+Real.log X)^(capMomentLogOrder k J))) +
      M*(N.divisors.card:ℝ)^k *
        (SignedModulusPayment.modulusMass Q (fun q => (rho q : ℂ)) +
          SignedModulusPayment.meanMass Q (fun q => (rho q : ℂ))) := by
  let ρ : ℕ → ℂ := fun q => (rho q : ℂ)
  let w := capResidual i R χ W
  let f := fun t : Fin k → Fin (P+1) => capKernel N Q rho (labelledProduct t)
  let T := (capBand k P i R δ).filter (fun t => w t ≠ 0)
  let S := T.filter (fun t => labelledProduct t ≠ N)
  let D := T.filter (fun t => labelledProduct t = N)
  let B := (Icc 1 X).erase N
  let L := SignedModulusPayment.meanMass Q ρ
  let G := 5*Cρ^2*(X:ℝ)*(1+Real.log X)^(capMomentLogOrder k J)
  have hX : 1 ≤ X := by omega
  have hrho : ∀ q ∈ Q, ‖ρ q‖ ≤ Cρ*(q.divisors.card:ℝ)^J := by
    intro q hq
    simpa [ρ, Real.norm_eq_abs] using hρ q hq
  have hnorm (b : ℕ) : ‖capPhysicalRow N Q ρ b‖ = |capKernel N Q rho b| := by
    rw [← capKernel_real_binding N Q rho b]
    simp [Real.norm_eq_abs]
  have hB (b : ℕ) (hb : b ∈ B) :
      1 ≤ b ∧ b ≤ X ∧ b ≠ N ∧ Nat.dist b N ≤ X := by
    obtain ⟨hne, hbi⟩ := Finset.mem_erase.mp hb
    obtain ⟨hlo', hhi'⟩ := Finset.mem_Icc.mp hbi
    refine ⟨hlo', hhi', hne, ?_⟩
    unfold Nat.dist
    omega
  have hSB : ∀ t ∈ S, labelledProduct t ∈ B := by
    intro t ht
    obtain ⟨htT,hne⟩ := Finset.mem_filter.mp ht
    obtain ⟨htC,hw⟩ := Finset.mem_filter.mp htT
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_Icc.mpr (hprod t htC hw)⟩
  have hW' (t : Fin k → Fin (P+1)) : |w t| ≤ M :=
    (capResidual_abs_le i R χ W hχ t).trans (hW t)
  have hK2 : (∑ t ∈ S, f t ^ 2) ≤ G := by
    have hweighted := labelledMoment_le_productMoment k P S B hSB
      (fun b hb => by have := (hB b hb).1; omega)
      (fun b => ‖capPhysicalRow N Q ρ b‖^2) (fun _ => sq_nonneg _)
    have hmixed := mixedMoment_le_ordinary B N X k (2*(J+1)) hB
    have hordinary : (∑ b ∈ B, (b.divisors.card:ℝ)^k) ≤ capOrdinaryMoment X k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
    have hrow := capPhysicalRow_weightedMoment_le B N J k Q ρ hCρ hrho
      (fun b hb => (hB b hb).2.2.1)
    have hmean : L ≤ Cρ*(1+Real.log X)^(2*2^J) :=
      capMeanMass_le Q ρ J X hX hCρ hQ hrho
    have henv := capMomentEnvelope_le X k J hX hCρ
      (SignedModulusPayment.meanMass_nonneg Q ρ) hmean
    have hmixed' :
        (∑ b ∈ B, (b.divisors.card:ℝ)^k *
          ((Nat.dist b N).divisors.card:ℝ)^(2*(J+1))) ≤
        (capOrdinaryMoment X (2*k) + 2*capOrdinaryMoment X (4*(J+1)))/2 := by
      simpa only [capOrdinaryMoment, show 2*(2*(J+1)) = 4*(J+1) by omega] using hmixed
    calc
      _ = ∑ t ∈ S, ‖capPhysicalRow N Q ρ (labelledProduct t)‖^2 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hnorm, sq_abs]
      _ ≤ _ := hweighted
      _ ≤ _ := hrow
      _ ≤ Cρ^2*(capOrdinaryMoment X (2*k)+2*capOrdinaryMoment X (4*(J+1)))+
          2*L^2*capOrdinaryMoment X k := by
        dsimp [L]
        have h1 := mul_le_mul_of_nonneg_left hmixed' (show 0 ≤ 2*Cρ^2 by positivity)
        have h2 := mul_le_mul_of_nonneg_left hordinary
          (show 0 ≤ 2*(SignedModulusPayment.meanMass Q ρ)^2 by positivity)
        nlinarith only [h1,h2]
      _ ≤ G := henv
  have hScard : (S.card:ℝ) ≤ K :=
    (show (S.card:ℝ) ≤ T.card by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)).trans hCount
  have hW2 : (∑ t ∈ S, w t ^ 2) ≤ K*M^2 := by
    calc
      _ = ∑ t ∈ S, |w t|^2 := by simp only [sq_abs]
      _ ≤ ∑ _t ∈ S, M^2 :=
        Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (abs_nonneg _) (hW' t) 2
      _ = (S.card:ℝ)*M^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hScard (sq_nonneg _)
  have hOff : |∑ t ∈ S, w t*f t| ≤ Real.sqrt (K*M^2*G) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (cap_offdiag_sq_le S w f).trans
      (mul_le_mul hW2 hK2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  let Z := SignedModulusPayment.modulusMass Q ρ + L
  have hZ : 0 ≤ Z := add_nonneg (SignedModulusPayment.modulusMass_nonneg Q ρ)
    (SignedModulusPayment.meanMass_nonneg Q ρ)
  have hDiag : |∑ t ∈ D, w t*f t| ≤ M*(N.divisors.card:ℝ)^k*Z := by
    have hdcard := capBox_diagonal_card_le k P N hN T
    have hpoint (t : Fin k → Fin (P+1)) (ht : t ∈ D) : |w t*f t| ≤ M*Z := by
      rw [abs_mul]
      have hf : |f t| ≤ Z := by
        dsimp [f]
        rw [(Finset.mem_filter.mp ht).2, ← hnorm]
        exact capPhysicalRow_diagonal_le N J Q ρ hCρ hrho
      exact mul_le_mul (hW' t) hf (abs_nonneg _) hM
    calc
      _ ≤ ∑ t ∈ D, |w t*f t| := by
        simpa only [Real.norm_eq_abs] using (norm_sum_le D (fun t => w t*f t))
      _ ≤ ∑ _t ∈ D, M*Z := Finset.sum_le_sum hpoint
      _ = (D.card:ℝ)*(M*Z) := by simp
      _ ≤ (N.divisors.card:ℝ)^k*(M*Z) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdcard) (mul_nonneg hM hZ)
      _ = _ := by ring
  rw [pp_cap_difference, pp_cap_band_exact k P N Q rho i R δ χ W hδ hlo hhi]
  have hactive : (∑ t ∈ capBand k P i R δ, w t*f t) = ∑ t ∈ T, w t*f t := by
    dsimp [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : w t = 0 <;> simp [h]
  have hsplit : (∑ t ∈ T, w t*f t) =
      (∑ t ∈ S, w t*f t) + ∑ t ∈ D, w t*f t := by
    calc
      _ = ∑ t ∈ T, ((if labelledProduct t ≠ N then w t*f t else 0) +
          (if labelledProduct t = N then w t*f t else 0)) := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : labelledProduct t = N <;> simp [h]
      _ = _ := by simp only [S,D,Finset.sum_filter,Finset.sum_add_distrib]
  change |∑ t ∈ capBand k P i R δ, w t*f t| ≤ _
  rw [hactive,hsplit]
  have htri : |(∑ t ∈ S, w t*f t) + ∑ t ∈ D, w t*f t| ≤
      |∑ t ∈ S, w t*f t| + |∑ t ∈ D, w t*f t| := by
    simpa only [Real.norm_eq_abs] using
      norm_add_le (∑ t ∈ S, w t*f t) (∑ t ∈ D, w t*f t)
  exact htri.trans (add_le_add hOff hDiag)

#print axioms capKernel_real_binding
#print axioms capOriginal_payment
end
end ImbalancedChen.Part3.F043V4
