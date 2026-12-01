import ImbalancedChen.P3BM001BDHHighWeight
import ImbalancedChen.Part3SharedFirstFactorHighConductor

/-! Instantiate the existing auxiliary high-conductor mean on the literal
BDH amplitude. The coefficient is zero-extended once, before every modulus;
the original auxiliary coprimality sieve and conductor cutoff are retained.
The resulting unweighted estimate uses the exact Abel summation theorem. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Classical Finset
open scoped BigOperators

private def bdhAlphaStar (S : Finset ℕ) (alpha : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ S then star (alpha n) else 0

private theorem bdhAmplitude_star_prefix (S : Finset ℕ) (alpha : ℕ → ℂ)
    (N r ell : ℕ) (hS : S ⊆ Icc 1 N) (chi : DirichletCharacter ℂ ell) :
    bdhAmplitude S alpha r ell chi =
      star (∑ n ∈ Icc 1 N,
        (if n.Coprime r then bdhAlphaStar S alpha n else 0) *
          chi (n : ZMod ell)) := by
  calc
    _ = ∑ n ∈ S,
        star ((if n.Coprime r then bdhAlphaStar S alpha n else 0) *
          chi (n : ZMod ell)) := by
      unfold bdhAmplitude
      apply sum_congr rfl
      intro n hn
      unfold bdhAlphaStar
      rw [if_pos hn]
      by_cases hr : n.Coprime r
      · simp only [if_pos hr, star_mul', star_star]
      · simp only [if_neg hr, zero_mul, star_zero]
    _ = ∑ n ∈ Icc 1 N,
        star ((if n.Coprime r then bdhAlphaStar S alpha n else 0) *
          chi (n : ZMod ell)) := by
      apply sum_subset hS
      intro n _ hn
      unfold bdhAlphaStar
      simp only [if_neg hn, ite_self, zero_mul, star_zero]
    _ = _ := (star_sum _ _).symm

private theorem bdhAlphaStar_norm_le_one (S : Finset ℕ) (alpha : ℕ → ℂ)
    (ha : ∀ n ∈ S, ‖alpha n‖ ≤ 1) (n : ℕ) :
    ‖bdhAlphaStar S alpha n‖ ≤ 1 := by
  unfold bdhAlphaStar
  by_cases hn : n ∈ S
  · simpa only [if_pos hn, norm_star] using ha n hn
  · simp only [if_neg hn, norm_zero, zero_le_one]

/-- The actual weighted BDH prefix estimate, with a constant uniform in
the support, coefficient, auxiliary sieve and all integer cutoffs. -/
theorem bdhAmplitude_highConductor_weightedPrefix
    {eta : ℝ} (heta : 0 < eta) (heta1 : eta < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N Q R r : ℕ, 0 < N → 0 < Q → 0 < R → 0 < r →
        ∀ (S : Finset ℕ) (alpha : ℕ → ℂ),
          S ⊆ Icc 1 N → (∀ n ∈ S, ‖alpha n‖ ≤ 1) →
          (∑ ell ∈ Icc 1 Q, ((ell : ℝ) / (ell.totient : ℝ)) *
            ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ ell)).filter
              (fun chi => R < chi.conductor),
              ‖bdhAmplitude S alpha r ell chi‖ ^ 2) ≤
            C * (1 + Real.log (2 * (N : ℝ) * (Q : ℝ))) ^ 12 *
              ((Q : ℝ) * (N : ℝ) ^ 2 / (R : ℝ) ^ (1 - eta) +
                (Q : ℝ) ^ (2 + eta) * (N : ℝ)) := by
  obtain ⟨C, hC, hm⟩ :=
    SharedFirstFactorHighConductor.auxiliary_highConductor_mean_le heta heta1
  refine ⟨C, hC, ?_⟩
  intro N Q R r hN hQ hR hr S alpha hS ha
  have hmean := hm N Q R r hN hQ hR hr (bdhAlphaStar S alpha)
    (fun n _ => bdhAlphaStar_norm_le_one S alpha ha n)
  refine le_trans (le_of_eq ?_) hmean
  apply sum_congr rfl
  intro ell _
  congr 1
  apply sum_congr rfl
  intro chi _
  rw [bdhAmplitude_star_prefix S alpha N r ell hS, norm_star]

/-- The literal unweighted high-conductor BDH energy, supplied by the
proved auxiliary mean and with exactly the logarithmic Abel cost. -/
theorem bdhHighEnergy_sum_le
    {eta : ℝ} (heta : 0 < eta) (heta1 : eta < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N H R r : ℕ, 0 < N → 0 < H → 0 < R → 0 < r →
        ∀ (S : Finset ℕ) (alpha : ℕ → ℂ),
          S ⊆ Icc 1 N → (∀ n ∈ S, ‖alpha n‖ ≤ 1) →
          (∑ ell ∈ Icc 1 H, bdhHighEnergy S alpha r ell R) ≤
            C * (1 + Real.log (2 * (N : ℝ) * (H : ℝ))) ^ 12 *
              ((N : ℝ) ^ 2 / (R : ℝ) ^ (1 - eta) +
                (H : ℝ) ^ (1 + eta) * (N : ℝ)) *
              (1 + Real.log (H : ℝ)) := by
  obtain ⟨C, hC, hm⟩ := bdhAmplitude_highConductor_weightedPrefix heta heta1
  refine ⟨C, hC, ?_⟩
  intro N H R r hN hH hR hr S alpha hS ha
  exact bdhHighEnergy_of_weightedPrefix S alpha r N H R eta C
    hN hH hR heta.le hC.le
    (fun Q hQ _ => hm N Q R r hN hQ hR hr S alpha hS ha)

end
end ImbalancedChen.Part3.M001
