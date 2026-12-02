import ImbalancedChen.P2EnhancedSingletonCrossingLong

/-!
The three original singleton counts with the full short contribution
and the long crossing contribution paid at the same Pan cutoff. The
remaining signed term is exactly the sum over whole cells.
-/

namespace ImbalancedChen.P2EnhancedSingletonAffineGate

noncomputable section

open Finset P2EnhancedSingletonSignedAP P2EnhancedNegativeSingletonBase
open P2EnhancedTwentyOneSameQWeighted Wu2008DoubleSieve
open P2EnhancedSingletonBaseIntegral (singletonBase)
open P2EnhancedTwentyOneManuscript (manuscriptSingle)
open MathlibNt.SieveTheory.LiuWeight (panModulusCutoff)
open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418
open scoped Classical

/-- The original three-count lower bound retains only the signed
whole-cell AP error. The integral loss and the normalized allowance
for the short and crossing parts are chosen independently. -/
theorem three_negative_singletons_with_whole_cell_remainder {ι : Type} {k : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ < 1) (ell s₀ : ℝ) (hell : ell < 1) (hs : 0 < s₀) (hs₅ : s₀ ≤ 5)
    (t : Fin 3 → ℝ) (ht : ∀ i, 2 ≤ t i ∧ t i ≤ s₀ ∧ 2 ≤ s₀ * (1 - 1 / t i))
    (epsMain epsError : ℝ) (hepsMain : 0 < epsMain) (hepsError : 0 < epsError) :
    let J := Fin 3 × Fin (⌊1 / ρ⌋₊ + 1)
    ∃ D : ℝ, 0 < D ∧ ∃ n₀ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ n₀, ∀ N ≥ N₀, Even N →
      ∀ cap : ℕ, (N : ℝ) ^ ρ ≤ (cap : ℝ) →
      ∀ (E : Finset ι) (b : ι → Fin k → ℕ) (weight : ι → ℝ),
      let B := fun j => ∏ u, b j u
      let Q := (N : ℝ) ^ ell
      let w := (N : ℝ) ^ ρ
      let X := panModulusCutoff N D
      let R := fun u : J => (singletonRoughAtoms N cap Q s₀ w t E B).filter
        (fun a => a.2.1 = u.1 ∧ a.2.2.2.primeFactors.card = u.2.val)
      let F := singletonRoughLongValue N cap X Q s₀ w B weight
      Set.InjOn b (E : Set ι) →
      (∀ j ∈ E, 0 ≤ weight j ∧ weight j ≤ 1 ∧ 1 < Q / (B j : ℝ)) →
      (∀ j ∈ E, ∀ u, (b j u).Prime ∧ ¬b j u ∣ N ∧ w ≤ (b j u : ℝ)) →
      (∀ j ∈ E, w ≤ cutoff Q (B j) s₀ ∧ cutoff Q (B j) s₀ ≤ (cap : ℝ)) →
      ∃ assign : (u : J) → SingletonAtom ι → Grid k u.2.val n,
        (∀ u a, a ∈ R u → actualPrimeTupleLog N
          (primeSlots (b a.1) a.2.2.1 (singletonRoughSlots a.2.2.2 u.2.val)) ∈
            logPrimeMeshCell 0 1 n (assign u a)) ∧
        let inner := fun u : J => innerCells k u.2.val n ρ ell s₀ (t u.1)
        ((∑ i : Fin 3, singletonBase s₀ (t i)) - epsMain) *
          (4 * logarithmicIntegral N * ∑ j ∈ E, weight j * wuSingularSeries (B j * N) /
            ((Nat.totient (B j) : ℝ) * Real.log (Q / B j))) +
          (∑ u : J, ∑ g ∈ inner u, ∑ a ∈ (R u).filter (fun a => assign u a = g), F a) -
          epsError * (logarithmicIntegral N * singularSeries N / Real.log (N : ℝ)) ≤
        ∑ j ∈ E, weight j * ∑ i : Fin 3,
          manuscriptSingle N (B j) (cutoff Q (B j) s₀) (cutoff Q (B j) (t i)) := by
  obtain ⟨D, hD, n₀, N₀, hN₀, hCells⟩ := exists_singleton_grouped_short_and_long_cells
    (ι := ι) (k := k) hρ hρ₁ ell s₀ hell hs t (fun i => (by norm_num : (0 : ℝ) < 2).trans_le (ht i).1)
    (fun i => (ht i).2.2) (epsError / 2) (half_pos hepsError)
  obtain ⟨T, _, hCount⟩ := three_negative_singletons_with_signed_remainder (ι := ι) hρ hepsMain
  refine ⟨D, hD, n₀, max N₀ T, hN₀.trans (le_max_left _ _), ?_⟩
  intro n hn N hN hEven cap hcap E b weight B Q w X R F hinj hWeight hb hcut
  have hNW : N₀ ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_right _ _).trans hN
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hQ : Q ≤ (N : ℝ) := by
    simpa only [Q, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hNreal hell.le
  have hB (j : ι) (hj : j ∈ E) : 0 < B j ∧ 0 ≤ weight j ∧ 1 < Q / (B j : ℝ) :=
    ⟨prod_pos fun i _ => (hb j hj i).1.pos, (hWeight j hj).1, (hWeight j hj).2.2⟩
  have hRough (j : ι) (hj : j ∈ E) (p : ℕ) (hp : p ∈ (B j).primeFactors) : w ≤ (p : ℝ) := by
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨i, _, hi⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hpp (hb j hj i).1).mp hi).symm ▸ (hb j hj i).2.2
  obtain ⟨⟨assign, hmesh, hsplit, hCross⟩, hShort⟩ := hCells n hn N hNW hEven cap hcap E b weight hinj
    (fun j hj => by rw [abs_of_nonneg (hWeight j hj).1]; exact (hWeight j hj).2.1)
    hb (fun j hj => (hcut j hj).1)
  refine ⟨assign, hmesh, ?_⟩
  have hMain := hCount N cap hNT hEven Q s₀ t E B weight hQ hs₅ ht hB hcut hRough
  rw [grouped_sum_split N cap Q s₀ t E B weight (X : ℝ)] at hMain
  simp only [Nat.cast_le, Nat.cast_lt] at hMain
  rw [hsplit] at hMain
  have hShortLower := (abs_le.mp hShort).1
  have hCrossLower := (abs_le.mp hCross).1
  dsimp only [B, Q, X, w, R, F] at hMain ⊢
  linarith only [hMain, hShortLower, hCrossLower]

end
end ImbalancedChen.P2EnhancedSingletonAffineGate
