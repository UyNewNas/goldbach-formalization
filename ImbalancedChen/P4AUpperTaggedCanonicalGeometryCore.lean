import ImbalancedChen.P2CanonicalWallPrefixCore
import ImbalancedChen.P4AUpperTaggedParityCompiler
import ImbalancedChen.P2LowerCanonicalRetainedTrace

/-!
Canonical-prefix geometry of the actual tagged cells. Positivity follows
directly from the prime-factor word; no residual-mass estimate is imported.
-/
namespace ImbalancedChen.P4AUpperTaggedFrozenAdmissionCatalogue
noncomputable section
open scoped Classical BigOperators
open P4AUpperTaggedParityCompiler P2CanonicalWallFullResidualPayment

/-- Public conversion for the canonical prefix used by the existing
arithmetic wall supplier; its private prefix_ofFn cannot be imported. -/
theorem canonicalPrefix_ofFn {r d : ℕ} (hr : r ≤ d.primeFactorsList.length) :
    List.ofFn (canonicalPrefix r d) = d.primeFactorsList.reverse.take r := by
  unfold canonicalPrefix
  have hlen : (d.primeFactorsList.reverse.take r).reverse.length = r := by
    simp only [List.length_reverse, List.length_take, Nat.min_eq_left hr]
  simpa only [List.reverse_reverse] using primeHistoryTuple_ofFn hlen

theorem canonicalPrefix_strictAnti {N cap r d : ℕ} {omega v : ℝ}
    (hd : d ∈ «universe» N cap ((N : ℝ) ^ omega) ((N : ℝ) ^ v))
    (hr : r ≤ d.primeFactorsList.length) : StrictAnti (canonicalPrefix r d) := by
  obtain ⟨hsub, _⟩ := P2LowerCanonicalRetainedTrace.canonical_subword_of_universe
    N cap ((N : ℝ) ^ omega) ((N : ℝ) ^ v) hd
  have hp := (roughPrimeUniverse_pairwise_gt N cap ((N : ℝ) ^ omega)
    ((N : ℝ) ^ v)).sublist ((List.take_sublist r _).trans hsub)
  rw [← canonicalPrefix_ofFn hr] at hp
  exact List.pairwise_ofFn.mp hp

theorem canonicalPrefix_pos {N cap r d : ℕ} {omega v : ℝ}
    (hd : d ∈ «universe» N cap ((N : ℝ) ^ omega) ((N : ℝ) ^ v))
    (hr : r ≤ d.primeFactorsList.length) : ∀ i, 0 < canonicalPrefix r d i := by
  intro i
  have hm : canonicalPrefix r d i ∈ List.ofFn (canonicalPrefix r d) :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [canonicalPrefix_ofFn hr] at hm
  exact (Nat.prime_of_mem_primeFactorsList
    (List.mem_reverse.mp (List.mem_of_mem_take hm))).pos

/-- Whole-word label equality gives the exact label of every canonical
prefix slot, without a representative choice or a new mesh. -/
theorem cell_canonicalPrefix_label_eq
    (tag : ℕ → List Bool) (N cap : ℕ) (w z tau : ℝ)
    {r d e : ℕ} (he : e ∈ P4AUpperTaggedParityCompiler.cell tag N cap w z tau d)
    (hrd : r ≤ d.primeFactorsList.length) (i : Fin r) :
    primeLabel N tau (canonicalPrefix r d i) =
      primeLabel N tau (canonicalPrefix r e i) := by
  have hre : r ≤ e.primeFactorsList.length := by
    rw [cell_rank_preserved tag N cap w z tau he]
    exact hrd
  have hlabels := (cell_prime_labels tag N cap w z tau he).symm
  have htake :
      (d.primeFactorsList.reverse.take r).map (primeLabel N tau) =
        (e.primeFactorsList.reverse.take r).map (primeLabel N tau) := by
    simpa only [primeWordLabel, P2LowerFiniteCellRounding.label, List.map_take] using
      congrArg (List.take r) hlabels
  have hfun : (fun j : Fin r => primeLabel N tau (canonicalPrefix r d j)) =
      (fun j : Fin r => primeLabel N tau (canonicalPrefix r e j)) := by
    apply List.ofFn_injective
    change List.ofFn ((primeLabel N tau) ∘ canonicalPrefix r d) =
      List.ofFn ((primeLabel N tau) ∘ canonicalPrefix r e)
    rw [← List.map_ofFn, ← List.map_ofFn, canonicalPrefix_ofFn hrd,
      canonicalPrefix_ofFn hre]
    exact htake
  exact congrFun hfun i

theorem cell_canonicalPrefix_norm_sub_le
    (tag : ℕ → List Bool) (N cap : ℕ) (w z : ℝ) {tau : ℝ} (htau : 0 < tau)
    {r d e : ℕ} (he : e ∈ P4AUpperTaggedParityCompiler.cell tag N cap w z tau d)
    (hrd : r ≤ d.primeFactorsList.length) :
    ‖actualPrimeTupleLog N (canonicalPrefix r d) -
      actualPrimeTupleLog N (canonicalPrefix r e)‖ ≤ tau := by
  apply (pi_norm_le_iff_of_nonneg htau.le).mpr
  intro i
  have hi := same_primeLabel_coordinate_distance_lt N htau
    (cell_canonicalPrefix_label_eq tag N cap w z tau he hrd i)
  simpa only [Pi.sub_apply, Real.norm_eq_abs, actualPrimeTupleLog] using hi.le

end
end ImbalancedChen.P4AUpperTaggedFrozenAdmissionCatalogue
