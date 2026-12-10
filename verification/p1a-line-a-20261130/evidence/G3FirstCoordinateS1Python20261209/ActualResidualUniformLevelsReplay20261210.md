# G3 S1 compact-level actual residual threshold — minimal replay, 2026-12-10

Base 01cb862d90388b26ee93fd834cdcfba58798323e. Prior signed gated test limit accepted; actual arithmetic residual remains OPEN. Read-only supplier inventory task f6ead018031544a6b561762ac3029cff exited 0. ActualPrimeBoxOwnCubeResidual.olean not found in the two checked shared roots; do not recompile or redefine its whole module. Five necessary own-cube declarations already appear in accepted ZeroCutoff replay. Original RosserContinuousSourceUniformity and other original provider objects exist with identical hashes in the two checked roots. Original order preserved (C then G19), read-only.

```text
ORIGINAL_PROVIDER_OBJECTS
eaef873bd71bd39b4bfe21eb71d01b57d109fc2333a886f4183df585ae5fa9a0  /workspace/c-f086-enhanced-seed-positive-base-20261209/lib/ImbalancedChen/ActualPrimeBoxInitialSavingIntegral.olean
1edba3e104713282760391a4b26f18eedf2c2e90f830e41c6035b98a8aa1c2ac  /workspace/c-f086-enhanced-seed-positive-base-20261209/lib/ImbalancedChen/ActualRosserResidualDensity.olean
b4ecae23a966ccfabea1e27d16f70917a1154cdad5751751ffea9f418e5d7962  /workspace/c-f086-enhanced-seed-positive-base-20261209/lib/ImbalancedChen/RosserContinuousSourceUniformity.olean
eaef873bd71bd39b4bfe21eb71d01b57d109fc2333a886f4183df585ae5fa9a0  /workspace/g19-runtime/lib/ImbalancedChen/ActualPrimeBoxInitialSavingIntegral.olean
1edba3e104713282760391a4b26f18eedf2c2e90f830e41c6035b98a8aa1c2ac  /workspace/g19-runtime/lib/ImbalancedChen/ActualRosserResidualDensity.olean
b4ecae23a966ccfabea1e27d16f70917a1154cdad5751751ffea9f418e5d7962  /workspace/g19-runtime/lib/ImbalancedChen/RosserContinuousSourceUniformity.olean
REPLAY_DECLARATIONS
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:934:def primeTupleOwnCubeForm {k : ℕ} (t : Fin (k + 1) → ℝ) : ℝ :=
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:937:def actualPrimeTupleOwnCubeMinus {k : ℕ} (N cap : ℕ) (lambda : ℝ)
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:944:theorem actualPrimeTupleOwnCube_iff {k N : ℕ} (hN : 1 < N)
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:3897:def primeTupleMinusProfile {k : ℕ} (lambda : ℝ) (t : Fin (k + 1) → ℝ) : ℝ :=
/workspace/g3-s1-replay-handoff-20261210.E7XqmV/src/ZeroCutoff.lean:3919:theorem primeTupleMinusProfile_of_ownCube {k : ℕ} {lambda : ℝ}
PROVIDER_INVENTORY_PASS

```

Original P1VariableOwnCubeResidualUniformity blob 6c0c518fc994643e2b789b41c1216049afbc97cc. Only exists_actualPrimeTupleOwnCubeMinus_uniform_levels_threshold, exact statement/proof body, import ZeroCutoff in place of original full module. This is a candidate reduced import, not proven sufficient until exit 0. Task 922ff390205a4f62b4c4fc9b147633f6, initial state queued, 2 CPU, 10000 MiB, 13 GiB available gate, Lean -j1, 145s inner limit, 165s outer limit. No new hypotheses, no numerical scope change, no C/G19 writes. Require exact axiom report (standard only), object hash and UNIFORM_LEVELS_PASS before acceptance. Full original module build and independent kernel review remain open.

```lean
import ZeroCutoff
namespace ImbalancedChen.P1VariableOwnCubeResidualUniformity
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical BigOperators
theorem exists_actualPrimeTupleOwnCubeMinus_uniform_levels_threshold
    (k : ℕ) (a b lower upper : ℝ) (ha : 0 < a)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ cap : ℕ, (N : ℝ) ^ b ≤ (cap : ℝ) →
      ∀ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k + 1) => a) (fun _ => b),
        ∀ lambda ∈ Icc lower upper,
          |actualPrimeTupleOwnCubeMinus N cap lambda p -
            (if primeTupleOwnCubeForm (actualPrimeTupleLog N p) < lambda then
              primeTupleMinusProfile lambda (actualPrimeTupleLog N p) else 0)| < eta := by
  let C : Set (ℝ × (Fin (k + 1) → ℝ)) :=
    (Icc lower upper ×ˢ Set.univ.pi (fun _ => Icc a b)) ∩
      {q | primeTupleOwnCubeForm q.2 ≤ q.1}
  let F : (ℝ × (Fin (k + 1) → ℝ)) → ℝ × ℝ :=
    fun q => (q.1 - ∑ i, q.2 i, q.2 (Fin.last k))
  let T : Set (ℝ × ℝ) := F '' C
  have hform : Continuous (fun q : ℝ × (Fin (k + 1) → ℝ) =>
      primeTupleOwnCubeForm q.2) := by
    unfold primeTupleOwnCubeForm
    fun_prop
  have hC : IsCompact C :=
    (isCompact_Icc.prod (isCompact_univ_pi (fun _ => isCompact_Icc))).inter_right
      (isClosed_le hform continuous_fst)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hT : IsCompact T := hC.image hF
  have hparam : ∀ q ∈ T, 0 < q.2 ∧ 2 * q.2 ≤ q.1 := by
    rintro q ⟨⟨lambda, t⟩, ht, rfl⟩
    refine ⟨ha.trans_le (ht.1.2 _ (Set.mem_univ _)).1, ?_⟩
    have hh := ht.2
    change (∑ i, t i) + 2 * t (Fin.last k) ≤ lambda at hh
    dsimp [F]
    linarith
  obtain ⟨N₀, hN₀, hbound⟩ :=
    exists_actualSmallRosserMinusDensity_quotient_compact_normalized_threshold
      T hT hparam eta heta
  refine ⟨N₀, hN₀, ?_⟩
  intro N hN hEven cap hcap p hp lambda hlambda
  have hN1 : 1 < N := by omega
  have hpi := mem_actualPrimeBoxTuples_iff.mp hp
  have hpos : ∀ i, 0 < p i := fun i => (hpi i).1.pos
  have hdict := actualPrimeTupleOwnCube_iff hN1 p hpos lambda
  by_cases hg : primeTupleOwnCubeForm (actualPrimeTupleLog N p) < lambda
  · have hx := ((mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mp hp).2
    have ht : (lambda, actualPrimeTupleLog N p) ∈ C :=
      ⟨⟨hlambda, fun i _ =>
        ⟨(mem_logPrimeBox.mp hx i).1, (mem_logPrimeBox.mp hx i).2.le⟩⟩, hg.le⟩
    have hP : (0 : ℝ) < (∏ i, p i : ℕ) := by
      exact_mod_cast Finset.prod_pos (fun i _ => hpos i)
    have hy : (0 : ℝ) < p (Fin.last k) := by exact_mod_cast hpos (Fin.last k)
    have hparams : actualRosserQuotientParameters (N : ℝ) (∏ i, p i : ℕ)
        (p (Fin.last k) : ℝ) lambda = F (lambda, actualPrimeTupleLog N p) := by
      change (lambda - Real.log (∏ i, p i : ℕ) / Real.log (N : ℝ),
          actualPrimeTupleLog N p (Fin.last k)) =
        (lambda - ∑ i, actualPrimeTupleLog N p i, actualPrimeTupleLog N p (Fin.last k))
      rw [actualPrimeTupleLog_sum_prod p hpos]
    have hh := hbound N hN hEven _ _ lambda hP hy
      (by rw [hparams]; exact Set.mem_image_of_mem F ht) cap
      ((hpi (Fin.last k)).2.2.2.le.trans hcap)
    rw [actualPrimeTupleOwnCubeMinus, if_pos (hdict.mpr hg), if_pos hg,
      primeTupleMinusProfile_of_ownCube
        (ha.trans_le (ht.1.2 _ (Set.mem_univ _)).1) hg.le]
    simpa only [hparams, F] using hh
  · simp only [actualPrimeTupleOwnCubeMinus, if_neg (mt hdict.mp hg), if_neg hg,
      sub_self, abs_zero]
    exact heta
#print axioms exists_actualPrimeTupleOwnCubeMinus_uniform_levels_threshold
end
end ImbalancedChen.P1VariableOwnCubeResidualUniformity
```

Next only the original variable sum definition and weighted error limit, reusing this threshold and actual prime mass bound; no profile continuity assumption. No new F/S1 closure.
