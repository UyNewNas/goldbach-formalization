# G3 S1 actual residual uniform levels — PASS, 2026-12-10

Base b61065c10bbac1ed7de4bcc2d98c62067051bdea. ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. Original exists_actualPrimeTupleOwnCubeMinus_uniform_levels_threshold from P1VariableOwnCubeResidualUniformity blob 6c0c518fc994643e2b789b41c1216049afbc97cc. Source reconstruction in ActualResidualUniformLevelsReplay20261210.md; SHA256 9d87b0d3bd31b4c92e2a73b2b2a43cec71115df8f4a7c8112cb3e7d56c372369. Object UniformLevels.olean SHA256 8e1869c1620f2fc2d34c237cd1ffb2d5b088d9221c3146fa5797cc3d6a580eb6. Task 922ff390205a4f62b4c4fc9b147633f6 exit 0, elapsed 103.124s, wall 102.93s, 2 CPU, 10000 MiB, Lean -j1. One standard axiom report. No original proof-body changes, no new math or assumptions. Full original module build, complete transitive provenance and independent kernel review remain open. No S1/F closure.

```text
AVAILABLE_KIB=19005784
REPLAY=/workspace/g3-s1-residual-uniform-levels-20261210.X82pg5/UniformLevels.lean
9d87b0d3bd31b4c92e2a73b2b2a43cec71115df8f4a7c8112cb3e7d56c372369  /workspace/g3-s1-residual-uniform-levels-20261210.X82pg5/UniformLevels.lean
3752 /workspace/g3-s1-residual-uniform-levels-20261210.X82pg5/UniformLevels.lean
'ImbalancedChen.P1VariableOwnCubeResidualUniformity.exists_actualPrimeTupleOwnCubeMinus_uniform_levels_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
WALL=102.93 USER=32.14 SYS=64.46 RSS=7056240 MAJFAULT=8592
8e1869c1620f2fc2d34c237cd1ffb2d5b088d9221c3146fa5797cc3d6a580eb6  /workspace/g3-s1-residual-uniform-levels-20261210.X82pg5/UniformLevels.olean
UNIFORM_LEVELS_PASS

```

Next original definition actualPrimeBoxVariableOwnCubeMinusSum and theorem tendsto_actualPrimeBoxVariableOwnCubeMinus_error. Reuse UniformLevels and actual prime mass providers; no new continuity or region regularity assumption. If a helper is missing, isolate exact original helper only. No claim before terminal acceptance.

```lean
import UniformLevels
namespace ImbalancedChen.P1VariableOwnCubeResidualUniformity
noncomputable section
open Filter Topology Set MeasureTheory
open scoped Classical BigOperators
def actualPrimeBoxVariableOwnCubeMinusSum (k N cap : ℕ) (a b : ℝ)
    (profile : (Fin (k + 1) → ℝ) → ℝ) (R : Set (Fin (k + 1) → ℝ)) : ℝ :=
  ∑ p ∈ actualPrimeBoxTuples N (fun _ : Fin (k + 1) => a) (fun _ => b),
    (∏ i, 1 / ((p i : ℝ) - 1)) *
      (if actualPrimeTupleLog N p ∈ R then
        actualPrimeTupleOwnCubeMinus N cap (profile (actualPrimeTupleLog N p)) p else 0)

/-- No continuity of the profile or regularity of R is assumed. Uniform
compact quotient control and bounded actual prime mass prove this error
estimate; the strict gate is the same in both summands. -/
theorem tendsto_actualPrimeBoxVariableOwnCubeMinus_error
    (k : ℕ) (a b lower upper : ℝ) (ha : 0 < a) (hab : a < b)
    (profile : (Fin (k + 1) → ℝ) → ℝ)
    (hprofile : ∀ t ∈ logPrimeBox (fun _ => a) (fun _ => b),
      profile t ∈ Icc lower upper)
    (R : Set (Fin (k + 1) → ℝ)) (cap : ℕ → ℕ)
    (hcap : ∀ᶠ N : ℕ in atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N},
      (N : ℝ) ^ b ≤ (cap N : ℝ)) :
    Tendsto (fun N : ℕ =>
      actualPrimeBoxVariableOwnCubeMinusSum k N (cap N) a b profile R -
        actualPrimeBoxTestSum N (fun _ : Fin (k + 1) => a) (fun _ => b)
          (fun t => if t ∈ R then
            (if primeTupleOwnCubeForm t < profile t then
              primeTupleMinusProfile (profile t) t else 0) else 0))
      (atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}) (𝓝 0) := by
  let l : Filter ℕ := atTop ⊓ Filter.principal {N : ℕ | 0 < N ∧ Even N}
  let T (N : ℕ) := actualPrimeBoxTuples N (fun _ : Fin (k + 1) => a) (fun _ => b)
  let w (_N : ℕ) (p : Fin (k + 1) → ℕ) := ∏ i, 1 / ((p i : ℝ) - 1)
  let f (N : ℕ) (p : Fin (k + 1) → ℕ) :=
    if actualPrimeTupleLog N p ∈ R then
      actualPrimeTupleOwnCubeMinus N (cap N) (profile (actualPrimeTupleLog N p)) p else 0
  let g (N : ℕ) (p : Fin (k + 1) → ℕ) :=
    if actualPrimeTupleLog N p ∈ R then
      (if primeTupleOwnCubeForm (actualPrimeTupleLog N p) < profile (actualPrimeTupleLog N p)
        then primeTupleMinusProfile (profile (actualPrimeTupleLog N p)) (actualPrimeTupleLog N p)
        else 0) else 0
  have hmasslimit := (tendsto_actualPrimeBoxMass (fun _ : Fin (k + 1) => a)
    (fun _ => b) (fun _ => ha) (fun _ => hab)).mono_left (show l ≤ atTop from inf_le_left)
  obtain ⟨M, hM, hmass⟩ := exists_eventually_bounded_mass_of_tendsto hmasslimit
  have hw : ∀ᶠ N in l, ∀ p ∈ T N, 0 ≤ w N p :=
    Filter.Eventually.of_forall (fun _ _ hp => actualPrimeBoxWeight_nonneg hp)
  have hfg : ∀ eta > 0, ∀ᶠ N in l, ∀ p ∈ T N, |f N p - g N p| < eta := by
    intro eta heta
    obtain ⟨N₀, hN₀, hbound⟩ :=
      exists_actualPrimeTupleOwnCubeMinus_uniform_levels_threshold
        k a b lower upper ha eta heta
    have hNat : ∀ᶠ N in l, N₀ ≤ N :=
      (eventually_ge_atTop N₀).filter_mono inf_le_left
    have hEven : ∀ᶠ N in l, 0 < N ∧ Even N :=
      Filter.Eventually.filter_mono inf_le_right (by simp)
    filter_upwards [hNat, hEven, hcap] with N hN hE hc p hp
    have hN1 : 1 < N := by omega
    have hx := ((mem_actualPrimeBoxTuples_log_iff hN1 _ _ p).mp hp).2
    dsimp [f, g]
    by_cases hR : actualPrimeTupleLog N p ∈ R
    · simpa only [if_pos hR] using
        hbound N hN hE.2 (cap N) hc p hp (profile (actualPrimeTupleLog N p))
          (hprofile _ hx)
    · simpa only [if_neg hR, sub_self, abs_zero] using heta
  exact tendsto_nonneg_weighted_sum_sub_zero_of_uniform T w f g M hM hw hmass hfg
#print axioms tendsto_actualPrimeBoxVariableOwnCubeMinus_error
end
end ImbalancedChen.P1VariableOwnCubeResidualUniformity
```
