# G3 S1 actual lifted-atom prime test limit — 2026-12-10

Status ISOLATED_ACTUAL_CONSUMER_REPLAY_PASS. No global actual arithmetic mean, F/S1 or G3 root acceptance. Full transitive source/object provenance and independent kernel review remain open.

Base 436048bd3123b950ab8b3b4d9717af2a02e79ccd. Direct extraction from original P1OriginalVariableFourthEligibilityPartition (bf0be9083172c7dd8ec42125dc25369b16cae6de) wallForm_ne_zero, tendsto_test_finite_mixed_gates and P1ActualVariableFourthFifthCellTestLimit (ad3350c523c7de19c9218053d72867cec0c610d0) liftedWall_ne_zero, tendsto_original_source_liftedAtom_test. All original statements/proof bodies retained; only unnecessary opens omitted. Uses actual selected ownership, original source region and exact mixed weak/strict face ownership. No coarse substitution or new assumptions. Reused ActualIntegralLimit.olean (26ceabcd7b1193215adb14c70d771012e26d2963d3983a17f5b2887c76ed8e41).

Task a4522fc14399486fb7ab3ddecee74d76 exit 0, elapsed 8.902 s, 2 CPU 6144 MiB, timeout 100s. Replay /workspace/g3-s1-actual-atom-prime-limit-20261210.hwI2rr/AtomPrimeLimit.lean 6698 bytes SHA256 3a2dfa09a3b623f6f4c9d0d68b713775521da5f2cf4418776888a5b16e580607. New AtomPrimeLimit.olean SHA256 88537cb7c02c00bed6f65f577585b95ba1d71c87df5c63a77435efdb5691312f. Two clean axiom reports, only propext, Classical.choice, Quot.sound. Warnings only. Exact source reconstructed using identical extraction as submitted (6520 characters), separate cat task 2154219119064f448ff40f7f32e33f74 not needed to claim exact captured bytes; use compiler source hash to verify. No G19/C mutation; binary release upload unsupported.

## Replay reconstruction
```lean
import ActualIntegralLimit

namespace ImbalancedChen.P1OriginalVariableFourthEligibilityPartition
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators

open P2OriginalFourthCapProducerInterface
theorem wallForm_ne_zero {rows : Finset ProducerRow} (k : WallKey rows) : wallForm k ≠ 0 := by
  have hp : (ContinuousLinearMap.proj k.2.1 : Point →L[ℝ] ℝ) ≠ 0 := by
    intro h
    have hh := congrArg (fun F : Point →L[ℝ] ℝ => F (fun _ => 1)) h
    simp at hh
  cases h : k.2.2 <;> simp only [wallForm, h, Bool.false_eq_true, if_false, if_true]
  · exact neg_ne_zero.mpr hp
  · exact hp

theorem tendsto_test_finite_mixed_gates {d : ℕ} {κ : Type*} [Fintype κ]
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (L : κ → (Fin d → ℝ) →L[ℝ] ℝ) (c : κ → ℝ) (hL : ∀ k, L k ≠ 0)
    (R : Set (Fin d → ℝ)) (hR : MeasurableSet R)
    (hlo : ∀ t, (∀ k, L k t < c k) → t ∈ R)
    (hhi : ∀ t ∈ R, ∀ k, L k t ≤ c k)
    (f : (Fin d → ℝ) → ℝ) (hf : ContinuousOn f (univ.pi (fun _ : Fin d => Icc a b))) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N (fun _ : Fin d => a) (fun _ => b)
      (R.indicator f)) atTop
      (𝓝 (∫ t in logPrimeBox (fun _ : Fin d => a) (fun _ => b) ∩ R,
        f t * ∏ i, 1 / t i)) := by
  let eqv := Fintype.equivFin κ
  apply tendsto_actualPrimeBoxTestSum_cube_affineSandwich ha hab
    (fun j => L (eqv.symm j)) (fun j => c (eqv.symm j)) (fun j => hL _) R hR
  · intro t ht
    apply hlo t
    intro k
    simpa only [Equiv.symm_apply_apply] using ht (eqv k)
  · intro t ht j
    exact hhi t ht (eqv.symm j)
  · exact hf

end
end ImbalancedChen.P1OriginalVariableFourthEligibilityPartition

namespace ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit
noncomputable section
open Filter Topology MeasureTheory Set
open scoped Classical BigOperators
open P2OriginalFourthCapProducerInterface P1OriginalVariableFourthEligibilityPartition
theorem liftedWall_ne_zero {rows : Finset ProducerRow} (k : WallKey rows) :
    (wallForm k).comp firstFour ≠ 0 := by
  intro h
  have hh := congrArg (fun F : Point5 →L[ℝ] ℝ => F (fun _ => 1)) h
  cases hs : k.2.2 <;>
    simp [ContinuousLinearMap.comp_apply, wallForm, hs, firstFour] at hh

theorem tendsto_original_source_liftedAtom_test
    (e : ℚ) (chi : ℝ) (m : ℕ) (omega a : ℝ)
    (ha : 0 < a) (haRho : a < (19 / 96 : ℝ))
    (J5 : Finset (Label5 m)) (j : Label5 m)
    (hj : j ∈ P1OriginalCoarseFifthContinuation.selectedFifthCells e chi m omega J5)
    (rows : Finset ProducerRow) (s : Pattern rows)
    (f : Point5 → ℝ) (hf : ContinuousOn f (univ.pi (fun _ : Fin 5 => Icc a (19 / 96 : ℝ)))) :
    Tendsto (fun N : ℕ => actualPrimeBoxTestSum N
        (fun _ : Fin 5 => a) (fun _ => (19 / 96 : ℝ))
        ((P1OriginalFifthLimit.sourceRegion e chi m omega j ∩ liftedAtom rows s).indicator f)) atTop
      (𝓝 (∫ t in P1OriginalFifthIntegral.truncatedCell e chi m omega a j ∩ liftedAtom rows s,
        f t * ∏ i, 1 / t i)) := by
  rw [P1OriginalFifthLimit.truncatedCell_eq_inter_sourceRegion, inter_assoc]
  rw [P1OriginalFifthLimit.sourceRegion_eq_if e chi m omega J5 j hj]
  by_cases hs : P1OriginalHistoricalFifthOwnCubeAffineGates.firstStopCellCheck (e : ℝ) m j = true
  · simp only [if_pos hs]
    let lo := logPrimeMeshLo 0 (19 / 96) m j
    let hi := logPrimeMeshHi 0 (19 / 96) m j
    let L := historicalUnorderedThirdGateForms
    let c := P1OriginalHistoricalFifthOwnCubeAffineGates.parentBounds e m j
    let baseL := primeIcoBoxGateForms L
    let baseC := primeIcoBoxGateBounds lo hi c
    let O : WallKey rows → Point5 →L[ℝ] ℝ :=
      fun k => if s k then (wallForm k).comp firstFour else -((wallForm k).comp firstFour)
    let d : WallKey rows → ℝ := fun k => if s k then wallBound k else -wallBound k
    apply tendsto_test_finite_mixed_gates a (19 / 96) ha haRho
      (Sum.elim baseL O) (Sum.elim baseC d) ?_
      ((logPrimeMeshCell 0 (19 / 96) m j ∩ primeAffineGateRegion L c) ∩ liftedAtom rows s)
      ?_ ?_ ?_ f hf
    · intro k
      cases k with
      | inl k => exact primeIcoBoxGateForms_ne_zero L historicalUnorderedThirdGateForms_ne_zero k
      | inr k =>
        cases hsk : s k <;> simp only [Sum.elim_inr, O, hsk, Bool.false_eq_true, if_false, if_true]
        · exact neg_ne_zero.mpr (liftedWall_ne_zero k)
        · exact liftedWall_ne_zero k
    · exact ((measurableSet_logPrimeMeshCell 0 (19 / 96) m j).inter
        (measurableSet_primeAffineGateRegion L c)).inter (measurableSet_liftedAtom rows s)
    · intro t ht
      have hb := (mem_primeIcoBoxStrictGateRegion lo hi L c t).mp (fun k => ht (Sum.inl k))
      refine ⟨⟨mem_logPrimeBox.mpr (fun i => ⟨(hb.1 i).1.le, (hb.1 i).2⟩), hb.2⟩, ?_⟩
      intro k
      have hk := ht (Sum.inr k)
      cases hsk : s k
      · simpa only [Sum.elim_inr, O, d, hsk, Bool.false_eq_true, if_false,
          neg_apply, neg_lt_neg_iff, ContinuousLinearMap.comp_apply] using hk
      · have hk' : wallForm k (firstFour t) < wallBound k := by
          simpa only [Sum.elim_inr, O, d, hsk, if_true,
            ContinuousLinearMap.comp_apply] using hk
        simpa only [hsk, if_true] using hk'.le
    · intro t ht k
      cases k with
      | inl k =>
        have hb : ∀ k, baseL k t ≤ baseC k := by
          simp only [baseL, baseC, primeIcoBoxGateForms, primeIcoBoxGateBounds,
            Fin.forall_fin_add, Fin.append_left, Fin.append_right, neg_apply,
            ContinuousLinearMap.proj_apply, neg_le_neg_iff]
          exact ⟨fun i => (mem_logPrimeBox.mp ht.1.1 i).1,
            fun i => (mem_logPrimeBox.mp ht.1.1 i).2.le, fun q => (ht.1.2 q).le⟩
        exact hb k
      | inr k =>
        have hk := ht.2 k
        cases hsk : s k
        · have hk' : wallBound k < wallForm k (firstFour t) := by
            simpa only [hsk, Bool.false_eq_true, if_false] using hk
          simpa only [Sum.elim_inr, O, d, hsk, Bool.false_eq_true, if_false,
            neg_apply, neg_le_neg_iff, ContinuousLinearMap.comp_apply] using hk'.le
        · simpa only [Sum.elim_inr, O, d, hsk, if_true,
            ContinuousLinearMap.comp_apply] using hk
  · simp only [if_neg hs, empty_inter, inter_empty, indicator_empty,
      actualPrimeBoxTestSum, Pi.zero_apply, mul_zero, Finset.sum_const_zero, MeasureTheory.setIntegral_empty]
    exact tendsto_const_nhds

end
end ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit

#print axioms ImbalancedChen.P1OriginalVariableFourthEligibilityPartition.tendsto_test_finite_mixed_gates
#print axioms ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.tendsto_original_source_liftedAtom_test
```

## Actual output
```text
REPLAY=/workspace/g3-s1-actual-atom-prime-limit-20261210.hwI2rr/AtomPrimeLimit.lean
3a2dfa09a3b623f6f4c9d0d68b713775521da5f2cf4418776888a5b16e580607  /workspace/g3-s1-actual-atom-prime-limit-20261210.hwI2rr/AtomPrimeLimit.lean
6698 /workspace/g3-s1-actual-atom-prime-limit-20261210.hwI2rr/AtomPrimeLimit.lean
/workspace/g3-s1-actual-atom-prime-limit-20261210.hwI2rr/AtomPrimeLimit.lean:53:10: warning: This simp argument is unused:
  ContinuousLinearMap.comp_apply

Hint: Omit it from the simp argument list.
  [apply] simp [wallForm, hs, firstFour] at hh

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
/workspace/g3-s1-actual-atom-prime-limit-20261210.hwI2rr/AtomPrimeLimit.lean:125:29: warning: This simp argument is unused:
  Pi.zero_apply

Hint: Omit it from the simp argument list.
  [apply] simp only [if_neg hs, empty_inter, inter_empty, indicator_empty, actualPrimeBoxTestSum, mul_zero,
    Finset.sum_const_zero, MeasureTheory.setIntegral_empty]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'ImbalancedChen.P1OriginalVariableFourthEligibilityPartition.tendsto_test_finite_mixed_gates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.P1ActualVariableFourthFifthCellTestLimit.tendsto_original_source_liftedAtom_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
88537cb7c02c00bed6f65f577585b95ba1d71c87df5c63a77435efdb5691312f  /workspace/g3-s1-actual-atom-prime-limit-20261210.hwI2rr/AtomPrimeLimit.olean
ATOM_PRIME_LIMIT_PASS

```

## Next bounded task
2ee67abecd2742ffaac0d33a74e7b3e1 running at observation. Direct extract nine original declarations: actual_prime_test_eq_sum_atoms, tendsto_actualOld4_positiveCell_refinedIntegral, actualOld4_integral_eq_sum_atoms, tendsto_actualOld4_positiveCell_integral (ad3350c523c7de19c9218053d72867cec0c610d0); actualPrimeBoxTestSum_region_sub (P1CorrectedFifthCellArithmeticError); actual_new_primeTest_eq_sum_atoms, actualNew5_integral_eq_sum_atoms, tendsto_actualNew5_positiveCell_integral, tendsto_gatedTest_integral (86dcbf853c80fd412ce17312d01cd6fe82a2d37a). Reuse AtomPrimeLimit object; do not count until actual terminal receipt. Remaining exact arithmetic gap is actual uniform residual approximation plus positiveCellCharge_eq_residualSums and global actual source assembly. No original or S1 formula closure, no new certified finite coverage.
