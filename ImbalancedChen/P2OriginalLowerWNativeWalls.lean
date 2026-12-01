import ImbalancedChen.P2OriginalLowerWNativeBinding
import ImbalancedChen.AffinePrimeWallReserve

/-!
The actual historical and parent checks of the literal third W row omit
improving retained points only near two original affine walls. The known
weighted prime-wall estimate pays for those points on the true compact
lower domain, with the reserve and mesh chosen before the target N.
-/

namespace ImbalancedChen.P2OriginalLowerWNativeWalls

noncomputable section

open Filter
open scoped Classical Topology
open P2LowerCapPlanIntegerRetention (coordinate retainEven)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff compactPlan baselineCap historicalGate)
open P2OriginalLowerSelectedCapConstructor (BranchTable)
open P2OriginalLowerBoxAuxiliary (physical)
open P2OriginalLowerWNativeBinding (nativeThirdCode retained_native_third_historical_wall
  native_W_parent_miss_le_point_gain)

def nativeWCheckWalls (j : Fin 2) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  if j = 0 then ContinuousLinearMap.proj 0 + (3 : ℝ) • ContinuousLinearMap.proj 1
  else ContinuousLinearMap.proj 2

def nativeWCheckHeights (parent : ℝ) (j : Fin 2) : ℝ :=
  if j = 0 then parent else (8 / 3 : ℝ) * (153 / 256 - parent)

private theorem nativeWCheckWalls_ne_zero (j : Fin 2) : nativeWCheckWalls j ≠ 0 := by
  intro hz
  fin_cases j
  · have hv := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (fun i => if i = 0 then 1 else 0)) hz
    norm_num [nativeWCheckWalls] at hv
  · have hv := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (fun i => if i = 2 then 1 else 0)) hz
    norm_num [nativeWCheckWalls] at hv

/-- The two source checks omit an arbitrarily small reciprocal-prime
wall mass on either actual compact lower start. The first branch uses
the retained second cube. The second uses a positive original W gain
before the buffered cap is compared to its parent. -/
theorem exists_native_W_guard_omission_reserve (S : CompactStart) (seedBuffer eta : ℝ)
    (heta : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ mesh0 N0 : ℕ, 2 ≤ N0 ∧
      (∀ N : ℕ, N0 ≤ N →
        actualPrimeAffineWallStripMass N (fun _ : Fin 3 => (S.epsilon : ℝ))
          (fun _ => (startCutoff S.start : ℝ)) nativeWCheckWalls
          (nativeWCheckHeights (baselineCap seedBuffer)) delta < eta) ∧
      (∀ (mesh N : ℕ), mesh0 ≤ mesh → ∀ (table : BranchTable mesh) (e : ℚ),
        (e : ℝ) ≤ (3 / 32 : ℝ) * delta → ∀ p : Fin 3 → ℕ,
        (∀ i, coordinate N (p i) ∈ Set.Icc (S.epsilon : ℝ) (startCutoff S.start : ℝ)) →
        retainEven (compactPlan S table seedBuffer) (S.epsilon : ℝ)
          (startCutoff S.start : ℝ) (baselineCap seedBuffer) N [p 2, p 1, p 0] = true →
        let code := nativeThirdCode S mesh N (p 0) (p 1) (p 2)
        (¬ historicalGate S 3 (baselineCap seedBuffer) code ∨
          (baselineCap seedBuffer < VariableEnvelope.B (coordinate N (p 2)) ∧
            (physical S code e : ℝ) ≤ baselineCap seedBuffer)) →
        (fun i : Fin 3 => coordinate N (p i)) ∈
          primeAffineWallStrip nativeWCheckWalls (nativeWCheckHeights (baselineCap seedBuffer)) delta) := by
  have heps : (0 : ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hab : (S.epsilon : ℝ) < (startCutoff S.start : ℝ) := by exact_mod_cast S.epsilon_lt_start
  obtain ⟨delta, hd, N₀, hN₀, hmass⟩ := exists_actualPrimeAffineWallStrip_mass_lt heps hab
    nativeWCheckWalls (nativeWCheckHeights (baselineCap seedBuffer)) nativeWCheckWalls_ne_zero eta heta
  obtain ⟨mesh₀, hmesh⟩ := Filter.eventually_atTop.mp
    ((tendsto_logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ)).eventually
      (gt_mem_nhds (show 0 < delta / 8 by positivity)))
  refine ⟨delta, hd, mesh₀, N₀, hN₀, hmass, ?_⟩
  intro mesh N hm table e he p hp hret
  dsimp only
  intro hfail
  have hstep := hmesh mesh hm
  rcases hfail with hhist | ⟨hpoint, hparent⟩
  · obtain ⟨hpos, hbound⟩ := retained_native_third_historical_wall S table seedBuffer
      (p 0) (p 1) (p 2) (hp 0) (hp 1) hret hhist
    refine ⟨0, ?_⟩
    have hsign : coordinate N (p 0) + 3 * coordinate N (p 1) - baselineCap seedBuffer < 0 := by
      linarith
    have heval : nativeWCheckWalls 0 (fun i : Fin 3 => coordinate N (p i)) -
        nativeWCheckHeights (baselineCap seedBuffer) 0 =
          coordinate N (p 0) + 3 * coordinate N (p 1) - baselineCap seedBuffer := by
      simp [nativeWCheckWalls, nativeWCheckHeights]
    rw [heval, abs_of_neg hsign]
    linarith
  · have hbound := native_W_parent_miss_le_point_gain S (p 0) (p 1) (p 2) e
      (baselineCap seedBuffer) (hp 2) hparent
    dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hpoint hbound
    have hsign : coordinate N (p 2) - (8 / 3 * (153 / 256 - baselineCap seedBuffer)) < 0 := by
      linarith
    refine ⟨1, ?_⟩
    simp only [nativeWCheckWalls, nativeWCheckHeights, show (1 : Fin 2) ≠ 0 by decide, if_false,
      ContinuousLinearMap.proj_apply, abs_of_neg hsign]
    linarith

end

end ImbalancedChen.P2OriginalLowerWNativeWalls
