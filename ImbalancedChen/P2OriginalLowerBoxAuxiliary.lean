import ImbalancedChen.P2OriginalLowerCompactStartCapConstructor
import ImbalancedChen.ActualSelectedSubproductParameters

/-!
Proof evidence is recorded separately.

The original auxiliary-cover dichotomy on the actual lower-start compact
grid. Source: coefficient-appendix.tex, lines 48--79, frozen manuscript
b09e5791235ea2249ebc100db9d728251b276efa, blob
10f3e2efb2074a9b97148a5151956e1d450be13f.

Gamma is computed from the rational endpoints of `boxOfCode S code` and
is its literal CLOSED-BOX minimum of max(A,W). An ordered policy region
inside that box inherits a lower bound; its infimum is not identified
with the closed-box minimum. The physical cap stays Gamma-2e. The distinct
auxiliary level is selected once from the same rational box, before N.

This supplies the original uniform parameter reserves, not a selected
lower policy, its complete factorization, its signed PP or its density.
-/

namespace ImbalancedChen.P2OriginalLowerBoxAuxiliary

noncomputable section
open scoped Classical Topology
open Filter
open P2PhysicalIncomingPrefixCells (CellCode)
open P2OriginalLowerSelectedCapConstructor (Code)
open P2OriginalLowerBufferedAffineBoxes (inBox)
open P2OriginalLowerCompactStartCapConstructor

private theorem cell_bounds (S : CompactStart) (mesh : ℕ)
    (c : CellCode mesh) :
    (S.epsilon : ℝ) ≤ qCellLo S mesh c ∧
      (qCellLo S mesh c : ℝ) ≤ qCellHi S mesh c ∧
      (qCellHi S mesh c : ℝ) ≤ (startCutoff S.start : ℝ) := by
  have hab : (S.epsilon : ℝ) < (startCutoff S.start : ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  rw [qCellLo_cast, qCellHi_cast]
  cases c with
  | none => exact ⟨hab.le, le_rfl, le_rfl⟩
  | some j =>
      have h := logPrimeMeshLoHi_bounds (d := 1) hab mesh (fun _ => j) 0
      exact ⟨h.1, h.2.1.le, h.2.2⟩

private theorem cell_width_le (S : CompactStart) (mesh : ℕ)
    (c : CellCode mesh) :
    (qCellHi S mesh c : ℝ) - qCellLo S mesh c ≤
      logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh := by
  have hab : (S.epsilon : ℝ) < (startCutoff S.start : ℝ) := by
    exact_mod_cast S.epsilon_lt_start
  rw [qCellHi_cast, qCellLo_cast]
  cases c with
  | none =>
      simpa only [cellUpper, cellLower, sub_self] using
        (logPrimeMeshStep_pos hab mesh).le
  | some j =>
      change logPrimeMeshPoint _ _ mesh (j.val + 1) -
        logPrimeMeshPoint _ _ mesh j.val ≤ _
      rw [logPrimeMeshPoint_succ]
      exact le_of_eq (by ring)

/-- Both actual compact lower starts lie below h_s. In particular none
of the W reserves below assumes an extra first/second-coordinate bound. -/
theorem box_coordinate_bounds (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (x : Fin 5 → ℝ)
    (hx : inBox (boxOfCode S code) x) (i : Fin 5) :
    0 < x i ∧ x i ≤ (19/125 : ℝ) := by
  have h := cell_bounds S mesh (code i).1
  have he : (0 : ℝ) < S.epsilon := by exact_mod_cast S.epsilon_pos
  have hs : (startCutoff S.start : ℝ) ≤ (19/125 : ℝ) := by
    cases S.start <;> norm_num [startCutoff]
  exact ⟨he.trans_le (h.1.trans (hx i).1), (hx i).2.trans (h.2.2.trans hs)⟩

/-- The original whole-box Gamma, using the existing rational lower
endpoint of slot one and upper endpoint of slot three. -/
def rescueFloor (S : CompactStart) {mesh : ℕ} (code : Code mesh) : ℚ :=
  max ((1 + (boxOfCode S code).lo 0) / 2)
    (153/256 - 3 * (boxOfCode S code).hi 2 / 8)

/-- This is the physical level. No auxiliary cover changes it. -/
def physical (S : CompactStart) {mesh : ℕ} (code : Code mesh) (e : ℚ) : ℚ :=
  rescueFloor S code - 2 * e

/-- The source decision is made once on the complete rational box. -/
def auxiliary (S : CompactStart) {mesh : ℕ} (code : Code mesh) (e : ℚ) : ℚ :=
  if physical S code e + e/2 ≤ (1 + (boxOfCode S code).lo 0) / 2 then
    physical S code e + e/4
  else physical S code e + e

private theorem rescueFloor_cast (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) :
    (rescueFloor S code : ℝ) =
      max (VariableEnvelope.A ((boxOfCode S code).lo 0))
        (VariableEnvelope.B ((boxOfCode S code).hi 2)) := by
  unfold rescueFloor VariableEnvelope.A VariableEnvelope.B VariableEnvelope.cap
  push_cast
  congr 1
  ring

private theorem physical_cast (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) :
    (physical S code e : ℝ) = (rescueFloor S code : ℝ) - 2 * e := by
  unfold physical
  push_cast
  rfl

/-- Every actual point in the compact code box has the source envelope
above its computed Gamma, including points on any ordering wall. -/
theorem rescueFloor_le_point (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (x : Fin 5 → ℝ)
    (hx : inBox (boxOfCode S code) x) :
    (rescueFloor S code : ℝ) ≤
      max (VariableEnvelope.A (x 0)) (VariableEnvelope.B (x 2)) := by
  rw [rescueFloor_cast]
  apply max_le_max
  · have h := (hx 0).1
    dsimp [VariableEnvelope.A]
    linarith
  · have h := (hx 2).2
    dsimp [VariableEnvelope.B, VariableEnvelope.cap]
    linarith

/-- The extremal corner belongs to the actual CLOSED box. This makes
Gamma an exact minimum on that box, with no abstract infimum premise.
It makes no claim that the corner belongs to an ordered subregion. -/
theorem rescueFloor_isLeast (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) :
    IsLeast {r : ℝ | ∃ x : Fin 5 → ℝ, inBox (boxOfCode S code) x ∧
      r = max (VariableEnvelope.A (x 0)) (VariableEnvelope.B (x 2))}
      (rescueFloor S code : ℝ) := by
  let x : Fin 5 → ℝ := fun i =>
    if i = 2 then (boxOfCode S code).hi i else (boxOfCode S code).lo i
  have hx : inBox (boxOfCode S code) x := by
    intro i
    have h : ((boxOfCode S code).lo i : ℝ) ≤ (boxOfCode S code).hi i :=
      (cell_bounds S mesh (code i).1).2.1
    by_cases hi : i = 2
    · simpa only [x, if_pos hi] using And.intro h (le_refl ((boxOfCode S code).hi i : ℝ))
    · simpa only [x, if_neg hi] using And.intro (le_refl ((boxOfCode S code).lo i : ℝ)) h
  refine ⟨⟨x, hx, ?_⟩, ?_⟩
  · simpa [x] using rescueFloor_cast S code
  · rintro r ⟨y, hy, rfl⟩
    exact rescueFloor_le_point S code y hy

private theorem W_third_slot_reserve (z theta e kappa : ℝ)
    (hz : 0 ≤ z) (he : 0 ≤ e) (hk : kappa ≤ e)
    (hend : theta + e ≤ VariableEnvelope.B z) :
    (235/96 : ℝ) * e ≤
      actualSelectedSubproductUpper (1 + 3*kappa) theta - (2*theta - 1) - z := by
  have hfirst : (235/96 : ℝ) * e ≤
      (32 - 39*theta)/34 - (2*theta - 1) - z := by
    dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hend
    linarith
  have hsecond : (235/96 : ℝ) * e ≤
      (2 - 2*theta - 7*(1 + 3*kappa)/32)/3 - (2*theta - 1) - z := by
    dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hend
    linarith
  unfold actualSelectedSubproductUpper
  have hmin : (235/96 : ℝ)*e + (2*theta - 1) + z ≤
      min ((32 - 39*theta)/34) ((2 - 2*theta - 7*(1 + 3*kappa)/32)/3) :=
    le_min (by linarith) (by linarith)
  linarith

/-- The frozen manuscript's dichotomy for every actual lower compact box.
The width is that of the existing mesh; all coordinate restrictions are
derived from CompactStart. The W branch supplies both critical upper
constraints through the original `actualSelectedSubproductUpper` min. -/
theorem whole_box_auxiliary_dichotomy (S : CompactStart) {mesh : ℕ}
    (code : Code mesh) (e : ℚ) (he : 0 < e)
    (hmesh : logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh <
      (e : ℝ)/10) (kappa : ℝ) (hkappa : kappa ≤ (e : ℝ)/4) :
    let lambda : ℝ := physical S code e
    let ell : ℝ := auxiliary S code e
    lambda < ell ∧ ell ≤ lambda + e ∧
      ((ell = lambda + (e : ℝ)/4 ∧
        ∀ x : Fin 5 → ℝ, inBox (boxOfCode S code) x →
          ell + (e : ℝ)/8 ≤ actualSelectedSubproductV (1 + 3*kappa) (x 0)) ∨
       (ell = lambda + e ∧
        ∀ x : Fin 5 → ℝ, inBox (boxOfCode S code) x →
          9*(e : ℝ)/20 ≤ ell - VariableEnvelope.A (x 0) ∧
          (e : ℝ) ≤ VariableEnvelope.B (x 2) - ell ∧
          (3/256 : ℝ) ≤ 1 - ell - 2*x 1 ∧
          (235/96 : ℝ)*(e : ℝ) ≤
            actualSelectedSubproductUpper (1 + 3*kappa) ell - (2*ell - 1) - x 2)) := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  dsimp only
  by_cases hcase : physical S code e + e/2 ≤ (1 + (boxOfCode S code).lo 0)/2
  · have hell : (auxiliary S code e : ℝ) = (physical S code e : ℝ) + (e : ℝ)/4 := by
      simp only [auxiliary, if_pos hcase, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
    refine ⟨by rw [hell]; linarith, by rw [hell]; linarith, Or.inl ⟨hell, ?_⟩⟩
    intro x hx
    have hcaseR : (physical S code e : ℝ) + (e : ℝ)/2 ≤
        (1 + ((boxOfCode S code).lo 0 : ℝ))/2 := by exact_mod_cast hcase
    have hx0 := box_coordinate_bounds S code x hx 0
    have hAlo := (hx 0).1
    have htheta : (auxiliary S code e : ℝ) + (e : ℝ)/4 ≤ VariableEnvelope.v (x 0) := by
      rw [VariableEnvelope.v_eq_A (by dsimp [VariableEnvelope.mu]; linarith [hx0.2])]
      rw [hell]
      dsimp [VariableEnvelope.A]
      linarith
    exact actualSelectedSubproductV_residue_margin heR.le hkappa htheta
  · have hell : (auxiliary S code e : ℝ) = (physical S code e : ℝ) + (e : ℝ) := by
      simp only [auxiliary, if_neg hcase, Rat.cast_add]
    refine ⟨by rw [hell]; linarith, by rw [hell], Or.inr ⟨hell, ?_⟩⟩
    intro x hx
    have hcaseR : (1 + ((boxOfCode S code).lo 0 : ℝ))/2 <
        (physical S code e : ℝ) + (e : ℝ)/2 := by
      exact_mod_cast lt_of_not_ge hcase
    have hwidth := (cell_width_le S mesh (code 0).1).trans_lt hmesh
    have hxhi := (hx 0).2
    have hA : VariableEnvelope.A (x 0) <
        (physical S code e : ℝ) + 11*(e : ℝ)/20 := by
      dsimp only [boxOfCode] at hcaseR hxhi
      dsimp only [VariableEnvelope.A]
      linarith
    have hGamma := rescueFloor_le_point S code x hx
    have hphysical := physical_cast S code e
    have hW : (physical S code e : ℝ) + 2*(e : ℝ) ≤ VariableEnvelope.B (x 2) := by
      rcases le_max_iff.mp hGamma with hAcase | hWcase
      · exfalso
        linarith
      · linarith
    have hx1 := box_coordinate_bounds S code x hx 1
    have hx2 := box_coordinate_bounds S code x hx 2
    have htop : (auxiliary S code e : ℝ) ≤ (153/256 : ℝ) := by
      dsimp [VariableEnvelope.B, VariableEnvelope.cap] at hW
      rw [hell]
      linarith [hx2.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hell]
      linarith
    · rw [hell]
      linarith
    · linarith [hx1.2]
    · exact W_third_slot_reserve (x 2) (auxiliary S code e) e kappa hx2.1.le heR.le
        (by linarith) (by rw [hell]; linarith)

/-- One mesh threshold precedes every actual code box and every arithmetic
target N. There is no supplied finite-cover or endpoint-width hypothesis. -/
theorem exists_uniform_auxiliary_mesh (S : CompactStart) (e : ℚ) (he : 0 < e) :
    ∃ mesh0 : ℕ, ∀ mesh : ℕ, mesh0 ≤ mesh →
      logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ) mesh < (e : ℝ)/10 := by
  have heR : (0 : ℝ) < (e : ℝ)/10 := by exact_mod_cast (div_pos he (by norm_num : (0 : ℚ) < 10))
  exact Filter.eventually_atTop.mp
    ((tendsto_logPrimeMeshStep (S.epsilon : ℝ) (startCutoff S.start : ℝ)).eventually
      (gt_mem_nhds heR))

end
end ImbalancedChen.P2OriginalLowerBoxAuxiliary
