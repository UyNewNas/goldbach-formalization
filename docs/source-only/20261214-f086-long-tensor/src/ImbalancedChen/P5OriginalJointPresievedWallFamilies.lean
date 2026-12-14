import ImbalancedChen.P5OriginalJointPresievedWallPrimeVectors
import ImbalancedChen.P5ZU1011OriginalSixteenWalls
import ImbalancedChen.P5ZU1011OriginalFifteenNativeGridCells
import ImbalancedChen.P5PresievedRoughGateMeshReserve
import ImbalancedChen.AffinePrimeWallReserve

/-!
F086 V4: finite proper affine wall families for the actual projected
ALL16 prime vectors. Marked-prefix, all adopted E0/E1 rectangle faces,
coarse owner faces, marked zeta faces, residual Rosser gates, and both
residual cutoff faces are enumerated explicitly. Every listed form is
nonzero. The family is fixed before N and before the arithmetic mask.
SOURCE ONLY / UNCOMPILED.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Set
open scoped Classical BigOperators
open ImbalancedChen.Certificates.PairedV2
open ImbalancedChen.Certificates.PairedV2.FullMask
open U11Integral
open All16MarkedCommonFineAssembly All16MarkedCommonFineSource
open PresievedRoughGateMeshReserve

abbrev CoarseGrid (n : ℕ) := U1011OriginalFifteenNativeGridCells.Grid n

inductive MarkWallIndex (n : ℕ)
  | prefix : Fin 4 → MarkWallIndex n
  | order : {ij : Fin 4 × Fin 4 // ij.1 < ij.2} → MarkWallIndex n
  | mask : FullMask.Row → Fin 2 → Bool → MarkWallIndex n
  | owner : CoarseGrid n → Fin 4 → Bool → MarkWallIndex n
  | zeta : CoarseGrid n → Fin 4 → MarkWallIndex n
  deriving DecidableEq, Fintype

inductive RoughWallIndex (r n : ℕ)
  | gate : CoarseGrid n → {g : GateSlot r // row g ≠ 0} → RoughWallIndex r n
  | lower : Fin r → RoughWallIndex r n
  | upper : CoarseGrid n → Fin r → RoughWallIndex r n
  deriving DecidableEq, Fintype

def markForm {n : ℕ} : MarkWallIndex n → LogFour →L[ℝ] ℝ
  | .prefix i =>
      if i.val = 0 then ContinuousLinearMap.proj 3
      else if i.val = 1 then ContinuousLinearMap.proj 1
      else ContinuousLinearMap.proj 0
  | .order ij => ContinuousLinearMap.proj ij.1.1 - ContinuousLinearMap.proj ij.1.2
  | .mask _ j _ =>
      ContinuousLinearMap.proj (if j.val = 0 then 0 else 1)
  | .owner _ i _ => ContinuousLinearMap.proj i
  | .zeta _ i => ContinuousLinearMap.proj i

def markHeight {n : ℕ} (eta : ℚ) : MarkWallIndex n → ℝ
  | .prefix i =>
      if i.val = 0 then 417/5000
      else if i.val = 1 then 19/125
      else if i.val = 2 then 59/250
      else 19/125
  | .order _ => 0
  | .mask s j upper =>
      if j.val = 0 then
        if upper then (tUpper (FullMask.indices s).1 : ℝ)
        else (tLower (FullMask.indices s).1 : ℝ)
      else if upper then (uUpper (FullMask.indices s).2 : ℝ)
      else (uLower (FullMask.indices s).2 : ℝ)
  | .owner c i upper =>
      if upper then logPrimeMeshHi
        (U1011OriginalFifteenNativeGridCells.lower : ℝ)
        (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c i
      else logPrimeMeshLo
        (U1011OriginalFifteenNativeGridCells.lower : ℝ)
        (U1011OriginalFifteenNativeGridCells.upper : ℝ) n c i
  | .zeta c _ => cellZeta n eta c

def roughForm {r n : ℕ} : RoughWallIndex r n → (Fin r → ℝ) →L[ℝ] ℝ
  | .gate _ g => row g.1
  | .lower i => ContinuousLinearMap.proj i
  | .upper _ i => ContinuousLinearMap.proj i

def roughHeight {r n : ℕ} (eta : ℚ) (rho : ℝ) : RoughWallIndex r n → ℝ
  | .gate c g => offset (cellEll n eta c) g.1
  | .lower _ => rho
  | .upper c _ => cellZeta n eta c

theorem markCoordinate_ne_zero (i : Fin 4) :
    (ContinuousLinearMap.proj i : LogFour →L[ℝ] ℝ) ≠ 0 :=
  U1011OriginalSixteenWalls.coordinateGate_ne_zero i

theorem markDifference_ne_zero {i j : Fin 4} (hij : i < j) :
    (ContinuousLinearMap.proj i - ContinuousLinearMap.proj j : LogFour →L[ℝ] ℝ) ≠ 0 := by
  intro hz
  have he := congrArg (fun L : LogFour →L[ℝ] ℝ => L (U1011OriginalSixteenWalls.basis i)) hz
  simp [U1011OriginalSixteenWalls.basis, hij.ne, hij.ne.symm, ContinuousLinearMap.sub_apply] at he

theorem markForm_ne_zero {n : ℕ} (eta : ℚ) (i : MarkWallIndex n) :
    markForm i ≠ 0 := by
  cases i with
  | prefix j =>
      by_cases h0 : j.val = 0
      · simpa [markForm,h0] using markCoordinate_ne_zero (3 : Fin 4)
      · by_cases h1 : j.val = 1
        · simpa [markForm,h0,h1] using markCoordinate_ne_zero (1 : Fin 4)
        · simpa [markForm,h0,h1] using markCoordinate_ne_zero (0 : Fin 4)
  | order ij =>
      exact markDifference_ne_zero ij.2
  | mask s j upper =>
      exact markCoordinate_ne_zero (if j.val = 0 then 0 else 1)
  | owner c j upper =>
      exact markCoordinate_ne_zero j
  | zeta c j =>
      exact markCoordinate_ne_zero j

theorem roughCoordinate_ne_zero {r : ℕ} (i : Fin r) :
    (ContinuousLinearMap.proj i : (Fin r → ℝ) →L[ℝ] ℝ) ≠ 0 := by
  intro hz
  have h := congrArg (fun L : (Fin r → ℝ) →L[ℝ] ℝ => L (Pi.single i (1:ℝ))) hz
  simpa using h

theorem roughForm_ne_zero {r n : ℕ} (eta : ℚ) (rho : ℝ)
    (i : RoughWallIndex r n) : roughForm i ≠ 0 := by
  cases i with
  | gate c g => exact g.2
  | lower j => exact roughCoordinate_ne_zero j
  | upper c j => exact roughCoordinate_ne_zero j

def markWallLinear (n : ℕ) (i : Fin (Fintype.card (MarkWallIndex n))) :
    LogFour →L[ℝ] ℝ :=
  markForm ((Fintype.equivFin (MarkWallIndex n)).symm i)

def markWallHeight (n : ℕ) (eta : ℚ)
    (i : Fin (Fintype.card (MarkWallIndex n))) : ℝ :=
  markHeight eta ((Fintype.equivFin (MarkWallIndex n)).symm i)

theorem markWallLinear_ne_zero (n : ℕ) (eta : ℚ)
    (i : Fin (Fintype.card (MarkWallIndex n))) : markWallLinear n i ≠ 0 :=
  markForm_ne_zero eta _

def roughWallLinear (r n : ℕ) (i : Fin (Fintype.card (RoughWallIndex r n))) :
    (Fin r → ℝ) →L[ℝ] ℝ :=
  roughForm ((Fintype.equivFin (RoughWallIndex r n)).symm i)

def roughWallHeight (r n : ℕ) (eta : ℚ) (rho : ℝ)
    (i : Fin (Fintype.card (RoughWallIndex r n))) : ℝ :=
  roughHeight eta rho ((Fintype.equivFin (RoughWallIndex r n)).symm i)

theorem roughWallLinear_ne_zero (r n : ℕ) (eta : ℚ) (rho : ℝ)
    (i : Fin (Fintype.card (RoughWallIndex r n))) : roughWallLinear r n i ≠ 0 :=
  roughForm_ne_zero eta rho _

theorem prefixWall_mem_affineStrip {n m : ℕ} (eta : ℚ) {v : LogFour}
    (h : prefixWall m v) :
    v ∈ primeAffineWallStrip (markWallLinear n) (markWallHeight n eta)
      (2*wallWidth m) := by
  rcases h with h3 | h1 | h0 | horder | hswitch | hmask
  · refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.prefix 0), ?_⟩
    simpa [markWallLinear,markWallHeight,markForm,markHeight] using (h3.trans (by linarith [wallWidth_nonneg m]))
  · refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.prefix 1), ?_⟩
    simpa [markWallLinear,markWallHeight,markForm,markHeight] using (h1.trans (by linarith [wallWidth_nonneg m]))
  · refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.prefix 2), ?_⟩
    simpa [markWallLinear,markWallHeight,markForm,markHeight] using (h0.trans (by linarith [wallWidth_nonneg m]))
  · obtain ⟨i,j,hij,hijv⟩ := horder
    refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.order ⟨(i,j),hij⟩), ?_⟩
    simpa [markWallLinear,markWallHeight,markForm,markHeight,affineValue] using
      (show |(ContinuousLinearMap.proj i - ContinuousLinearMap.proj j) v - 0|
          ≤ 2*wallWidth m by simpa using hijv)
  · refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.prefix 3), ?_⟩
    simpa [markWallLinear,markWallHeight,markForm,markHeight] using (hswitch.trans (by linarith [wallWidth_nonneg m]))
  · obtain ⟨s,hs⟩ := hmask
    rcases hs with htlo | hthi | hulo | huhi
    · refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.mask s 0 false), ?_⟩
      simpa [markWallLinear,markWallHeight,markForm,markHeight] using (htlo.trans (by linarith [wallWidth_nonneg m]))
    · refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.mask s 0 true), ?_⟩
      simpa [markWallLinear,markWallHeight,markForm,markHeight] using (hthi.trans (by linarith [wallWidth_nonneg m]))
    · refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.mask s 1 false), ?_⟩
      simpa [markWallLinear,markWallHeight,markForm,markHeight] using (hulo.trans (by linarith [wallWidth_nonneg m]))
    · refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.mask s 1 true), ?_⟩
      simpa [markWallLinear,markWallHeight,markForm,markHeight] using (huhi.trans (by linarith [wallWidth_nonneg m]))

theorem ownerWall_mem_affineStrip {n m : ℕ} (eta : ℚ) {c : CoarseGrid n} {v : LogFour}
    (h : ownerWall n m c v) :
    v ∈ primeAffineWallStrip (markWallLinear n) (markWallHeight n eta)
      (2*wallWidth m) := by
  obtain ⟨i, hwall⟩ := h
  rcases hwall with hlo | hhi
  · refine ⟨(Fintype.equivFin (MarkWallIndex n))
      (MarkWallIndex.owner c i false), ?_⟩
    simpa [markWallLinear,markWallHeight,markForm,markHeight] using (hlo.trans (by linarith [wallWidth_nonneg m]))
  · refine ⟨(Fintype.equivFin (MarkWallIndex n))
      (MarkWallIndex.owner c i true), ?_⟩
    simpa [markWallLinear,markWallHeight,markForm,markHeight] using (hhi.trans (by linarith [wallWidth_nonneg m]))

theorem markedZeta_mem_affineStrip {n m : ℕ} {eta : ℚ} {c : CoarseGrid n}
    {v : LogFour} {i : Fin 4} (h : |v i-cellZeta n eta c| ≤ wallWidth m) :
    v ∈ primeAffineWallStrip (markWallLinear n) (markWallHeight n eta)
      (2*wallWidth m) := by
  refine ⟨(Fintype.equivFin (MarkWallIndex n)) (MarkWallIndex.zeta c i), ?_⟩
  simpa [markWallLinear,markWallHeight,markForm,markHeight] using (h.trans (by linarith [wallWidth_nonneg m]))

theorem roughGate_mem_affineStrip {r n m : ℕ} {eta : ℚ} {rho : ℝ}
    {c : CoarseGrid n} {v : Fin r → ℝ} {g : GateSlot r}
    (hg : row g ≠ 0)
    (h : |row g v-offset (cellEll n eta c) g| ≤ ‖row g‖*wallWidth m) :
    v ∈ primeAffineWallStrip (roughWallLinear r n) (roughWallHeight r n eta rho)
      ((2+∑ g : GateSlot r, ‖row g‖)*wallWidth m) := by
  refine ⟨(Fintype.equivFin (RoughWallIndex r n))
    (RoughWallIndex.gate c ⟨g,hg⟩), ?_⟩
  have hnorm : ‖row g‖ ≤ 2+∑ g : GateSlot r, ‖row g‖ := by
    have hs := Finset.single_le_sum
      (f := fun g : GateSlot r => ‖row g‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ g)
    linarith
  simpa [roughWallLinear,roughWallHeight,roughForm,roughHeight] using
    (h.trans (mul_le_mul_of_nonneg_right hnorm (wallWidth_nonneg m)))

theorem roughLower_mem_affineStrip {r n m : ℕ} {eta : ℚ} {rho : ℝ}
    {v : Fin r → ℝ} {i : Fin r}
    (h : |v i-rho| ≤ wallWidth m) :
    v ∈ primeAffineWallStrip (roughWallLinear r n) (roughWallHeight r n eta rho)
      ((2+∑ g : GateSlot r, ‖row g‖)*wallWidth m) := by
  refine ⟨(Fintype.equivFin (RoughWallIndex r n)) (RoughWallIndex.lower i), ?_⟩
  have hscale : (1:ℝ) ≤ 2+∑ g : GateSlot r, ‖row g‖ := by
    have hs : 0≤∑ g : GateSlot r, ‖row g‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hwidth : wallWidth m ≤ (2+∑ g : GateSlot r, ‖row g‖)*wallWidth m := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (wallWidth_nonneg m)
  simpa [roughWallLinear,roughWallHeight,roughForm,roughHeight] using h.trans hwidth

theorem roughUpper_mem_affineStrip {r n m : ℕ} {eta : ℚ} {rho : ℝ}
    {c : CoarseGrid n} {v : Fin r → ℝ} {i : Fin r}
    (h : |v i-cellZeta n eta c| ≤ wallWidth m) :
    v ∈ primeAffineWallStrip (roughWallLinear r n) (roughWallHeight r n eta rho)
      ((2+∑ g : GateSlot r, ‖row g‖)*wallWidth m) := by
  refine ⟨(Fintype.equivFin (RoughWallIndex r n))
    (RoughWallIndex.upper c i), ?_⟩
  have hscale : (1:ℝ) ≤ 2+∑ g : GateSlot r, ‖row g‖ := by
    have hs : 0≤∑ g : GateSlot r, ‖row g‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hwidth : wallWidth m ≤ (2+∑ g : GateSlot r, ‖row g‖)*wallWidth m := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (wallWidth_nonneg m)
  simpa [roughWallLinear,roughWallHeight,roughForm,roughHeight] using h.trans hwidth

#print axioms markForm_ne_zero
#print axioms roughForm_ne_zero
#print axioms prefixWall_mem_affineStrip
#print axioms ownerWall_mem_affineStrip
#print axioms roughGate_mem_affineStrip
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
