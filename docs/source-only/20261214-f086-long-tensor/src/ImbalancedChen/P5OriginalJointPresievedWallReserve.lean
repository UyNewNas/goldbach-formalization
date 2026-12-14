import ImbalancedChen.P5OriginalJointPresievedWallFamilies
import ImbalancedChen.AffinePrimeWallReserve

/-!
F086 V4: choose ONE fixed fine mesh after all actual affine prime-wall
reserves have been selected. This restores the manuscript quantifier order:
wall width, then mesh, then N. No moving mesh or non-uniform F043 estimate
is required for this geometric boundary payment.
SOURCE ONLY / UNCOMPILED.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Filter Set
open scoped BigOperators
open All16MarkedCommonFineAssembly
open PresievedRoughGateMeshReserve

theorem wallPrimeFloor_lt_upper {rho : ℝ} :
    wallPrimeFloor rho < (59/250:ℝ) := by
  unfold wallPrimeFloor
  exact (min_le_right _ _).trans_lt (by norm_num)

theorem actualPrimeAffineWallStripMass_mono {d r : ℕ}
    (N : ℕ) (a b : ℝ) (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ)
    (c : Fin r → ℝ) {delta₁ delta₂ : ℝ} (hdelta : delta₁ ≤ delta₂) :
    actualPrimeAffineWallStripMass N (fun _ : Fin d => a) (fun _ => b) L c delta₁ ≤
      actualPrimeAffineWallStripMass N (fun _ : Fin d => a) (fun _ => b) L c delta₂ := by
  unfold actualPrimeAffineWallStripMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    obtain ⟨i,hi⟩ := hp'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      ⟨i,hi.trans hdelta⟩⟩
  · intro p hp hnot
    exact actualPrimeBoxWeight_nonneg (Finset.mem_filter.mp hp).1

theorem exists_fixed_mesh_for_wall_family {d r : ℕ}
    {a b C eps : ℝ} (ha : 0<a) (hab : a<b) (hC : 0<C) (heps : 0<eps)
    (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ)
    (hL : ∀ i, L i ≠ 0) :
    ∃ m N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N →
      actualPrimeAffineWallStripMass N (fun _ => a) (fun _ => b) L c
        (C*logPrimeMeshStep a b m) < eps := by
  obtain ⟨delta,hdelta,N₁,hN₁,hmass⟩ :=
    exists_actualPrimeAffineWallStrip_mass_lt ha hab L c hL eps heps
  have hstep : Tendsto (fun m : ℕ => C*logPrimeMeshStep a b m) atTop (𝓝 0) :=
    (tendsto_logPrimeMeshStep a b).const_mul C
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (hstep.eventually (gt_mem_nhds hdelta))
  refine ⟨m,N₁,hN₁,?_⟩
  intro N hN
  apply (actualPrimeAffineWallStripMass_mono N a b L c hm.le).trans_lt
  exact hmass N hN

theorem wallWidth_antitone {a b : ℝ} (hab : a≤b) {m₁ m₂ : ℕ}
    (hm : m₁≤m₂) :
    logPrimeMeshStep a b m₂ ≤ logPrimeMeshStep a b m₁ := by
  unfold logPrimeMeshStep
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity)
  exact_mod_cast Nat.add_le_add_right hm 1

def roughWallWidthFactor (r : ℕ) : ℝ :=
  2 + ∑ g : GateSlot r, ‖row g‖

theorem roughWallWidthFactor_pos (r : ℕ) : 0<roughWallWidthFactor r := by
  unfold roughWallWidthFactor
  have hsum : 0≤∑ g : GateSlot r, ‖row g‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  linarith

theorem exists_marked_wall_mesh_reserve
    (n : ℕ) (eta : ℚ) (rho eps : ℝ)
    (hrho : 0<rho) (heps : 0<eps) :
    ∃ m N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N →
      actualPrimeAffineWallStripMass N
        (fun _ : Fin 4 => wallPrimeFloor rho) (fun _ => (59/250:ℝ))
        (markWallLinear n) (markWallHeight n eta) (2*logPrimeMeshStep
          (wallPrimeFloor rho) (59/250) m) < eps := by
  exact exists_fixed_mesh_for_wall_family
    (wallPrimeFloor_pos hrho) wallPrimeFloor_lt_upper (by norm_num) heps
    (markWallLinear n) (markWallHeight n eta) (markWallLinear_ne_zero n eta)

theorem exists_rough_wall_mesh_reserve
    (r n : ℕ) (eta : ℚ) (rho eps : ℝ)
    (hrho : 0<rho) (heps : 0<eps) :
    ∃ m N₀ : ℕ, 2≤N₀ ∧ ∀ N : ℕ, N₀≤N →
      actualPrimeAffineWallStripMass N
        (fun _ : Fin r => wallPrimeFloor rho) (fun _ => (59/250:ℝ))
        (roughWallLinear r n) (roughWallHeight r n eta rho)
        (roughWallWidthFactor r * logPrimeMeshStep
          (wallPrimeFloor rho) (59/250) m) < eps := by
  exact exists_fixed_mesh_for_wall_family
    (wallPrimeFloor_pos hrho) wallPrimeFloor_lt_upper
    (roughWallWidthFactor_pos r) heps
    (roughWallLinear r n) (roughWallHeight r n eta rho)
    (roughWallLinear_ne_zero r n eta rho)

/-- One common mesh and one common N threshold pay the marked family and
EVERY residual rank r<=R. Each family is finite before N is allowed to vary.
This is the required epsilon -> width -> mesh -> N ordering. -/
theorem exists_common_fixed_wall_mesh
    (R n : ℕ) (eta : ℚ) (rho eps : ℝ)
    (hrho : 0<rho) (heps : 0<eps) :
    ∃ m N₀ : ℕ, 2≤N₀ ∧
      (∀ N : ℕ, N₀≤N →
        actualPrimeAffineWallStripMass N
          (fun _ : Fin 4 => wallPrimeFloor rho) (fun _ => (59/250:ℝ))
          (markWallLinear n) (markWallHeight n eta)
          (2*logPrimeMeshStep (wallPrimeFloor rho) (59/250) m) < eps/(R+2:ℝ)) ∧
      (∀ r : ℕ, r≤R → ∀ N : ℕ, N₀≤N →
        actualPrimeAffineWallStripMass N
          (fun _ : Fin r => wallPrimeFloor rho) (fun _ => (59/250:ℝ))
          (roughWallLinear r n) (roughWallHeight r n eta rho)
          (roughWallWidthFactor r * logPrimeMeshStep
            (wallPrimeFloor rho) (59/250) m) < eps/(R+2:ℝ)) := by
  have heps' : 0<eps/(R+2:ℝ) := div_pos heps (by positivity)
  obtain ⟨mM,NM,hNM,hMM⟩ :=
    exists_marked_wall_mesh_reserve n eta rho (eps/(R+2:ℝ)) hrho heps'
  choose mR hR2 hR using
    fun r : Fin (R+1) =>
      exists_rough_wall_mesh_reserve r.val n eta rho (eps/(R+2:ℝ)) hrho heps'
  let mSup := Finset.univ.sup mR
  let NSup := Finset.univ.sup (fun r : Fin (R+1) => Classical.choose (hR2 r))
  let m := max mM mSup
  let N₀ := max NM NSup
  have hmR (r : Fin (R+1)) : mR r ≤ m := by
    exact (Finset.le_sup (f := mR) (Finset.mem_univ r)).trans (le_max_right _ _)
  have hNR (r : Fin (R+1)) :
      Classical.choose (hR2 r) ≤ N₀ := by
    exact (Finset.le_sup (f := fun r => Classical.choose (hR2 r))
      (Finset.mem_univ r)).trans (le_max_right _ _)
  have hNM' : NM≤N₀ := le_max_left _ _
  refine ⟨m,N₀,le_trans hNM (le_max_left _ _),?_,?_⟩
  · intro N hN
    have hwidth : 2*logPrimeMeshStep (wallPrimeFloor rho) (59/250) m ≤
        2*logPrimeMeshStep (wallPrimeFloor rho) (59/250) mM :=
      mul_le_mul_of_nonneg_left
        (wallWidth_antitone (by linarith [wallPrimeFloor_pos hrho]) (le_max_left _ _))
        (by norm_num)
    exact (actualPrimeAffineWallStripMass_mono N _ _ _ _ hwidth).trans_lt
      (hMM N ((le_trans hNM' hN)))
  · intro r hr N hN
    let ri : Fin (R+1) := ⟨r,by omega⟩
    have hwidth : roughWallWidthFactor r * logPrimeMeshStep
        (wallPrimeFloor rho) (59/250) m ≤
        roughWallWidthFactor r * logPrimeMeshStep
        (wallPrimeFloor rho) (59/250) (mR ri) :=
      mul_le_mul_of_nonneg_left
        (wallWidth_antitone (by linarith [wallPrimeFloor_pos hrho]) (hmR ri))
        (by positivity)
    have hsmall := (hR ri) N ((hNR ri).trans hN)
    exact (actualPrimeAffineWallStripMass_mono N _ _ _ _ hwidth).trans_lt hsmall

#print axioms exists_fixed_mesh_for_wall_family
#print axioms exists_common_fixed_wall_mesh
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
