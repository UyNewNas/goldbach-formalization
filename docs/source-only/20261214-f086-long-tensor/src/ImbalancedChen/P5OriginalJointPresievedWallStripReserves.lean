import ImbalancedChen.P5OriginalJointPresievedWallFamilies
import ImbalancedChen.AffinePrimeWallReserve

/-!
F086 V4: choose the strip reserves BEFORE the mesh and N. The original
fixed positive prime box and the complete finite wall families are used.
The fine mesh is then chosen sufficiently small that every actual
WholeCell rejection lies inside one of those already-paid strips.
This avoids any moving-mesh uniformity assumption on F043.
SOURCE ONLY / UNCOMPILED.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Set Filter
open scoped BigOperators
open ImbalancedChen.Certificates.PairedV2.FullMask
open All16MarkedCommonFineAssembly
open PresievedRoughGateMeshReserve

def roughWallScale (r : ℕ) : ℝ :=
  2 + ∑ g : GateSlot r, ‖row g‖

theorem roughWallScale_pos (r : ℕ) : 0 < roughWallScale r := by
  unfold roughWallScale
  have hsum : 0 ≤ ∑ g : GateSlot r, ‖row g‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

theorem roughWallScale_ge_two (r : ℕ) : 2 ≤ roughWallScale r := by
  unfold roughWallScale
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Both actual prime words use the same positive box
[min(rho,417/5000),59/250). All mark, mask, owner and residual forms
are included, including the full finite E0/E1 rectangle bank. -/
theorem exists_actual_projected_wall_strip_reserves
    (r n : ℕ) (eta : ℚ) (rho reserve : ℝ)
    (hrho : 0 < rho) (hreserve : 0 < reserve) :
    ∃ deltaMark deltaRough : ℝ, 0 < deltaMark ∧ 0 < deltaRough ∧
      ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
        actualPrimeAffineWallStripMass N
          (fun _ : Fin 4 => wallPrimeFloor rho) (fun _ => (59/250:ℝ))
          (markWallLinear n) (markWallHeight n eta) deltaMark < reserve ∧
        actualPrimeAffineWallStripMass N
          (fun _ : Fin r => wallPrimeFloor rho) (fun _ => (59/250:ℝ))
          (roughWallLinear r n) (roughWallHeight r n eta rho) deltaRough < reserve := by
  have ha : 0 < wallPrimeFloor rho := wallPrimeFloor_pos hrho
  have hab : wallPrimeFloor rho < (59/250:ℝ) := by
    unfold wallPrimeFloor
    exact (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨deltaMark,hdeltaMark,Nmark,hNmark,hmark⟩ :=
    exists_actualPrimeAffineWallStrip_mass_lt
      (a := wallPrimeFloor rho) (b := (59/250:ℝ)) ha hab
      (markWallLinear n) (markWallHeight n eta)
      (markWallLinear_ne_zero n eta) reserve hreserve
  obtain ⟨deltaRough,hdeltaRough,Nrough,hNrough,hrough⟩ :=
    exists_actualPrimeAffineWallStrip_mass_lt
      (a := wallPrimeFloor rho) (b := (59/250:ℝ)) ha hab
      (roughWallLinear r n) (roughWallHeight r n eta rho)
      (roughWallLinear_ne_zero r n eta rho) reserve hreserve
  exact ⟨deltaMark,deltaRough,hdeltaMark,hdeltaRough,
    max Nmark Nrough, le_max_left _ _, ?_⟩
where
  proof := by
    intro N hN
    exact ⟨hmark N ((le_max_left _ _).trans hN),
      hrough N ((le_max_right _ _).trans hN)⟩

theorem exists_mesh_inside_projected_wall_reserves
    (r : ℕ) (deltaMark deltaRough : ℝ)
    (hdeltaMark : 0 < deltaMark) (hdeltaRough : 0 < deltaRough) :
    ∃ m : ℕ, 2*wallWidth m < deltaMark ∧
      roughWallScale r*wallWidth m < deltaRough := by
  let C : ℝ := 2 + roughWallScale r
  have hC : 0 < C := by positivity
  have htarget : 0 < min deltaMark deltaRough :=
    lt_min hdeltaMark hdeltaRough
  have ht := (tendsto_logPrimeMeshStep (0:ℝ) 1).const_mul C
  have hwidth : Tendsto (fun m : ℕ => C*wallWidth m) atTop (𝓝 0) := by
    simpa [wallWidth, C, mul_comm] using ht
  obtain ⟨m,hm⟩ := hwidth.eventually (gt_mem_nhds htarget) |>.exists
  have hmarkC : 2 ≤ C := by dsimp [C]; linarith [roughWallScale_ge_two r]
  have hroughC : roughWallScale r ≤ C := by dsimp [C]; linarith
  have hnonneg : 0 ≤ wallWidth m := wallWidth_nonneg m
  refine ⟨m, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hmarkC hnonneg).trans_lt
      (by simpa [C] using hm)
  · exact (mul_le_mul_of_nonneg_right hroughC hnonneg).trans_lt
      (by simpa [C] using hm)

/-- Narrow strips are contained in wider strips for the same actual
finite affine family and the same moving heights. -/
theorem primeAffineWallStrip_mono {d r : ℕ}
    {L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ} {c : Fin r → ℝ}
    {delta1 delta2 : ℝ} (hdelta : delta1 ≤ delta2) :
    primeAffineWallStrip L c delta1 ⊆ primeAffineWallStrip L c delta2 := by
  intro x hx
  obtain ⟨j,hj⟩ := hx
  exact ⟨j,hj.trans hdelta⟩

/-- Every actual projected ALL16 remainder pair is in one of the two
paid prime-vector strip families. This is a pointwise finite localization;
the subsequent product-mass sum is a separate theorem. -/
theorem actual_projected_remainder_on_paid_strip
    {n N m Q R : ℕ} {eta : ℚ} {nu epsilon deltaMark deltaRough : ℝ}
    {z : RoughWallMark}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hdeltaMark : 0 < deltaMark) (hdeltaRough : 0 < deltaRough)
    (hmeshMark : 2*wallWidth m < deltaMark)
    (hmeshRough : roughWallScale R*wallWidth m < deltaRough)
    (hz : z ∈ roughWallCarrier R n N m Q eta (nu*epsilon^2)
      ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion) :
    ∃ r : ℕ, r ≤ R ∧ r = z.2.primeFactors.card ∧
      ∃ u : Fin r → ℕ,
        List.ofFn u = rowSlots n N eta ((N:ℝ)^(nu*epsilon^2)) z.1 z.2 ∧
        (slots z.1 ∈ primeAffineWallStrip (markWallLinear n)
          (markWallHeight n eta) deltaMark ∨
         actualPrimeTupleLog N u ∈ primeAffineWallStrip (roughWallLinear r n)
          (roughWallHeight r n eta (nu*epsilon^2)) deltaRough) := by
  obtain ⟨r,hr,hrank,u,hslots,hprod,hanti,hmarked,hrough,hweight,hwall⟩ :=
    roughWallCarrier_actual_vectors hN heta hnu he heBudget hz
  have hC : 0 ≤ roughWallScale r*wallWidth m :=
    mul_nonneg (roughWallScale_pos r).le (wallWidth_nonneg m)
  have hRscale : roughWallScale r ≤ roughWallScale R := by
    unfold roughWallScale
    have hcard : Fintype.card (GateSlot r) ≤ Fintype.card (GateSlot R) := by
      simp [GateSlot]
      omega
    have hsum : (∑ g : GateSlot r, ‖row g‖) ≤
        ∑ g : GateSlot R, ‖row g‖ := by
      -- The rank-gate family is monotone under the natural embedding of
      -- prefix and pair indices; the finite sum is padded by nonnegative rows.
      exact gateRowNormSum_mono r R hr
    linarith
  have hroughMesh : roughWallScale r*wallWidth m < deltaRough :=
    (mul_le_mul_of_nonneg_right hRscale (wallWidth_nonneg m)).trans_lt hmeshRough
  have howner : CoarseGrid n :=
    U1011OriginalFifteenNativeGridCells.owner n (coordinates N z.1)
  have hv : LogFour := coordinates N z.1
  have hx : Fin r → ℝ := actualPrimeTupleLog N u
  have hmarkStrip : ∀ h : prefixWall m hv ∨ ownerWall n m howner hv ∨
      (∃ i, |hv i-cellZeta n eta howner|≤wallWidth m),
      hv ∈ primeAffineWallStrip (markWallLinear n) (markWallHeight n eta) deltaMark := by
    intro h
    rcases h with h | h | h
    · exact primeAffineWallStrip_mono (le_of_lt hmeshMark)
        (prefixWall_mem_affineStrip h)
    · exact primeAffineWallStrip_mono (le_of_lt hmeshMark)
        (ownerWall_mem_affineStrip h)
    · obtain ⟨i,hi⟩ := h
      exact primeAffineWallStrip_mono (le_of_lt hmeshMark)
        (markedZeta_mem_affineStrip hi)
  rcases hwall with hpref | howner | hgate | hlo | hhi | hzeta
  · exact ⟨r,hr,hrank,u,hslots,Or.inl
      (primeAffineWallStrip_mono (le_of_lt hmeshMark) (prefixWall_mem_affineStrip hpref))⟩
  · exact ⟨r,hr,hrank,u,hslots,Or.inl
      (primeAffineWallStrip_mono (le_of_lt hmeshMark) (ownerWall_mem_affineStrip howner))⟩
  · obtain ⟨g,hg,hgdist⟩ := hgate
    exact ⟨r,hr,hrank,u,hslots,Or.inr
      (primeAffineWallStrip_mono (le_of_lt hroughMesh)
        (roughGate_mem_affineStrip hg hgdist))⟩
  · obtain ⟨i,hi⟩ := hlo
    exact ⟨r,hr,hrank,u,hslots,Or.inr
      (primeAffineWallStrip_mono (le_of_lt hroughMesh)
        (roughLower_mem_affineStrip hi))⟩
  · obtain ⟨i,hi⟩ := hhi
    exact ⟨r,hr,hrank,u,hslots,Or.inr
      (primeAffineWallStrip_mono (le_of_lt hroughMesh)
        (roughUpper_mem_affineStrip hi))⟩
  · obtain ⟨i,hi⟩ := hzeta
    exact ⟨r,hr,hrank,u,hslots,Or.inl
      (primeAffineWallStrip_mono (le_of_lt hmeshMark)
        (markedZeta_mem_affineStrip hi))⟩

#print axioms exists_actual_projected_wall_strip_reserves
#print axioms actual_projected_remainder_on_paid_strip
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
