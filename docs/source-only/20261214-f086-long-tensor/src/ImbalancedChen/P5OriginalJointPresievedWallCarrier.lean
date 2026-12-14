import ImbalancedChen.P5OriginalJointPresievedWallPrimeVectors
import ImbalancedChen.P5OriginalJointPresievedWallFamilies
import ImbalancedChen.P5OriginalJointPresievedWallReserve

/-! F086 V4: every actual projected remainder atom lies in one of the
fixed finite marked or rank-specific residual prime-wall families.
The common mesh is selected before N by the corresponding prime-mass
reserves. SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Set
open scoped BigOperators
open All16MarkedCommonFineAssembly
open PresievedRoughGateMeshReserve

theorem roughWallCarrier_mem_fixed_wall_union
    {n N m Q : ℕ} {eta : ℚ} {nu epsilon : ℝ} {z : RoughWallMark}
    (hN : 1<N) (heta : 0<eta) (hnu : 0<nu) (he : 0<epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hz : z ∈ roughWallCarrier (rankBound nu epsilon) n N m Q eta
      (nu*epsilon^2) ((N:ℝ)^(nu*epsilon)) FullMask.P1E0E1.pairRegion) :
    ∃ r : ℕ, r≤rankBound nu epsilon ∧
      ∃ u : Fin r → ℕ,
        (List.ofFn u).prod=z.2 ∧
        StrictAnti u ∧
        slots z.1 ∈ actualPrimeBoxTuples N
          (fun _ => wallPrimeFloor (nu*epsilon^2)) (fun _ => (59/250:ℝ)) ∧
        u ∈ actualPrimeBoxTuples N
          (fun _ => wallPrimeFloor (nu*epsilon^2)) (fun _ => (59/250:ℝ)) ∧
        roughWallWeight z =
          (∏ i : Fin 4,1/((slots z.1 i:ℝ)-1)) *
            (∏ i : Fin r,1/((u i:ℝ)-1)) ∧
        (slots z.1 ∈ primeAffineWallStrip (markWallLinear n)
          (markWallHeight n eta)
          (2*logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m) ∨
         u ∈ primeAffineWallStrip (roughWallLinear r n)
          (roughWallHeight r n eta (nu*epsilon^2))
          (roughWallWidthFactor r *
            logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m)) := by
  obtain ⟨r,hr,hlen,u,hslots,hprod,hanti,hmarkBox,hroughBox,hweight,hwall⟩ :=
    roughWallCarrier_actual_vectors hN heta hnu he heBudget hz
  let c := U1011OriginalFifteenNativeGridCells.owner n (coordinates N z.1)
  let v := coordinates N z.1
  let x := actualPrimeTupleLog N u
  have hstrips :
      v ∈ primeAffineWallStrip (markWallLinear n) (markWallHeight n eta)
        (2*logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m) ∨
      x ∈ primeAffineWallStrip (roughWallLinear r n)
        (roughWallHeight r n eta (nu*epsilon^2))
        (roughWallWidthFactor r *
          logPrimeMeshStep (wallPrimeFloor (nu*epsilon^2)) (59/250) m) := by
    rcases hwall with hpref | howner | hgate | hlower | hupper | hzeta
    · exact Or.inl (prefixWall_mem_affineStrip eta hpref)
    · exact Or.inl (ownerWall_mem_affineStrip eta howner)
    · obtain ⟨g,hg,hgwall⟩ := hgate
      exact Or.inr (roughGate_mem_affineStrip hg hgwall)
    · obtain ⟨i,hi⟩ := hlower
      exact Or.inr (roughLower_mem_affineStrip hi)
    · obtain ⟨i,hi⟩ := hupper
      exact Or.inr (roughUpper_mem_affineStrip hi)
    · obtain ⟨i,hi⟩ := hzeta
      exact Or.inl (markedZeta_mem_affineStrip hi)
  exact ⟨r,hr,u,hprod,hanti,hmarkBox,hroughBox,hweight,hstrips⟩

/-- The chosen fixed mesh makes the entire marked family and every
possible rough rank wall mass small, uniformly for all later N. -/
theorem actual_wall_family_mass_small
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
            (wallPrimeFloor rho) (59/250) m) < eps/(R+2:ℝ)) :=
  exists_common_fixed_wall_mesh R n eta rho eps hrho heps

#print axioms roughWallCarrier_mem_fixed_wall_union
#print axioms actual_wall_family_mass_small
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
