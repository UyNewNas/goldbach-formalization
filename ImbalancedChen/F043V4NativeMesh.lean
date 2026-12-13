import ImbalancedChen.F043V4NativeAlphabet
import ImbalancedChen.LogPrimeBoxMesh

/-! Literal native mesh definitions and equality from historical blobs
ff532e58d25e9ffcfff9e0b5be4010482712b8e7 and 8a02842281db34122b7ddb19b11c93dd8731aa4c.
Only namespace and import cut changed; preserve native physical alphabet. -/
namespace ImbalancedChen.F043V4.NativeMesh
noncomputable section
open scoped Classical BigOperators

def finePrimeSet (N cap : ℕ) (w Z a b : ℝ) : Finset ℕ :=
  (roughPrimeFinset N cap w Z).filter (fun p => (N : ℝ) ^ a ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ b)

def meshPrimeAlphabet (N cap : ℕ) (w Z : ℝ) (m : ℕ) (i : Fin (m + 1)) : Finset ℕ :=
  finePrimeSet N cap w Z (logPrimeMeshPoint 0 1 m i.val)
    (logPrimeMeshPoint 0 1 m (i.val + 1))

/-- This mesh is the ORIGINAL fine alphabet at tau=1/(m+1), intersected
with the unchanged physical rough set.  Enumeration caps and exclusions
are not silently replaced by those of the standalone fine interval. -/
theorem mesh_alphabet_eq_original_intersection (N cap m : ℕ) (w Z : ℝ)
    (i : Fin (m + 1)) :
    meshPrimeAlphabet N cap w Z m i =
      roughPrimeFinset N cap w Z ∩
        actualPrimeFineLabelFinset N (1 / (m + 1 : ℝ)) i.val := by
  have hlo : logPrimeMeshPoint 0 1 m i.val =
      (1 / (m + 1 : ℝ)) * (i.val : ℝ) := by
    simp only [logPrimeMeshPoint, logPrimeMeshStep]
    ring
  have hhi : logPrimeMeshPoint 0 1 m (i.val + 1) =
      (1 / (m + 1 : ℝ)) * ((i.val : ℝ) + 1) := by
    simp only [logPrimeMeshPoint, logPrimeMeshStep, Nat.cast_add, Nat.cast_one]
    ring
  ext p
  constructor
  · intro hp
    obtain ⟨hr, hl, hu⟩ := Finset.mem_filter.mp hp
    have hpr := mem_roughPrimeFinset.mp hr
    apply Finset.mem_inter.mpr
    refine ⟨hr, mem_actualPrimeFineLabelFinset.mpr ⟨hpr.2.1, hpr.2.2.1, ?_, ?_⟩⟩
    · simpa only [hlo] using hl
    · simpa only [hhi] using hu
  · intro hp
    obtain ⟨hr, hf⟩ := Finset.mem_inter.mp hp
    have h := mem_actualPrimeFineLabelFinset.mp hf
    apply Finset.mem_filter.mpr
    exact ⟨hr, by simpa only [hlo] using h.2.2.1, by simpa only [hhi] using h.2.2.2⟩

theorem commonAlphabet_eq (N m : ℕ) (hN : 1 ≤ N) (i : Fin (m+1)) :
    meshPrimeAlphabet N N 1 N m i =
      actualPrimeFineLabelFinset N (1/(m+1:ℝ)) i.val := by
  rw [mesh_alphabet_eq_original_intersection, nativeFineLabel_intersection_eq N m hN]

#print axioms mesh_alphabet_eq_original_intersection
#print axioms commonAlphabet_eq
end
end ImbalancedChen.F043V4.NativeMesh
