import ImbalancedChen.F043V4NativeAll16BlockSum
import ImbalancedChen.F043V4All16ComputedSource

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, not kernel accepted.
The reconstructed sorted source and the original certified WholeCell
source are bound on the same physical coefficient, mesh and residual
word. The exact arithmetic remainder is retained. Historical source-only
dependencies remain necessary; this is not their recovery or a PP bound.
-/
namespace ImbalancedChen.P5Z.F043V4NativeWholeCellBridge
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open F043V4NativeOwnerBlocks F043V4OwnerInterleavings
open OriginalPresievedRoughPrimeSlots OriginalOrdinaryCommonBetaModel
open All16MarkedCommonFineSource All16MarkedCommonFineAssembly
open All16InnerCartesianDictionary PresievedRoughGateMeshReserve
open PresievedFineLabelPrimeBoxes

/-- A literal historical mesh box is the new owner-labelled box
on the very same original physical rough alphabet. -/
theorem historical_meshBox_eq_ownerBox (N cap m r : ℕ)
    (w Z : ℝ) (hN : 1 < N) (hZN : Z ≤ (N : ℝ)) (j : Grid r m) :
    All16FineMeshGateScalar.meshPrimeBox N cap w Z m j =
      actualPrimeSlotBox
        (ownerAlphabet N cap w Z (nativeOwner N cap m w Z))
        ((List.ofFn j).map Fin.val) := by
  unfold All16FineMeshGateScalar.meshPrimeBox
  have he (J : List (Fin (m+1))) :
      actualPrimeSlotBox (All16FineMeshGateScalar.meshPrimeAlphabet N cap w Z m) J =
        actualPrimeSlotBox (ownerAlphabet N cap w Z (nativeOwner N cap m w Z))
          (J.map Fin.val) := by
    induction J with
    | nil => rfl
    | cons i J ih =>
      have ha : All16FineMeshGateScalar.meshPrimeAlphabet N cap w Z m i =
          ownerAlphabet N cap w Z (nativeOwner N cap m w Z) i.val := by
        rw [native_ownerAlphabet_eq N cap m w Z hN hZN i]
        rw [All16FineMeshGateScalar.mesh_alphabet_eq_original_intersection,
          ImbalancedChen.F043V4.NativeMesh.mesh_alphabet_eq_original_intersection]
      simp only [List.map_cons, actualPrimeSlotBox, ha, ih]
  exact he _

/-- The actual original descending residual word of an inner box has
precisely the certified native label word, not just its multiset. -/
theorem inner_cell_canonicalNativeWord {N cap m r : ℕ} (hN : 1 < N)
    (w Z ell : ℝ) (hZN : Z ≤ (N : ℝ)) (hL : 1 < (N : ℝ)^ell)
    {j : Grid r m} (hj : j ∈ innerCells r 0 1 ell m)
    {ps : List ℕ} (hps : ps ∈ All16FineMeshGateScalar.meshPrimeBox N cap w Z m j) :
    canonicalNativeWord N cap m w Z ps.prod = (List.ofFn j).map Fin.val := by
  have hc := inner_box_tuple_eq_canonical hN w Z ell hL hj hps
  rw [historical_meshBox_eq_ownerBox N cap m r w Z hN hZN j] at hps
  have hm := (ownerBox_mem_iff N cap w Z (nativeOwner N cap m w Z)
    ((List.ofFn j).map Fin.val) ps).mp hps
  unfold canonicalNativeWord
  rw [← hc.2]
  exact hm.2

/-- Each certified inner residual box belongs to the actual canonical
sorted block key; no arbitrary owner word is supplied by the caller. -/
theorem inner_cell_canonicalNativeBlocks {N cap m r : ℕ} (hN : 1 < N)
    (w Z ell : ℝ) (hZN : Z ≤ (N : ℝ)) (hL : 1 < (N : ℝ)^ell)
    {j : Grid r m} (hj : j ∈ innerCells r 0 1 ell m)
    {ps : List ℕ} (hps : ps ∈ All16FineMeshGateScalar.meshPrimeBox N cap w Z m j) :
    canonicalNativeBlocks N cap m w Z ps.prod =
      actualPrimeFineLabelBlocksOfWord ((List.ofFn j).map Fin.val) := by
  unfold canonicalNativeBlocks
  rw [inner_cell_canonicalNativeWord hN w Z ell hZN hL hj hps]

/-- WholeCell supplies the actual physical cutoff and level from its
marked prefix, and the actual residual box from its own inner certificate. -/
theorem wholeCell_residual_block_key {n N m r : ℕ} (hN : 1 < N)
    {eta : ℚ} (heta : 0 < eta) {rho : ℝ} {M : Set (ℝ × ℝ)}
    {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j)
    {p : Fin 4 → ℕ} {u : Fin r → ℕ}
    (hp : p ∈ commonVectors N m 4 a) (hu : u ∈ commonVectors N m r j) :
    canonicalNativeBlocks N (cellCap n N eta c) m ((N : ℝ)^rho)
      (cellZ n N eta c) (List.ofFn u).prod =
        actualPrimeFineLabelBlocksOfWord ((List.ofFn j).map Fin.val) := by
  have ht := whole_prefix_actual hN h hp
  have ho := whole_prefix_owner hN h hp
  have hZ : U1011OriginalSixteenJointNearCapCompiler.Z n N eta (pack p) =
      cellZ n N eta c := by
    simp only [U1011OriginalSixteenJointNearCapCompiler.Z,
      U1011OriginalSixteenStaticNativeCompiler.selectedPolicy,
      U1011OriginalSixteenStaticNativeCompiler.ownerBox, ho,
      U1011OriginalSixteenJointNearCapCompiler.rowZ, cellZ, cellZeta]
  have hD : U1011OriginalSixteenJointNearCapCompiler.D n N eta (pack p) =
      (N : ℝ)^cellEll n eta c := by
    simp only [U1011OriginalSixteenJointNearCapCompiler.D,
      U1011OriginalSixteenStaticNativeCompiler.selectedPolicy,
      U1011OriginalSixteenStaticNativeCompiler.ownerBox, ho,
      U1011OriginalSixteenJointNearCapCompiler.rowD, cellEll]
  have hZN : cellZ n N eta c ≤ (N : ℝ) := by
    rw [← hZ]
    exact F043V4PhysicalCutoff.all16_physical_Z_le_N hN heta ht
  have hL : 1 < (N : ℝ)^cellEll n eta c := by
    rw [← hD]
    exact (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht).2.1
  exact inner_cell_canonicalNativeBlocks hN _ _ _ hZN hL h.inner
    (whole_residual_original_box hN h hu)

/-- The native sorted all16 source and the original computed three-group
source have the SAME signed coefficient and the SAME exact complement.
The choice of A is fixed per original key; no wall bound is inferred. -/
theorem native_sorted_source_eq_computed_tensor_plus_remainder
    (R n N m : ℕ) (hN : 1 < N) (eta : ℚ) (heta : 0 < eta)
    (rho B : ℝ) (M : Set (ℝ × ℝ)) (A : ∀ r, Key n m r → ℝ)
    (F : ℕ → ℝ) :
    F043V4NativeAll16BlockSum.all16BlockLinear n N m eta ((N : ℝ)^rho) B
        (U1011OriginalPairedRowPrimeTests.nativeMask M N) F =
      (∑ r ∈ Finset.range (R+1), ∑ k ∈ certifiedKeys n m r eta rho M,
        F043V4WholeCell.computedTensorAtom n N m r eta rho B (A r k) k F) +
      ∑ q ∈ remainderSupport R n N m eta rho M,
        remainderRho R n N m eta rho B M q * F q := by
  rw [← F043V4NativeAll16BlockSum.joint_linear_eq_sorted_blocks m hN heta
    (U1011OriginalPairedRowPrimeTests.nativeMask M N)]
  exact F043V4WholeCell.actual_all16_computed_tensor_plus_remainder_byKey
    R n N m hN eta heta rho B M A F

#print axioms historical_meshBox_eq_ownerBox
#print axioms inner_cell_canonicalNativeWord
#print axioms inner_cell_canonicalNativeBlocks
#print axioms wholeCell_residual_block_key
#print axioms native_sorted_source_eq_computed_tensor_plus_remainder
end
end ImbalancedChen.P5Z.F043V4NativeWholeCellBridge
