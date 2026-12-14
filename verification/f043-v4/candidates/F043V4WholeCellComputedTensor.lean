import ImbalancedChen.F043V4WholeOrderCore
import ImbalancedChen.F043V4NativeMesh
import ImbalancedChen.F043V4ActualGroupTensor
import ImbalancedChen.P5All16MarkedCommonFineAssembly
import ImbalancedChen.P5All16ComputedWholeWordAssignment

/-! F043.6.roles / F043.word.rev1.
Literal WholeCell caller and computed ALL16 partition. The two historical
ALL16 imports are source-only and require an exact dependency replay.
This file does not claim that the arithmetic remainder is small. -/
namespace ImbalancedChen.P5Z.F043V4WholeCell
noncomputable section
open Classical Set
open scoped BigOperators
open ImbalancedChen ImbalancedChen.F043V4
open PresievedRoughGateMeshReserve All16MarkedCommonFineSource
open All16FineMeshGateScalar All16InnerCartesianDictionary
open All16MarkedFineScalarBudget All16MarkedCommonFineAssembly
open All16ComputedWholeWordAssignment ActualInnerMeshSeparatedGamma
open OriginalOrdinaryCommonBetaModel

theorem wholeCell_numeric_strict {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) :
    ((fullWord a j).map Fin.val).Pairwise (· > ·) := by
  have ha := (h.prefix _ (nativeMesh_lower_mem a)).2.2.2.1
  have hj := ((roughRegion_dictionary (cellEll n eta c) _).mp
    ((Finset.mem_filter.mp h.inner).2 _ (nativeMesh_lower_mem j))).2
  rw [← show nativeWholeNumericWord a j = (fullWord a j).map Fin.val from
    nativeWholeNumericWord_eq a j]
  exact nativeWholeNumericWord_strict a j (cellZeta n eta c)
    ha hj h.markedLower h.residualUpper

theorem wholeCell_numeric_multiplicity {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {c : CoarseGrid n} {a : Grid 4 m} {j : Grid r m}
    (h : WholeCell eta rho M c a j) :
    actualPrimeFineWordMultiplicity ((fullWord a j).map Fin.val) = 1 :=
  nativeWordMultiplicity_one _ (wholeCell_numeric_strict h).nodup

/-- The original common alphabet is not replaced by a different prime
carrier. Consume its literal intersection dictionary. -/
theorem originalCommonAlphabet_numeric (N m : ℕ) (hN : 1 ≤ N)
    (i : Fin (m+1)) :
    commonAlphabet N m i = actualPrimeFineLabelFinset N (1/(m+1:ℝ)) i.val := by
  unfold commonAlphabet
  rw [mesh_alphabet_eq_original_intersection,
    nativeFineLabel_intersection_eq N m hN]

theorem originalCommonBox_numeric (N m : ℕ) (hN : 1 ≤ N)
    (J : List (Fin (m+1))) :
    actualPrimeSlotBox (commonAlphabet N m) J =
      actualPrimeSlotBox (actualPrimeFineLabelFinset N (1/(m+1:ℝ))) (J.map Fin.val) := by
  induction J with
  | nil => rfl
  | cons i J ih =>
      simp only [List.map_cons, actualPrimeSlotBox,
        originalCommonAlphabet_numeric N m hN i, ih]

/-- The actual selected-mask or W program is evaluated on the same
physical upper endpoints, before transporting the labels to Nat. -/
def numericGroups (n N m r : ℕ) (eta : ℚ) (A : ℝ) (k : Key n m r) :
    List ℕ × List ℕ × List ℕ :=
  let g := labelGroups n N m r eta A k
  (g.1.map Fin.val, g.2.1.map Fin.val, g.2.2.map Fin.val)

theorem numericGroups_partition (n N m r : ℕ) (eta : ℚ) (A : ℝ)
    (k : Key n m r) :
    let g := numericGroups n N m r eta A k
    (g.1 ++ g.2.1 ++ g.2.2).Perm ((fullWord k.2.1 k.2.2).map Fin.val) := by
  have hp := (labelGroups_partition n N m r eta A k).map Fin.val
  simpa only [numericGroups, List.map_append] using hp

theorem numericGroups_multiplicities {n N m r : ℕ} {eta : ℚ} {rho A : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (h : WholeCell eta rho M k.1 k.2.1 k.2.2) :
    let g := numericGroups n N m r eta A k
    actualPrimeFineWordMultiplicity g.1 = 1 ∧
      actualPrimeFineWordMultiplicity g.2.1 = 1 ∧
      actualPrimeFineWordMultiplicity g.2.2 = 1 := by
  dsimp only
  let g := numericGroups n N m r eta A k
  have hp := numericGroups_partition n N m r eta A k
  have hnd := hp.nodup_iff.mpr (wholeCell_numeric_strict h).nodup
  obtain ⟨h1, h23, _⟩ := List.nodup_append.mp hnd
  obtain ⟨h2, h3, _⟩ := List.nodup_append.mp h23
  exact ⟨nativeWordMultiplicity_one _ h1,
    nativeWordMultiplicity_one _ h2, nativeWordMultiplicity_one _ h3⟩

/-- Exact local three-gamma identity on the original full common box.
No full-product Mobius factor is introduced in place of the row weight.
The original group program supplies its own partition. -/
theorem wholeCell_box_eq_computedTensor {n N m r : ℕ} (hN : 1 ≤ N)
    {eta : ℚ} {rho A : ℝ} {M : Set (ℝ × ℝ)} {k : Key n m r}
    (h : WholeCell eta rho M k.1 k.2.1 k.2.2) (H : ℕ → ℝ) :
    let g := numericGroups n N m r eta A k
    (∑ xs ∈ actualPrimeSlotBox (commonAlphabet N m) (fullWord k.2.1 k.2.2),
      H xs.prod) =
      ∑ a ∈ groupCarrier N (1/(m+1:ℝ)) g.1,
        ∑ b ∈ groupCarrier N (1/(m+1:ℝ)) g.2.1,
          ∑ d ∈ groupCarrier N (1/(m+1:ℝ)) g.2.2,
            groupGamma N (1/(m+1:ℝ)) g.1 a *
              groupGamma N (1/(m+1:ℝ)) g.2.1 b *
              groupGamma N (1/(m+1:ℝ)) g.2.2 d * H (a*b*d) := by
  dsimp only
  rw [originalCommonBox_numeric N m hN]
  obtain ⟨h1,h2,h3⟩ := numericGroups_multiplicities
    (N := N) (A := A) h
  have ht := actualThreeGroup_normalized N (1/(m+1:ℝ))
    ((fullWord k.2.1 k.2.2).map Fin.val)
    (numericGroups n N m r eta A k).1
    (numericGroups n N m r eta A k).2.1
    (numericGroups n N m r eta A k).2.2
    (numericGroups_partition n N m r eta A k).symm 1 H
  simpa only [wholeCell_numeric_multiplicity h, h1, h2, h3,
    Nat.cast_one, div_one, one_mul] using ht

/-- The genuine historical raw atom, with its original residual sign,
small e and beta, is represented by the computed three gamma factors.
The arithmetic wall remains in remainderRho, not in this atom. -/
theorem rawAtom_eq_computedTensor {n N m r : ℕ} (hN : 1 ≤ N)
    {eta : ℚ} {rho B A : ℝ} {M : Set (ℝ × ℝ)} {k : Key n m r}
    (hk : k ∈ certifiedKeys n m r eta rho M) (F : ℕ → ℝ) :
    let g := numericGroups n N m r eta A k
    rawAtomLinear n N m r eta rho B k F =
      (-1:ℝ)^r *
        ∑ e ∈ actualSmallRosserSupport N (cellCap n N eta k.1) ((N:ℝ)^rho),
          rawBetaWeight N (cellCap n N eta k.1) r ((N:ℝ)^rho) B e *
          (∑ a ∈ groupCarrier N (1/(m+1:ℝ)) g.1,
            ∑ b ∈ groupCarrier N (1/(m+1:ℝ)) g.2.1,
              ∑ d ∈ groupCarrier N (1/(m+1:ℝ)) g.2.2,
                groupGamma N (1/(m+1:ℝ)) g.1 a *
                groupGamma N (1/(m+1:ℝ)) g.2.1 b *
                groupGamma N (1/(m+1:ℝ)) g.2.2 d * F (e*(a*b*d))) := by
  dsimp only
  have h : WholeCell eta rho M k.1 k.2.1 k.2.2 :=
    (Finset.mem_filter.mp hk).2.1
  simp only [rawAtomLinear, inner_mesh_multiplicity_one (cellEll n eta k.1) h.inner,
    Nat.cast_one, div_one]
  apply congrArg (fun x : ℝ => (-1:ℝ)^r * x)
  apply Finset.sum_congr rfl
  intro e he
  rw [wholeCell_box_eq_computedTensor (A := A) hN h (fun q => F (e*q))]

#print axioms wholeCell_numeric_strict
#print axioms wholeCell_numeric_multiplicity
#print axioms originalCommonAlphabet_numeric
#print axioms originalCommonBox_numeric
#print axioms numericGroups_partition
#print axioms numericGroups_multiplicities
#print axioms wholeCell_box_eq_computedTensor
#print axioms rawAtom_eq_computedTensor
end
end ImbalancedChen.P5Z.F043V4WholeCell
