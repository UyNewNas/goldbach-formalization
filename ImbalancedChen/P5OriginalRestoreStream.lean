import ImbalancedChen.P5OriginalRestoreIntegerEval

/-! Stream the literal source grid, with an exact decomposition into
consecutive outer-index chunks. The large finite set is never unfolded
during the proof of the sum identity. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open scoped BigOperators

private def gridK (a i j k : ℕ) : Finset RestoreBox :=
  (Finset.Ico a k).image fun l => ![i,j,k,l]
private def gridJ (a i j : ℕ) : Finset RestoreBox :=
  (Finset.Ico (a+1) j).biUnion (gridK a i j)
private def gridI (a i : ℕ) : Finset RestoreBox :=
  (Finset.Ico (a+2) i).biUnion (gridJ a i)
private def gridAll (a b : ℕ) : Finset RestoreBox :=
  (Finset.Ico (a+3) b).biUnion (gridI a)

private theorem gridK_coord (a i j k : ℕ) {x : RestoreBox} (hx : x ∈ gridK a i j k) :
    x 0=i ∧ x 1=j ∧ x 2=k := by
  obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨rfl,rfl,rfl⟩

private theorem gridJ_coord (a i j : ℕ) {x : RestoreBox} (hx : x ∈ gridJ a i j) :
    x 0=i ∧ x 1=j := by
  obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hx
  exact ⟨(gridK_coord _ _ _ _ hk).1,(gridK_coord _ _ _ _ hk).2.1⟩

private theorem gridI_coord (a i : ℕ) {x : RestoreBox} (hx : x ∈ gridI a i) :
    x 0=i := by
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
  exact (gridJ_coord _ _ _ hj).1

private theorem gridK_sum (a i j k : ℕ) (f : RestoreBox → ℕ) :
    (∑ x ∈ gridK a i j k, f x) = ∑ l ∈ Finset.Ico a k, f ![i,j,k,l] := by
  unfold gridK
  apply Finset.sum_image
  intro l _ l' _ he
  exact congrFun he (3:Fin 4)

private theorem gridJ_sum (a i j : ℕ) (f : RestoreBox → ℕ) :
    (∑ x ∈ gridJ a i j,f x) =
      ∑ k ∈ Finset.Ico (a+1) j, ∑ l ∈ Finset.Ico a k,f ![i,j,k,l] := by
  unfold gridJ
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl (fun k _ => gridK_sum a i j k f)
  · intro k _ k' _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hne ((gridK_coord _ _ _ _ hx).2.2.symm.trans (gridK_coord _ _ _ _ hx').2.2)

private theorem gridI_sum (a i : ℕ) (f : RestoreBox → ℕ) :
    (∑ x ∈ gridI a i,f x) =
      ∑ j ∈ Finset.Ico (a+2) i, ∑ k ∈ Finset.Ico (a+1) j,
        ∑ l ∈ Finset.Ico a k,f ![i,j,k,l] := by
  unfold gridI
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl (fun j _ => gridJ_sum a i j f)
  · intro j _ j' _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hne ((gridJ_coord _ _ _ hx).2.symm.trans (gridJ_coord _ _ _ hx').2)

private theorem gridAll_sum (a b : ℕ) (f : RestoreBox → ℕ) :
    (∑ x ∈ gridAll a b,f x) =
      ∑ i ∈ Finset.Ico (a+3) b, ∑ j ∈ Finset.Ico (a+2) i,
        ∑ k ∈ Finset.Ico (a+1) j, ∑ l ∈ Finset.Ico a k,f ![i,j,k,l] := by
  unfold gridAll
  rw [Finset.sum_biUnion]
  · exact Finset.sum_congr rfl (fun i _ => gridI_sum a i f)
  · intro i _ i' _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact hne ((gridI_coord _ _ hx).symm.trans (gridI_coord _ _ hx'))

def fastOuter (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 38 i, ∑ k ∈ Finset.Ico 37 j,
    ∑ l ∈ Finset.Ico 36 k, fastBoxFloor ![i,j,k,l]

def fastChunk (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico a b,fastOuter i

theorem sourceRestoreTotal_stream :
    sourceRestoreTotal = fastChunk 39 121 := by
  rw [sourceRestoreTotal_integer]
  have h : sourceGrid = gridAll 36 121 := by
    unfold sourceGrid gridAll gridI gridJ gridK
    rfl
  rw [h]
  exact gridAll_sum 36 121 fastBoxFloor

theorem fastChunk_add {a b c : ℕ} (hab : a≤b) (hbc : b≤c) :
    fastChunk a b + fastChunk b c = fastChunk a c :=
  Finset.sum_Ico_consecutive _ hab hbc

theorem fastChunk_single (i : ℕ) : fastChunk i (i+1) = fastOuter i := by
  simp [fastChunk]

end ImbalancedChen.P5OriginalRestoreThirdEnvelope

