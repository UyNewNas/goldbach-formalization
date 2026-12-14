import ImbalancedChen.P5OriginalJointPresievedBetaCapacity
import ImbalancedChen.P5OriginalNearCapRealEndpointGeometry

/-! F086 V4: real upper endpoint geometry of the literal certified keys.
The upper endpoint need not lie in a half-open cell. Use its lower
endpoint and pay the complete cubic prefix inflation, including rank 0.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment
open PresievedRoughGateMeshReserve PresievedRoughSlotAffineGates
open U1011OriginalSixteenNearCapBoxProfiles OriginalNearCapRealEndpointGeometry
open U1011OriginalSixteenCommonSmallParameters (selectedCells mem_selectedCells)
open U1011OriginalFifteenNativeGridCells (gridBox cast_grid_lo cast_grid_hi gridBox_valid gridBox_lower_positive)

def roughEndpointWidth (r m : ℕ) : ℝ :=
  (r+3:ℝ)*logPrimeMeshStep 0 1 m

theorem unitMesh_lower_mem {d m : ℕ} (j : PresievedRoughGateMeshReserve.Grid d m) :
    logPrimeMeshLo 0 1 m j ∈ PresievedRoughGateMeshReserve.cell 0 1 m j := by
  apply mem_logPrimeMeshCell.mpr
  intro i
  exact ⟨le_rfl,(logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m j i).2.1⟩

theorem unitMesh_upper_nonneg {d m : ℕ} (j : PresievedRoughGateMeshReserve.Grid d m)
    (i : Fin d) : 0≤logPrimeMeshHi 0 1 m j i :=
  (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m j i).1.trans
    (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m j i).2.1.le

/-- Constant translation of the lower endpoint preserves strict order. -/
theorem unitMesh_upper_strictAnti {d m : ℕ} (j : PresievedRoughGateMeshReserve.Grid d m)
    (h : StrictAnti (logPrimeMeshLo 0 1 m j)) :
    StrictAnti (logPrimeMeshHi 0 1 m j) := by
  intro i k hik
  rw [logPrimeMeshHi_eq_lo_add_step,logPrimeMeshHi_eq_lo_add_step]
  exact add_lt_add_right (h hik) _

/-- The literal marked upper endpoints lie in the coarse CLOSED box
up to one fine step. The lower endpoint is genuinely in the owner. -/
theorem wholeCell_marked_endpoint_bounds {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (hk : k∈certifiedKeys n m r eta rho M) :
    (∀ i, ((ownerBox k).lo i:ℝ) ≤ logPrimeMeshHi 0 1 m k.2.1 i) ∧
    (∀ i, logPrimeMeshHi 0 1 m k.2.1 i ≤
      ((ownerBox k).hi i:ℝ)+logPrimeMeshStep 0 1 m) ∧
    StrictAnti (logPrimeMeshHi 0 1 m k.2.1) := by
  have h := (Finset.mem_filter.mp hk).2.1
  have hlo := unitMesh_lower_mem k.2.1
  have howner := mem_logPrimeMeshCell.mp (h.owner hlo)
  refine ⟨?_,?_,unitMesh_upper_strictAnti _ (h.prefix _ hlo).2.2.2.1⟩
  · intro i
    have h1 := (howner i).1
    rw [← cast_grid_lo] at h1
    exact h1.trans (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m k.2.1 i).2.1.le
  · intro i
    have h1 := (howner i).2.le
    rw [← cast_grid_hi] at h1
    rw [logPrimeMeshHi_eq_lo_add_step]
    exact add_le_add_right h1 _

/-- Every even-index cubic prefix is increased by at most (r+3)h,
not just h. The strict inequality comes from the actual lower vector. -/
theorem wholeCell_rough_endpoint_bounds {n m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ × ℝ)} {k : Key n m r}
    (hk : k∈certifiedKeys n m r eta rho M) :
    (∀ i, 0≤logPrimeMeshHi 0 1 m k.2.2 i) ∧
    StrictAnti (logPrimeMeshHi 0 1 m k.2.2) ∧
    (∀ i : Fin r, Even i.val →
      cube (logPrimeMeshHi 0 1 m k.2.2) i <
        cellEll n eta k.1 + roughEndpointWidth r m) ∧
    (∀ i : Fin r, logPrimeMeshHi 0 1 m k.2.2 i ≤
      logPrimeMeshHi 0 1 m k.2.1 2) := by
  have h := (Finset.mem_filter.mp hk).2.1
  have hlo := unitMesh_lower_mem k.2.2
  have hg := (roughRegion_dictionary (cellEll n eta k.1) _).mp
    ((Finset.mem_filter.mp h.inner).2 _ hlo)
  refine ⟨unitMesh_upper_nonneg _,unitMesh_upper_strictAnti _ hg.2,?_,?_⟩
  · intro i hi
    let S := Finset.univ.filter (fun j : Fin r => j.val<i.val)
    let w := logPrimeMeshStep 0 1 m
    have hw : 0≤w := by dsimp [w,logPrimeMeshStep]; positivity
    have hcard : (S.card:ℝ)≤r := by
      exact_mod_cast (show S.card≤r from (Finset.card_le_univ S).trans_eq (Fintype.card_fin r))
    have hsum : (∑ j∈S,logPrimeMeshHi 0 1 m k.2.2 j) =
        (∑ j∈S,logPrimeMeshLo 0 1 m k.2.2 j)+(S.card:ℝ)*w := by
      simp only [logPrimeMeshHi_eq_lo_add_step,Finset.sum_add_distrib,
        Finset.sum_const,nsmul_eq_mul,w]
    have hcube := hg.1.2 i hi
    unfold cube PresievedRoughSlotAffineGates.«prefix» at hcube ⊢
    change (∑ j∈S,logPrimeMeshLo 0 1 m k.2.2 j)+
      3*logPrimeMeshLo 0 1 m k.2.2 i < _ at hcube
    change (∑ j∈S,logPrimeMeshHi 0 1 m k.2.2 j)+
      3*logPrimeMeshHi 0 1 m k.2.2 i < _
    rw [hsum,logPrimeMeshHi_eq_lo_add_step]
    unfold roughEndpointWidth
    have hmass := mul_le_mul_of_nonneg_right hcard hw
    change (∑ j∈S,logPrimeMeshLo 0 1 m k.2.2 j)+
      (S.card:ℝ)*w + 3*(logPrimeMeshLo 0 1 m k.2.2 i+w) <
      cellEll n eta k.1+(r+3:ℝ)*w
    linarith
  · intro i
    exact (h.residualUpper i).trans ((h.markedLower 2).trans
      (logPrimeMeshLoHi_bounds (by norm_num : (0:ℝ)<1) m k.2.1 2).2.1.le)

/-- Every selected owner has positive padding and delta. Take a single
threshold on the fine step for all selected coarse owners and r<=R,
without any dependence on N, arithmetic representatives or fine keys. -/
theorem exists_uniform_endpoint_width (n R : ℕ) (eta : ℚ) (heta : 0<eta) :
    ∃ d : ℝ, 0<d ∧ ∀ m : ℕ, logPrimeMeshStep 0 1 m≤d →
      ∀ r≤R, ∀ {rho : ℝ} {M : Set (ℝ × ℝ)} {k : Key n m r},
      k∈certifiedKeys n m r eta rho M →
      logPrimeMeshStep 0 1 m≤endpointPadding (ownerPolicy k) (ownerBox k) eta ∧
      roughEndpointWidth r m≤(delta (ownerPolicy k) (ownerBox k) eta:ℝ) := by
  let S := selectedCells n
  let f : CoarseGrid n → ℝ := fun j =>
    endpointPadding (U1011OriginalSixteenStaticNativeCompiler.boxPolicy (gridBox n j))
      (gridBox n j) eta
  let T := insert (1:ℝ) (S.image f)
  have hT : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let p := T.min' hT
  have hp : 0<p := by
    have hm := Finset.min'_mem T hT
    rcases Finset.mem_insert.mp hm with hm|hm
    · change T.min' hT=1 at hm
      change 0<T.min' hT
      rw [hm]; norm_num
    · obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hm
      have hcert := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate
        (gridBox n j) ((mem_selectedCells j).mp hj)).2
      change f j=T.min' hT at hj'
      change 0<T.min' hT
      rw [← hj']
      exact (endpointPadding_positive _ _ eta (gridBox_valid n j)
        (gridBox_lower_positive n j 3) hcert heta).1
  refine ⟨p/(R+3:ℝ),by positivity,?_⟩
  intro m hm r hr rho M k hk
  have h := (Finset.mem_filter.mp hk).2.1
  have hj : k.1∈S := (mem_selectedCells k.1).mpr h.tag
  have hmin : p≤f k.1 := Finset.min'_le T _ (Finset.mem_insert.mpr
    (Or.inr (Finset.mem_image.mpr ⟨k.1,hj,rfl⟩)))
  have hw : 0≤logPrimeMeshStep 0 1 m := by unfold logPrimeMeshStep; positivity
  have hh := (le_div_iff₀ (show 0<(R+3:ℝ) by positivity)).mp hm
  have hR : (1:ℝ)≤R+3 := by positivity
  have hsize : logPrimeMeshStep 0 1 m≤p := by nlinarith [mul_le_mul_of_nonneg_left hR hw]
  have hrR : (r+3:ℝ)≤R+3 := by exact_mod_cast Nat.add_le_add_right hr 3
  have hrough : roughEndpointWidth r m≤p := by
    unfold roughEndpointWidth
    nlinarith [mul_le_mul_of_nonneg_right hrR hw]
  have hcert := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate
    (gridBox n k.1) ((mem_selectedCells k.1).mp hj)).2
  have hpad := (endpointPadding_positive (ownerPolicy k) (ownerBox k) eta
    (gridBox_valid n k.1) (gridBox_lower_positive n k.1 3) hcert heta).2
  have hmin' : p≤endpointPadding (ownerPolicy k) (ownerBox k) eta := hmin
  exact ⟨hsize.trans hmin',hrough.trans (hmin'.trans (hpad.trans (by
    have hd := (endpointPadding_positive (ownerPolicy k) (ownerBox k) eta
      (gridBox_valid n k.1) (gridBox_lower_positive n k.1 3) hcert heta).1
    linarith)))⟩

#print axioms wholeCell_marked_endpoint_bounds
#print axioms wholeCell_rough_endpoint_bounds
#print axioms exists_uniform_endpoint_width
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
