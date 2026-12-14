import ImbalancedChen.F043V4WholeCellEndpointReserve

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE.
One mesh threshold for the fixed original coarse grid, eta and rank cap.
No dependence on N, primes, A, beta or the signed test. The rank cap
itself is a separate original arithmetic obligation.
-/
namespace ImbalancedChen.P5Z.F043V4UniformMeshWidth
noncomputable section
open scoped Classical BigOperators
open ImbalancedChen
open U11Integral U1011OriginalSixteenPolicyBank
open U1011OriginalSixteenPolicyBank.BoxCertificates
open U1011OriginalSixteenNearCapBoxProfiles OriginalNearCapRealEndpointGeometry
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment F043V4WholeCellEndpointReserve

private theorem finite_positive_lower {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∃ h : ℝ, 0 < h ∧ ∀ i ∈ s, h ≤ f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    obtain ⟨h,hh,hs⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨min (f i) h, lt_min hfi hh, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs j hj)

theorem fineStep_eventually_le {h : ℝ} (hh : 0 < h) :
    ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m → fineStep m ≤ h := by
  obtain ⟨m0,hm0⟩ := exists_nat_gt (1 / h)
  refine ⟨m0, ?_⟩
  intro m hm
  have hcast : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hinv : 1 / h ≤ (m : ℝ) + 1 := by linarith
  have hmul := (div_le_iff₀ hh).mp hinv
  have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  change ((1:ℝ)-0)/((m:ℝ)+1) ≤ h
  apply (div_le_iff₀ hden).mpr
  linarith

def activeCoarse (n : ℕ) : Finset (CoarseGrid n) :=
  Finset.univ.filter (fun c =>
    U1011OriginalSixteenStaticCellWinner.chosenTag
      (U1011OriginalFifteenNativeGridCells.gridBox n c) ≠ 0)

def meshThreshold (n R : ℕ) (eta : ℚ) (c : CoarseGrid n) : ℝ :=
  let B := U1011OriginalFifteenNativeGridCells.gridBox n c
  let p := U1011OriginalSixteenStaticNativeCompiler.boxPolicy B
  min (endpointPadding p B eta) ((delta p B eta : ℝ) / ((R:ℝ)+3))

theorem meshThreshold_pos {n R : ℕ} {eta : ℚ} (heta : 0 < eta)
    {c : CoarseGrid n} (hc : c ∈ activeCoarse n) :
    0 < meshThreshold n R eta c := by
  let B := U1011OriginalFifteenNativeGridCells.gridBox n c
  let p := U1011OriginalSixteenStaticNativeCompiler.boxPolicy B
  have hv := U1011OriginalFifteenNativeGridCells.gridBox_valid n c
  have hw := U1011OriginalFifteenNativeGridCells.gridBox_lower_positive n c 3
  have he := (U1011OriginalSixteenStaticNativeCompiler.boxPolicy_certificate
    B (Finset.mem_filter.mp hc).2).2
  have hd : (0:ℝ) < (delta p B eta : ℝ) := by
    exact_mod_cast (rational_parameters p B eta hv hw he heta).2.2.1
  exact lt_min (endpointPadding_positive p B eta hv hw he heta).1
    (div_pos hd (by positivity))

/-- Every sufficiently fine mesh works, not merely one isolated choice.
This includes an empty active bank without a fictitious minimum. -/
theorem uniform_meshThreshold {n R : ℕ} {eta : ℚ} (heta : 0 < eta) :
    ∃ m0 : ℕ, ∀ m ≥ m0, ∀ c ∈ activeCoarse n,
      fineStep m ≤ meshThreshold n R eta c := by
  obtain ⟨h,hh,hc⟩ := finite_positive_lower (activeCoarse n)
    (meshThreshold n R eta) (fun c hc => meshThreshold_pos heta hc)
  obtain ⟨m0,hm0⟩ := fineStep_eventually_le hh
  exact ⟨m0, fun m hm c hmem => (hm0 m hm).trans (hc c hmem)⟩

theorem meshThreshold_pays {n R r m : ℕ} {eta : ℚ} {k : Key n m r}
    (hr : r ≤ R) (hstep : fineStep m ≤ meshThreshold n R eta k.1) :
    fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta ∧
    roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ) := by
  change fineStep m ≤ min (endpointPadding (ownerPolicy k) (ownerBox k) eta)
    ((delta (ownerPolicy k) (ownerBox k) eta : ℝ)/((R:ℝ)+3)) at hstep
  have hfirst := hstep.trans (min_le_left _ _)
  have hsecond := hstep.trans (min_le_right _ _)
  have hden : (0:ℝ) < (R:ℝ)+3 := by positivity
  have hmul := (le_div_iff₀ hden).mp hsecond
  have hstep0 : 0 ≤ fineStep m := (logPrimeMeshStep_pos (by norm_num : (0:ℝ)<1) m).le
  have hrc : (r:ℝ)+3 ≤ (R:ℝ)+3 := by exact_mod_cast Nat.add_le_add_right hr 3
  refine ⟨hfirst, ?_⟩
  unfold roughWidth
  calc
    _ ≤ ((R:ℝ)+3) * fineStep m := mul_le_mul_of_nonneg_right hrc hstep0
    _ = fineStep m * ((R:ℝ)+3) := mul_comm _ _
    _ ≤ _ := hmul

/-- The uniform choice pays both actual endpoint obligations of every
certified key of rank at most R, before the arithmetic tuple is read. -/
theorem uniform_wholeCell_mesh_width {n R : ℕ} {eta : ℚ} (heta : 0 < eta) :
    ∃ m0 : ℕ, ∀ m ≥ m0, ∀ r ≤ R, ∀ (rho : ℝ) (M : Set (ℝ × ℝ))
      (k : Key n m r), WholeCell eta rho M k.1 k.2.1 k.2.2 →
      fineStep m ≤ endpointPadding (ownerPolicy k) (ownerBox k) eta ∧
      roughWidth r m ≤ (delta (ownerPolicy k) (ownerBox k) eta : ℝ) := by
  obtain ⟨m0,hm0⟩ := uniform_meshThreshold (n := n) (R := R) heta
  refine ⟨m0, ?_⟩
  intro m hm r hr rho M k hk
  have hc : k.1 ∈ activeCoarse n := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hk.tag⟩
  exact meshThreshold_pays hr (hm0 m hm k.1 hc)

#print axioms fineStep_eventually_le
#print axioms meshThreshold_pos
#print axioms uniform_meshThreshold
#print axioms meshThreshold_pays
#print axioms uniform_wholeCell_mesh_width
end
end ImbalancedChen.P5Z.F043V4UniformMeshWidth
