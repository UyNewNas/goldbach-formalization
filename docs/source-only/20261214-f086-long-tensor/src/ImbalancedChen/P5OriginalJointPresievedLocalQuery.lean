import ImbalancedChen.P5OriginalJointPresievedAtlasProperPower

/-! F086 V4: exact local re-query of the original signed raw cell.
For each independent HB fibre (or retained mode) one may choose its own
A BEFORE reading the modulus tuple, because the signed restoring scalar
times tensor represents the SAME linear functional for EVERY test.
No atomwise absolute-value replacement, no analytic estimate.
SOURCE ONLY / UNCOMPILED. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Set
open scoped BigOperators
open OriginalJointPresievedCompiler
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly All16ComputedWholeWordAssignment
open All16ComputedMarkedTensorBudget
open All16PhysicalOwnerDiscrepancy All16ActualInnerWallReconstruction
open All16FineMeshGateScalar PresievedRoughGateMeshReserve
open ActualInnerPerLabelGamma SameWholeAssignmentPerLabel

/-- On a certified strict cell the restoring sign is exactly (-1)^r.
In particular it is independent of the query and its group allocation. -/
theorem certified_scalar_eq_parity {n N m r : ℕ} {eta : ℚ} {rho : ℝ}
    {M : Set (ℝ×ℝ)} {k : Key n m r}
    (hk : k∈certifiedKeys n m r eta rho M) (A : ℝ) :
    scalar n N m r eta 1 A k=(-1:ℝ)^r := by
  have h := (Finset.mem_filter.mp hk).2.1
  obtain ⟨h1,h2,h3⟩ := partition_group_multiplicities_one h
    (labelGroups n N m r eta A k) (labelGroups_partition n N m r eta A k)
  simp [scalar,restoringScalar,h1,h2,h3,
    inner_mesh_multiplicity_one (cellEll n eta k.1) h.inner]

/-- Complexification of the *same* raw cell, not an arbitrary coefficient
family. The independent mode may be any function of complete q. -/
def rawCellMode (n N m r : ℕ) (eta : ℚ) (rho B : ℝ)
    (k : Key n m r) (H : ℕ→ℂ) : ℂ :=
  (rawAtomLinear n N m r eta rho B k (fun q=>(H q).re):ℂ) +
    Complex.I*(rawAtomLinear n N m r eta rho B k (fun q=>(H q).im):ℂ)

/-- The real and imaginary parts of the actual pair-mark sum are the
two real raw-cell evaluations. Hence this is complex linear, including
in the independent geometric Fourier coefficients. -/
theorem rawCellMode_eq_pairs {n N m r : ℕ} (hN : 1<N)
    {eta : ℚ} (heta : 0<eta) (rho B : ℝ) (M : Set (ℝ×ℝ))
    {k : Key n m r} (hk : k∈certifiedKeys n m r eta rho M)
    (H : ℕ→ℂ) :
    rawCellMode n N m r eta rho B k H =
      ∑ z∈atomPairs n N m r eta rho k,
        (pairWeight n N eta ((N:ℝ)^rho) B z:ℂ)*H (pairModulus z) := by
  have hr := actual_atom_eq_raw_full_box hN heta rho B M hk (fun q=>(H q).re)
  have hi := actual_atom_eq_raw_full_box hN heta rho B M hk (fun q=>(H q).im)
  apply Complex.ext
  · simpa [rawCellMode,Complex.mul_re,Complex.sum_re] using hr.symm
  · simpa [rawCellMode,Complex.mul_im,Complex.sum_im] using hi.symm

/-- Literal complex version of the actual beta-attached three-gamma
tensor. Its coefficient support is not changed by complexification. -/
def cellTensorMode (n N m r : ℕ) (eta : ℚ) (rho B A : ℝ)
    (k : Key n m r) (H : ℕ→ℂ) : ℂ :=
  let out := labelGroups n N m r eta A k
  ∑ a∈support (commonAlphabet N m) out.1,
    ∑ b∈support (commonAlphabet N m) out.2.1,
      ∑ c∈attachedSupport (commonAlphabet N m) out.2.2 N
        (cellCap n N eta k.1) ((N:ℝ)^rho),
        (gamma (commonAlphabet N m) out.1 a:ℂ)*
        (gamma (commonAlphabet N m) out.2.1 b:ℂ)*
        (attachedGamma (commonAlphabet N m) out.2.2 N
          (cellCap n N eta k.1) r ((N:ℝ)^rho) B c:ℂ)*H (a*b*c)

theorem rawCellMode_eq_signed_tensor {n N m r : ℕ} (hN : 1<N)
    {eta : ℚ} (heta : 0<eta) (rho B : ℝ) (M : Set (ℝ×ℝ))
    {k : Key n m r} (hk : k∈certifiedKeys n m r eta rho M)
    (A : ℝ) (H : ℕ→ℂ) :
    rawCellMode n N m r eta rho B k H =
      (scalar n N m r eta 1 A k:ℂ)*cellTensorMode n N m r eta rho B A k H := by
  have hr := raw_atom_eq_computed_tensor hN heta rho B M hk A (fun q=>(H q).re)
  have hi := raw_atom_eq_computed_tensor hN heta rho B M hk A (fun q=>(H q).im)
  apply Complex.ext
  · simpa [rawCellMode,cellTensorMode,tensor,Complex.mul_re,Complex.sum_re,
      Complex.mul_im] using hr
  · simpa [rawCellMode,cellTensorMode,tensor,Complex.mul_re,Complex.sum_im,
      Complex.mul_im] using hi

/-- Query independence of the complete signed coefficient, not of
its individual gamma factors. A may change the grouping. -/
theorem signed_tensor_requery {n N m r : ℕ} (hN : 1<N)
    {eta : ℚ} (heta : 0<eta) (rho B : ℝ) (M : Set (ℝ×ℝ))
    {k : Key n m r} (hk : k∈certifiedKeys n m r eta rho M)
    (A A' : ℝ) (H : ℕ→ℂ) :
    (scalar n N m r eta 1 A k:ℂ)*cellTensorMode n N m r eta rho B A k H =
      (scalar n N m r eta 1 A' k:ℂ)*cellTensorMode n N m r eta rho B A' k H :=
  (rawCellMode_eq_signed_tensor hN heta rho B M hk A H).symm.trans
    (rawCellMode_eq_signed_tensor hN heta rho B M hk A' H)

/-- Exact finite linear expansion BEFORE choosing the local query.
J is an independent fibre bank, not an arithmetic modulus index.
The test family and its complex weights must be those of the genuine
atlas caller; this identity does not assert their analytic licensing. -/
theorem rawCellMode_eq_sum_local_queries {ι : Type*} (J : Finset ι)
    {n N m r : ℕ} (hN : 1<N) {eta : ℚ} (heta : 0<eta)
    (rho B : ℝ) (M : Set (ℝ×ℝ)) {k : Key n m r}
    (hk : k∈certifiedKeys n m r eta rho M)
    (A : ι→ℝ) (w : ι→ℂ) (H : ι→ℕ→ℂ) :
    rawCellMode n N m r eta rho B k (fun q=>∑ j∈J,w j*H j q) =
      ∑ j∈J,w j*((scalar n N m r eta 1 (A j) k:ℂ)*
        cellTensorMode n N m r eta rho B (A j) k (H j)) := by
  rw [rawCellMode_eq_pairs hN heta rho B M hk]
  simp_rw [←rawCellMode_eq_signed_tensor hN heta rho B M hk,
    rawCellMode_eq_pairs hN heta rho B M hk,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- Reassembly of the full physical coefficient, with the exact original
wall still present and the query chosen separately for each (fibre,key).
The arbitrary finite test bank is just a linearity interface, not a new
hypothesis of signed prime-product cancellation. -/
theorem adopted_complex_bank_local_queries {ι : Type*} (J : Finset ι)
    (R n N m : ℕ) (hN : 1<N) (eta : ℚ) (heta : 0<eta)
    (rho B : ℝ) (A : ∀ j : ι, ∀ r, Key n m r→ℝ)
    (w : ι→ℂ) (H : ι→ℕ→ℂ) :
    (∑ q∈OriginalJointPresievedCompiler.jointSupport n N eta ((N:ℝ)^rho)
        (FullMask.P1E0E1.deletionMask (N:ℝ)),
      (jointPresievedSigma n N eta ((N:ℝ)^rho) B
        (FullMask.P1E0E1.deletionMask (N:ℝ)) q:ℂ)*
      (∑ j∈J,w j*H j q)) =
    (∑ j∈J,w j*(∑ r∈Finset.range (R+1),
      ∑ k∈certifiedKeys n m r eta rho FullMask.P1E0E1.pairRegion,
        (scalar n N m r eta 1 (A j r k) k:ℂ)*
        cellTensorMode n N m r eta rho B (A j r k) k (H j))) +
    ∑ q∈remainderSupport R n N m eta rho FullMask.P1E0E1.pairRegion,
      (remainderRho R n N m eta rho B FullMask.P1E0E1.pairRegion q:ℂ)*
        (∑ j∈J,w j*H j q) := by
  let E := FullMask.P1E0E1.deletionMask (N:ℝ)
  let M := FullMask.P1E0E1.pairRegion
  have hpoint (j : ι) :
      (∑ q∈jointSupport n N eta ((N:ℝ)^rho) E,
        (jointPresievedSigma n N eta ((N:ℝ)^rho) B E q:ℂ)*H j q) =
      (∑ r∈Finset.range (R+1),∑ k∈certifiedKeys n m r eta rho M,
        (scalar n N m r eta 1 (A j r k) k:ℂ)*
          cellTensorMode n N m r eta rho B (A j r k) k (H j)) +
      ∑ q∈remainderSupport R n N m eta rho M,
        (remainderRho R n N m eta rho B M q:ℂ)*H j q := by
    have hr := actual_all16_computed_tensor_plus_remainder R n N m hN eta heta rho B
      M (A j) (fun q=>(H j q).re)
    have hi := actual_all16_computed_tensor_plus_remainder R n N m hN eta heta rho B
      M (A j) (fun q=>(H j q).im)
    rw [U1011OriginalPairedRowPrimeTests.nativeMask_actual_adopted] at hr hi
    apply Complex.ext
    · simpa [E,M,cellTensorMode,tensor,Complex.sum_re,Complex.mul_re,Complex.mul_im] using hr
    · simpa [E,M,cellTensorMode,tensor,Complex.sum_im,Complex.mul_re,Complex.mul_im] using hi
  change (∑ q∈jointSupport n N eta ((N:ℝ)^rho) E,
    (jointPresievedSigma n N eta ((N:ℝ)^rho) B E q:ℂ)*(∑ j∈J,w j*H j q)) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=jointSupport n N eta ((N:ℝ)^rho) E)]
  have hfactor : (∑ j∈J,∑ q∈jointSupport n N eta ((N:ℝ)^rho) E,
      (jointPresievedSigma n N eta ((N:ℝ)^rho) B E q:ℂ)*(w j*H j q)) =
      ∑ j∈J,w j*(∑ q∈jointSupport n N eta ((N:ℝ)^rho) E,
        (jointPresievedSigma n N eta ((N:ℝ)^rho) B E q:ℂ)*H j q) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [hfactor]
  simp_rw [hpoint,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro j hj
  ring

#print axioms certified_scalar_eq_parity
#print axioms rawCellMode_eq_pairs
#print axioms rawCellMode_eq_signed_tensor
#print axioms signed_tensor_requery
#print axioms rawCellMode_eq_sum_local_queries
#print axioms adopted_complex_bank_local_queries
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
