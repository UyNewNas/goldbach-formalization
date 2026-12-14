import ImbalancedChen.P5OriginalJointPresievedLocalQuery
import ImbalancedChen.F043V4LiveMediumTensor

/-! F086 V4 / F043 interoperation. The F043 import is the pinned
SOURCE CANDIDATE at blob 01914ae03f223a58d7a968b54f937a652e4e15ca.
It is not a verified installed dependency. No new external assumption.
The query is fixed from the actual independent fibre BEFORE the
retained Fourier frequency or any arithmetic modulus tuple is read. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Set
open scoped BigOperators
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16ComputedWholeWordAssignment All16ComputedMarkedTensorBudget
open ActualInnerPerLabelGamma SameWholeAssignmentPerLabel
open HBRightClosedDyadicRoles (Block owner)
open ActualHBDyadicProductWindow (lower)
open ActualRoughHeathBrownWords (Role)
open ActualHBPostModulusLogCutoff (completeProduct hbSlots)
open ActualAllRankOccurrenceFourierBridge (occurrenceMode)
open P4BUpperPairOrderedRowGeometry (blockScales)
open P4BOriginalHighRankComplementBlocks (fibre)
open U1011OriginalFifteenMediumNumericGates (innerQuery)
open F043V4AllGroupLiveWindow (localX)
open F043V4ActualHBMediumFibre (atom residueTest)
open F043V4LiveMediumTensor

/-- The two literal three-convolution definitions agree by reduction.
The restoring scalar remains outside both tensors. -/
theorem cellTensorMode_eq_F043 (n N m r : ℕ) (eta : ℚ)
    (rho B A : ℝ) (k : Key n m r) (H : ℕ→ℂ) :
    cellTensorMode n N m r eta rho B A k H =
      F043V4LiveMediumTensor.tensorMode n N m r eta rho B A k H := by
  rfl

def localMediumQuery {t : ℕ} (bs : Fin t→Block) (i : Fin t)
    (C : Block) (zeta : ℝ) : ℝ :=
  innerQuery (localX bs i C) (lower (bs i):ℝ) zeta

/-- Exactly the independent original ordered HB complementary fibre
and frequency used in F043. No dependence on the modulus grouping. -/
def independentFibreTest {t : ℕ} (N : ℕ)
    (bs : Fin t→Block) (i : Fin t) (C : Block)
    (Z : ℝ) (ys : Fin t→ℝ) (rs : Fin t→Role) (xi : Fin t→ℝ)
    (q : ℕ) : ℂ :=
  ∑ y∈fibre bs i C, hbSlots Z ys rs y*occurrenceMode (blockScales bs) y xi*
    residueTest N q (completeProduct y)

/-- Choose A=U*x^(-zeta) at this true fibre. The raw ALL16 cell now
becomes the actual F043 owner triple sum, with BOTH original scalars:
the residual sign and the HB restoration. This is a finite equality;
live geometry, hAdm/hSW and the signed spectral bound remain separate. -/
theorem rawCellMode_eq_actual_local_medium {t n N m r : ℕ}
    (hN : 1<N) {eta : ℚ} (heta : 0<eta) (rho B : ℝ)
    (M : Set (ℝ×ℝ)) {k : Key n m r}
    (hk : k∈certifiedKeys n m r eta rho M)
    (bs : Fin t→Block) (i : Fin t) (C : Block)
    (Z zeta : ℝ) (ys : Fin t→ℝ) (rs : Fin t→Role) (xi : Fin t→ℝ)
    (hu : 1<lower (bs i)) :
    let A := localMediumQuery bs i C zeta
    let out := labelGroups n N m r eta A k
    let S := support (commonAlphabet N m) out.1
    let T := support (commonAlphabet N m) out.2.1
    let W := attachedSupport (commonAlphabet N m) out.2.2 N
      (cellCap n N eta k.1) ((N:ℝ)^rho)
    rawCellMode n N m r eta rho B k
      (independentFibreTest N bs i C Z ys rs xi) =
      ((-1:ℝ)^r:ℂ)*
      ((∏ j,P4BOriginalMediumHBHead.scalar (bs j) (rs j):ℝ):ℂ)*
      ∑ D∈S.image owner,∑ E∈T.image owner,∑ G∈W.image owner,
        (atom (N:=N) eta rho B A k bs i C Z ys rs xi D E G).signedError := by
  dsimp only
  let A := localMediumQuery bs i C zeta
  rw [rawCellMode_eq_signed_tensor hN heta rho B M hk A,
    certified_scalar_eq_parity hk A,cellTensorMode_eq_F043]
  unfold independentFibreTest
  rw [tensorMode_eq_signed_atoms eta rho B A k bs i C Z ys rs xi hu]
  ring

#print axioms cellTensorMode_eq_F043
#print axioms rawCellMode_eq_actual_local_medium
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
